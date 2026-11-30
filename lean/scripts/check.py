#!/usr/bin/env python3
"""Prepare and run strict Lean checks at a byte-bound source snapshot."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import uuid

ROOT = Path(__file__).resolve().parent.parent
NAMESPACES = ("LinearCosetSunflower", "NonlinearPrivate", "WeightedIntersection", "SunflowerCardinality")
CONTROL_NAMESPACES = (*NAMESPACES, "WeightedGraph")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def source_paths():
    return sorted({
        "lakefile.toml", "lake-manifest.json", "lean-toolchain",
        *(p.relative_to(ROOT).as_posix() for p in (ROOT / "scripts").glob("*.py")),
        *(p.relative_to(ROOT).as_posix() for p in ROOT.glob("*.lean")),
        *(p.relative_to(ROOT).as_posix() for p in (ROOT / "linear-codes").glob("*.lean")),
    })


def snapshot():
    records = []
    for path in source_paths():
        data = (ROOT / path).read_bytes()
        records.append({"path": path, "bytes": len(data), "sha256": digest(data)})
    return records


def source_hash(files):
    return digest(canonical(files))


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def process_identity(process):
    """Bind each owned compiler process to its actual Windows creation identity."""
    identity = {"pid": process.pid}
    if os.name == "nt":
        import ctypes
        from ctypes import wintypes
        times = [wintypes.FILETIME() for _ in range(4)]
        kernel = ctypes.WinDLL("kernel32", use_last_error=True)
        get_times = kernel.GetProcessTimes
        get_times.argtypes = [wintypes.HANDLE, *([ctypes.POINTER(wintypes.FILETIME)] * 4)]
        get_times.restype = wintypes.BOOL
        if not get_times(wintypes.HANDLE(int(process._handle)), *(ctypes.byref(t) for t in times)):
            raise ctypes.WinError(ctypes.get_last_error())
        identity["creation_time_windows_100ns"] = (times[0].dwHighDateTime << 32) | times[0].dwLowDateTime
    else:
        identity["spawn_observed_unix"] = time.time()
    return identity


def code_tokens(text):
    """Skip Lean strings, line comments and nested block comments."""
    output, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            i += 2
            output.append(" ")
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
            output.append("\n")
        elif text[i] == '"':
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            output.append(" ")
        else:
            output.append(text[i])
            i += 1
    if depth:
        raise RuntimeError("Unterminated Lean block comment")
    return "".join(output)


def source_gate(files):
    for item in files:
        if item["path"].endswith(".lean"):
            code = code_tokens((ROOT / item["path"]).read_text(encoding="utf-8"))
            bad = re.search(r"\b(?:sorry|admit|axiom|sorryAx|native_decide|unsafe)\b", code)
            if bad:
                raise RuntimeError(f"Forbidden source token {bad.group()} in {item['path']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("prepare", "run", "reconcile"))
    parser.add_argument("--plan", required=True, help="Task-local JSON plan path")
    parser.add_argument("--expected-source-hash")
    parser.add_argument("--lake", default="lake")
    args = parser.parse_args()
    plan_path = Path(args.plan).resolve()
    if not plan_path.is_relative_to(ROOT / ".lake"):
        raise RuntimeError("Plan must be inside this project's generated .lake directory")
    if args.mode == "prepare":
        if plan_path.exists():
            raise RuntimeError("Plan already exists; reconcile it or choose a fresh plan path")
        files = snapshot()
        plan = {"schema_version": 2, "operation_id": str(uuid.uuid4()),
                "source_hash": source_hash(files), "files": files, "state": "prepared"}
        write_json(plan_path, plan)
        print(json.dumps({"plan": str(plan_path), "source_hash": plan["source_hash"]}))
        return 0
    plan = json.loads(plan_path.read_text(encoding="utf-8"))
    log_dir = plan_path.parent / (plan_path.stem + "-logs")
    summary_path = log_dir / "summary.json"
    if args.mode == "reconcile":
        print(summary_path.read_text(encoding="utf-8") if summary_path.exists()
              else json.dumps({"state": plan["state"], "result": "not_available"}))
        return 0
    if plan.get("schema_version") != 2:
        raise RuntimeError("Unsupported check plan schema; use a fresh plan path")
    if args.expected_source_hash != plan["source_hash"]:
        raise RuntimeError("Expected source hash does not match this plan")
    if plan["state"] == "completed":
        print(summary_path.read_text(encoding="utf-8"))
        return 0
    if plan["state"] != "prepared":
        raise RuntimeError("Original operation is running/failed/unknown; reconcile before a new plan")

    def unchanged():
        if snapshot() != plan["files"]:
            raise RuntimeError("Source changed after prepare; this plan is stale")

    unchanged()
    source_gate(plan["files"])
    log_dir.mkdir(parents=True, exist_ok=True)
    plan["state"] = "running"
    write_json(plan_path, plan)
    results = []
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"

    def run(label, arguments, expected_error=None):
        unchanged()
        started = time.time()
        process = subprocess.Popen([args.lake, *arguments], cwd=ROOT, env=env,
                                   stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE, text=True, encoding="utf-8",
                                   errors="strict")
        identity_error = None
        try:
            identity = process_identity(process)
        except Exception as error:
            # The compiler already started. Always collect/wait that same child
            # before failing metadata capture; never orphan or replay its work.
            identity = {"pid": process.pid, "creation_identity": "unavailable"}
            identity_error = type(error).__name__ + ": " + str(error)
        write_json(log_dir / "active.json", {"state": "running", "check": label, "process": identity,
                                             "started_unix": started})
        stdout, stderr = process.communicate()
        write_json(log_dir / "active.json", {"state": "completed", "check": label,
                                             "process": identity, "started_unix": started,
                                             "exit_code": process.returncode})
        (log_dir / (label + ".stdout.txt")).write_text(stdout, encoding="utf-8")
        (log_dir / (label + ".stderr.txt")).write_text(stderr, encoding="utf-8")
        combined = stdout + stderr
        passed = identity_error is None and ((process.returncode == 0 and not re.search(r"\bwarning:", combined))
                  if expected_error is None else
                  (process.returncode != 0 and expected_error in combined))
        record = {"check": label, "exit_code": process.returncode, "passed": passed,
                  "process": identity,
                  "elapsed_seconds": time.time() - started, "expected_error": expected_error,
                  "stdout_sha256": digest(stdout.encode()), "stderr_sha256": digest(stderr.encode())}
        if identity_error is not None:
            record["process_identity_error"] = identity_error
        results.append(record)
        print(json.dumps(record), flush=True)
        unchanged()
        if not passed:
            raise RuntimeError("Failed " + label)
        return combined

    try:
        run("build", ["--wfail", "build"])
        audit = run("axiom-audit", ["env", "lean", "-DwarningAsError=true", "ProjectAxiomAudit.lean"])
        markers = re.findall(r"PROJECT_AXIOM_AUDIT_OK checked=(\d+) required=(\d+) namespaces=4", audit)
        if len(markers) != 1 or int(markers[0][0]) < int(markers[0][1]) or int(markers[0][1]) < 53:
            raise RuntimeError("Missing or incomplete four-namespace actual audit")
        controls = log_dir / "controls"
        controls.mkdir(exist_ok=True)
        for namespace in CONTROL_NAMESPACES:
            for kind in ("custom-axiom", "proof-hole", "private-custom-axiom"):
                private = "private " if kind == "private-custom-axiom" else ""
                body = ("axiom forbiddenProbe : False\n" if kind != "proof-hole" else "")
                body += f"namespace {namespace}\n{private}theorem audit_probe : False := "
                body += ("by sorry\n" if kind == "proof-hole" else "forbiddenProbe\n")
                body += f"end {namespace}\naudit_project_axioms\n"
                fixture = controls / (namespace + "-" + kind + ".lean")
                fixture.write_text("module\npublic import ProjectAxiomAudit\npublic section\n" + body, encoding="utf-8")
                expected = "Disallowed axiom " + ("sorryAx" if kind == "proof-hole" else "forbiddenProbe")
                run("reject-" + namespace + "-" + kind,
                    ["env", "lean", "-DwarningAsError=true", str(fixture)], expected)
        summary = {"schema_version": 2, "status": "passed", "source_hash": plan["source_hash"],
                   "files": plan["files"], "checks": results, "remote_ci": "not_run"}
        summary["result_hash"] = digest(canonical(summary))
        write_json(summary_path, summary)
        plan["state"] = "completed"
        write_json(plan_path, plan)
        return 0
    except (OSError, RuntimeError, UnicodeError) as error:
        write_json(summary_path, {"status": "failed", "source_hash": plan["source_hash"],
                                  "error": str(error), "checks": results})
        plan["state"] = "failed"
        write_json(plan_path, plan)
        print(str(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, RuntimeError, ValueError) as error:
        print(str(error), file=sys.stderr)
        sys.exit(1)
