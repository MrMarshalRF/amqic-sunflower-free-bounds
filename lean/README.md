# Partial sunflower theorems: Lean project

This companion formalization separates nonlinear integral private certificates, an independent nonlinear cardinality envelope, full finite-field linear coset codes, and weighted intersections with ordinary fractional-cover consequences. It does not settle the unrestricted Erdős sunflower conjecture or claim an optimal bound. See [PROOF_MAP.md](PROOF_MAP.md) for exact hypotheses and declarations and [GLOSSARY.md](GLOSSARY.md) for notation.

## Mathematical branches

| Branch | Quantity and scope | Source modules |
| --- | --- | --- |
| Nonlinear private certificates | Minimum outside-target integral certificate size and a rational Kraft sum; nonbinary means at least three occurring symbols. | `NonlinearPrivate.lean` |
| Nonlinear cardinality | Distinct-row count M ≤ 2^(n−k_nb)(r−1)^k_nb k_nb!, independently of certificate prices. | `UniformCardinality.lean`, `CardinalityArithmetic.lean`, `NonlinearCardinality.lean` |
| Linear coset codes | Dimension and cardinality of the full finite-field linear image with trivial common kernel; tagged-set, affine and product formulations. | `linear-codes/DualFlower.lean`, `LinearCosetSunflower.lean`, `SunflowerExtensions.lean`, `SunflowerFree.lean` |
| Weighted intersections | Quadratic point-mass bounds and an ordinary fractional cover obtained by collision-energy minimization. | `WeightedGraph.lean`, `WeightedIntersection.lean` |

For fixed r ≥ 3, the nonlinear cardinality theorem gives M ≤ 2^(n+(r−2)k_nb²). If natural b satisfies k_nb² ≤ bn, then M ≤ 2^(((r−2)b+1)n). This is a fixed-base exponential class bound only when r and b are fixed independently of n. The final family cardinality theorem includes empty families and rank zero. Integral private certificates, ordinary fractional covers and row cardinality must not be substituted for one another.

For a full finite-field linear coset image, n ≥ 1, r ≥ 3 and trivial common kernel, sunflower-freeness gives dim V < ℓn and M ≤ q^(ℓn−1) whenever r ≤ q^ℓ, and M < (r²)^n. Here q is the field size and ℓ is unrelated to k_nb. Arbitrary nonlinear subfamilies of the full linear image are outside these hypotheses. The tagged representation preserves sunflowers; ambient affine translation preserves the predicate and cardinality. The product construction is a lower example, without a sharpness claim.

## Reproduce

Install public Lean/Lake tools using elan and make `lake` available on the command path. The committed [lean-toolchain](lean-toolchain) pins Lean `leanprover/lean4:v4.36.0` (compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`); [lake-manifest.json](lake-manifest.json) and [lakefile.toml](lakefile.toml) pin mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Initial dependency/cache retrieval needs network access. From this `lean/` directory:

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true ProjectAxiomAudit.lean
```

`Sunflower2.lean` imports all mathematical branches. `ProjectAxiomAudit.lean` checks transitive axiom dependencies of declarations from every proof module, including private helpers, and requires the headline theorem names. The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`.

For the strict build, fresh audit and 15 negative controls in one run, use Python 3 with its standard library:

```sh
python3 scripts/check.py prepare --plan .lake/check-r1.json
python3 scripts/check.py run --plan .lake/check-r1.json --expected-source-hash HASH_FROM_PREPARE
```

Replace `HASH_FROM_PREPARE` with the exact 64-character SHA-256 `source_hash` printed by `prepare`. This is a local content hash of the source-file inventory. The checker rejects proof holes, custom axioms, `native_decide` and `unsafe` source tokens outside comments/strings. Each of five namespaces has custom-axiom, proof-hole and private-custom-axiom controls; every control must fail with its specific forbidden-axiom diagnostic. An unrelated compilation failure does not pass a control.

Use a fresh plan filename after source changes. To inspect an existing operation without repeating it:

```sh
python3 scripts/check.py reconcile --plan .lake/check-r1.json
```

Generated dependencies, plans and check logs stay under `.lake/`. CI is configured to retrieve the pinned public tools and mathlib cache, then run the same checker on pushes and pull requests. The [GitHub CI run](https://github.com/MrMarshalRF/amqic-sunflower-free-bounds/actions/runs/46469061745) for commit `1c4c9a98d2692e7ff1544291e2debfa4aedba33a` passed all 17 checker stages on 30 November 2026: strict build, a fresh transitive axiom audit and all 15 expected forbidden-axiom control rejections. The proof sources and build/check configuration here are unchanged from that tested commit.

## Recorded evidence and provenance

The retained [audit stdout](checks/axiom-audit.stdout.txt) records `PROJECT_AXIOM_AUDIT_OK checked=239 required=70 namespaces=4` for the original checked snapshot. Its complete original check recorded a strict build and all 15 expected control rejections. The frozen source archive preserves that historical source/evidence snapshot separately from this compact repository. This output is historical evidence, not proof that the modified compact build configuration has passed a fresh run.

The four mathematical modules under `linear-codes/` retain their original source bytes and names from the `sunflower-free` source project. The original branch audit is superseded here by the shared project audit. The linear article credits Plasma AI claim L268 for the earlier informal bound; no new independent verification of its external provenance is claimed. Shared configuration, the common import, project audit/checker and nonlinear/weighted branches are additions, not unchanged upstream copies. The cardinality branch uses direct ordinary-cover/link and complete-coordinate-fiber counting; no ordered/skew set-pair endpoint is claimed. Mathlib supplies standard foundations and tactics.

Author: A.S. Musienko, Independent researcher, Bishkek city, Kyrgyz Republic; [ORCID 0009-0000-3652-5093](https://orcid.org/0009-0000-3652-5093); [science@amqic.ai](mailto:science@amqic.ai). Source license: [Apache 2.0](../LICENSE). The reserved companion DOI [10.5281/zenodo.24683850](https://doi.org/10.5281/zenodo.24683850) is unpublished. Citation metadata and article links are in the [repository README](../README.md).
