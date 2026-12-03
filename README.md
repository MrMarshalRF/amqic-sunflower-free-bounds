# Partial sunflower theorems

[![CI](https://github.com/MrMarshalRF/amqic-sunflower-free-bounds/actions/workflows/ci.yml/badge.svg?branch=main&event=push)](https://github.com/MrMarshalRF/amqic-sunflower-free-bounds/actions/workflows/ci.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24683850.svg)](https://doi.org/10.5281/zenodo.24683850)

Three English articles and a companion Lean formalization by **A.S. Musienko**, Independent researcher, Bishkek city, Kyrgyz Republic. [ORCID 0009-0000-3652-5093](https://orcid.org/0009-0000-3652-5093) · [science@amqic.ai](mailto:science@amqic.ai).

## Articles and formalization

| Work | Article and source | DOI |
| --- | --- | --- |
| Sunflower bounds for full linear coset codes over finite fields<br>QSM Document ID: `522a50b5-4a8e-442b-83af-f44c80dd9432` | [PDF](papers/linear-coset-sunflower.pdf) · [TeX](papers/linear-coset-sunflower.tex) | [10.5281/zenodo.24683574](https://doi.org/10.5281/zenodo.24683574) |
| Private certificates, rational Kraft bounds, and full-fiber counts for sunflower-free codes<br>QSM Document ID: `81f07e26-2b96-4e99-8b5f-4f3bb1e1738d` | [PDF](papers/nonlinear-sunflower.pdf) · [TeX](papers/nonlinear-sunflower.tex) | [10.5281/zenodo.24683690](https://doi.org/10.5281/zenodo.24683690) |
| Weighted Quadratic Intersection Bounds and Fractional Covers for Sunflower-Free Set Systems<br>QSM Document ID: `6810393c-d7aa-479b-988e-0e05154d4781` | [PDF](papers/weighted-intersections.pdf) · [TeX](papers/weighted-intersections.tex) | [10.5281/zenodo.24683785](https://doi.org/10.5281/zenodo.24683785) |
| Partial sunflower theorems: Lean sources and verification evidence | [Lean project and reproduction](lean/README.md) | [10.5281/zenodo.24683850](https://doi.org/10.5281/zenodo.24683850) |

**Frozen source archive cited by the articles:** `lean-source-20261130.zip` (97,273 bytes).

[Download from GitHub Release v0.1.0](https://github.com/MrMarshalRF/amqic-sunflower-free-bounds/releases/download/v0.1.0/lean-source-20261130.zip) · [Download from Zenodo](https://zenodo.org/api/records/24683850/files/lean-source-20261130.zip/content)

SHA-256: `b2274e60f111aba80c001d75ed9a3fab8782713b48c142bb25da2c8b9f9cdf7f`

[Proof map: theorem names, assumptions and Lean coverage](lean/PROOF_MAP.md).

## Scope

The linear article bounds full finite-field linear coset images and credits the earlier Plasma AI claim L268 for the known bound. The nonlinear article separates integral private certificates and rational Kraft bounds from an independent full-fiber cardinality proof; a fixed-base exponential class bound requires the stated restrictions on nonbinary coordinates. The weighted article proves quadratic intersection bounds and ordinary fractional-cover consequences.

These are partial results; they do not solve the unrestricted Erdős sunflower conjecture. Integral private certificates, ordinary fractional covers and full-code cardinalities are different quantities. The [proof map](lean/PROOF_MAP.md) gives theorem names, assumptions and coverage; the [glossary](lean/GLOSSARY.md) fixes notation.

## Reproduction and release status

The [Lean README](lean/README.md) contains the pinned public-tool reproduction commands and provenance. Lean is pinned to `leanprover/lean4:v4.36.0` and mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Only public Lean/mathlib tools and, for regression checks, standard-library Python are needed.

The retained [audit output](lean/checks/axiom-audit.stdout.txt) is historical evidence for the original checked source snapshot: 239 project declarations, including 70 required names. The original check also recorded rejection of all 15 negative controls. A separate [GitHub CI run](https://github.com/MrMarshalRF/amqic-sunflower-free-bounds/actions/runs/46469061745) passed for commit `1c4c9a98d2692e7ff1544291e2debfa4aedba33a` on 30 November 2026: strict build, transitive axiom audit and all 15 negative controls. The Lean sources and build/check configuration in this documentation revision are unchanged from that tested commit.

The article PDFs and their TeX sources retain their references to the frozen source archive linked above. The archive is distributed as a separate release/deposit asset, outside the Git tree. For document-verification instructions, see [AMQIC verification](https://amqic.ai/pages/request-verification). The root [SHA256SUMS](SHA256SUMS) records the other repository files using repository-relative paths; it excludes itself and its own detached signature.

## Licenses and citation

The Lean sources and supporting scripts use **Apache License 2.0**, supplied in [LICENSE](LICENSE). The articles and TeX sources use **CC BY 4.0**, as stated in [papers/LICENSE.md](papers/LICENSE.md). Imported foundations retain their upstream licenses. [CITATION.cff](CITATION.cff) describes the companion formalization; cite the relevant article DOI when using an article. Report vulnerabilities through [SECURITY.md](SECURITY.md).
