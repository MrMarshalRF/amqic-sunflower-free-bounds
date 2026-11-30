# Mathematical quantities

These symbols describe mathematical objects. Compiler versions, hashes, exit codes, and audit counts are verification metadata and do not appear in the bounds.

| Symbol | Meaning |
| --- | --- |
| n | The uniform row rank; for a genuine code, the number of coordinate blocks. |
| M | The number of distinct rows in the family. In the indexed weighted formalization, index each distinct row once to identify M with `Fintype.card V`; its stronger indexed statement also permits other indexings under its stated distinct-index sunflower condition. |
| p(A) | The minimum size of an actual integral private certificate for row A: a point set avoiding A and meeting every other row. `min p` is the minimum of this cost over actual rows. |
| Z₁ | The Kraft-type mass `Σ_A 2^(−p(A))`, represented exactly as a rational sum in Lean. It is positive for a nonempty genuine family and can exceed one; it is not a normalized probability. |
| k_nb | The number of nonlinear-code coordinates with **at least three** used symbols. A coordinate with exactly two used symbols is binary. The nonlinear Lean namespace uses the local binder/name `k` for this count. |
| B_r(n,k_nb) | The **cardinality envelope** 2^(n−k_nb)(r−1)^k_nb k_nb!, named `SunflowerCardinality.bound`. It bounds actual M by independent full-fiber counting; it is different from the private-certificate envelope n−k_nb+Q_r(k_nb). |
| b | A natural parameter in the explicit cardinality premise k_nb² ≤ bn, yielding M ≤ 2^(((r−2)b+1)n), or M ≤ 2^((b+1)n) for r=3. A fixed-base exponential-in-rank class bound requires r and b fixed independently of n; the formal inequality itself permits every parameter choice. |
| q | The cardinality of the finite **field** in the linear theorem. A quotient/vector coordinate alphabet has size qᵢ=q^(dᵢ), where dᵢ is that alphabet's dimension over F. Those alphabet sizes need not be equal and are not denoted by q. |
| ℓ | A sufficient linear field-power exponent, r ≤ q^ℓ. The least sufficient exponent is `Nat.clog q r`, equivalently ⌈log_q r⌉ for this finite-field setting. The unchanged original linear Lean sources use local binder `k` for ℓ; it is unrelated to k_nb. |
| τ | The ordinary **integral** covering number: the minimum number of points meeting every row. This quantity is used in an intermediate cover construction; it is different from p(A). |
| τ* | The ordinary **fractional** covering number: the infimum cost of nonnegative point weights whose sum on every row is at least one. The weighted theorem constructs a feasible ordinary fractional cover. |
| μ | A row **probability**: μ_A ≥ 0 and Σ_A μ_A=1. The collision minimizer in the fractional-cover argument is chosen over the full real simplex. |
| α | The row self-collision probability `Σ_A μ_A²`. |
| mₓ | The point mass `Σ_{A:x∈A} μ_A`. |
| P | The quadratic intersection form `Σ_x m_x² = Σ_{A,B} μ_A μ_B card(A∩B)`, with ordered row pairs. It is not an integer certificate cost. |

Each result uses its own hypotheses and measure. In particular, the weighted collision minimizer is not a private-certificate Gibbs distribution, and an ordinary fractional cover is not an integral or private cover. The new M bound is a direct cardinality count; a lower bound on Z₁ alone is not its proof.

Ordinary τ and τ* are used here for positive-rank families; the weighted cover theorem requires n ≥ 2. A family containing an empty row has no finite ordinary cover. The nonlinear rank-zero singleton family instead has private price zero and Z₁=1; this does not assign it a finite ordinary τ or τ*.
