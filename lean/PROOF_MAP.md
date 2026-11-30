# Theorem, assumptions, proof, and audit map

This map records theorem scope and proof structure in the retained sources. The [historical audit output](checks/axiom-audit.stdout.txt) records 239 project declarations, including 70 required names, for the original checked snapshot preserved in the separate frozen archive. It is not a fresh verification result for the compact repository configuration. Reproduction commands and provenance are in [README.md](README.md).

A separate [GitHub CI run](https://github.com/MrMarshalRF/amqic-sunflower-free-bounds/actions/runs/46469061745) passed for commit `1c4c9a98d2692e7ff1544291e2debfa4aedba33a` on 30 November 2026, including the strict build, fresh transitive axiom audit and all 15 negative controls. The proof sources, required declarations and build/check configuration in this documentation revision are unchanged from that tested commit. The historical declaration counts above remain attributed to the retained original audit output.

All listed declarations are required names in `ProjectAxiomAudit.lean`. The audit also traverses declarations originating in proof modules, including private helpers, and permits only `propext`, `Classical.choice` and `Quot.sound`. The retained output lists the transitive axiom set for each audited declaration.

## Nonlinear private certificates

Rows are actual finite sets, so there are no repeated rows. `Genuine coord I F` requires one point in each active coordinate for every row and no point outside those coordinates. Set n = |I|. The parameter k_nb counts coordinates whose occurring-symbol set has cardinality at least three. A `Certificate F A Q` avoids A and meets every distinct rival row in F; `price F A` is the minimum cardinality of such an actual integral certificate. The positive rational Kraft-type mass Z₁, named `kraft F` in Lean, is the sum over rows of `(1/2)^(price F A)`. It may exceed one and is not a normalized probability. The nonlinear Lean name `k` denotes k_nb.

| Mathematical step/result | Exact Lean declarations in `NonlinearPrivate.lean` | Actual assumptions and proof step |
| --- | --- | --- |
| Certificates exist and the price is attained | `NonlinearPrivate.exists_certificate`, `price_spec`, `price_le` | `exists_certificate` and `price_spec` require an n-uniform finite family and a target belonging to it; no sunflower assumption is needed. `price_le` needs only the supplied actual certificate. Construct outside-target witnesses for rivals and minimize over actual finite certificates. |
| Rank-quadratic certificate | `NonlinearPrivate.quadratic_certificate` | A nonempty n-uniform r-sunflower-free family, r ≥ 3. A maximal disjoint matching yields a small ordinary cover; a minimal cover gives an exclusive full residual; strip one common point and induct. |
| Exact recurrence | `NonlinearPrivate.Q_formula`, `Q_three` | `Q(r,0)=0`, `Q(r,h+1)=(r−1)(h+1)−1+Q(r,h)`. For r ≥ 3, `2(Q(r,h)+h)=(r−1)h(h+1)`; in particular Q(3,h)=h². |
| Minimum private price ≤ n−k_nb+Q(r,k_nb) | `NonlinearPrivate.minprivate_bound` | Nonempty finite genuine code and r-sunflower-freeness, r ≥ 3. Induct through actual full coordinate fibers; a binary split costs at most one for each target in its chosen child. |
| Kraft sum ≥ 2^−Q(r,k_nb) | `NonlinearPrivate.kraft_bound` | The same genuine-code hypotheses. Both nonempty binary children contribute; one-symbol common coordinates cost zero. |
| Three-petal bounds | `NonlinearPrivate.minprivate_three`, `kraft_three` | r=3 gives minimum private price ≤ n+k_nb²−k_nb and Kraft sum ≥ 2^−k_nb². These are existence/minimum and sum statements, not an all-target certificate bound. |

## Nonlinear cardinality envelope

The three cardinality modules use the same actual `Genuine`, `Uniform`, `SunflowerFree`, and nonbinary-count definitions. They count distinct rows in F directly, without deriving cardinality from private-certificate costs or Kraft mass. For n = I.card and k_nb = `NonlinearPrivate.k coord I F`, set B_r(n,k_nb)=2^(n−k_nb)(r−1)^k_nb k_nb!. Empty families and rank zero are included in the final family theorems.

Every name below has prefix `SunflowerCardinality` and is an explicit required audit declaration. All other definitions and helpers from `UniformCardinality`, `CardinalityArithmetic`, and `NonlinearCardinality` are covered by the same module-origin and transitive audit.

| Mathematical step/result | Exact Lean declarations | Actual assumptions and proof step |
| --- | --- | --- |
| Full-link erasure | `strip_card_eq`, `strip_card` | Every row contains the erased point; erasure is injective on the entire link. |
| Uniform factorial count | `uniform_card_le_factorial` | Finite n-uniform simple family, r ≥ 3, sunflower-freeness. A proved ordinary cover meets every row; count full links, erase, and induct. |
| Arithmetic monotonicity and rank recurrence | `factor_mono`, `bound_mono`, `bound_succ` | r ≥ 3, with k ≤ k′ ≤ n for monotonicity and k ≤ n for the recurrence. |
| Actual M ≤ B_r(n,k_nb) | `code_card_bound_nonempty`, `code_card_bound`, `code_card_le_factorial` | Genuineness, r ≥ 3, sunflower-freeness. Complete one/two-label fibers partition every row; the last two theorems do not require nonemptiness. |
| Elementary estimates | `factorial_le_two_pow_sq`, `sub_one_le_two_pow_sub_two` | All natural k; the second estimate requires r ≥ 3. No scalar-inequality axiom. |
| M ≤ 2^(n+(r−2)k_nb²) | `bound_le_exp`, `code_card_le_exp` | The scalar theorem requires k ≤ n, obtained from the actual filtered coordinate set for the family theorem. |
| M ≤ 2^(((r−2)b+1)n) | `bound_le_exp_of_sq_le`, `code_card_le_exp_of_sq_le` | Natural b and k_nb² ≤ bn, with the preceding genuine-family hypotheses. |
| Three-petal M ≤ 2^((b+1)n) | `bound_three_le_exp_of_sq_le`, `code_card_three_le_exp_of_sq_le` | The same square condition and genuine three-sunflower-freeness. |

The wider fixed-r consequence k_nb log(k_nb+1)=O(n) is discussed in prose only; no logarithmic or Big-O Lean endpoint is claimed. The separate ordered/skew set-pair reduction remains outside this formal cardinality proof.

## Full finite-field linear codes

The four retained mathematical source modules are in `linear-codes/`. Here n counts coordinate blocks, q is the field cardinality, and the linear row map includes **every** parameter v in V. Its common kernel is zero. The exponent ℓ in this branch is a sufficient field-power exponent satisfying r ≤ q^ℓ; its least value is Nat.clog q r = ⌈log_q r⌉. It is unrelated to k_nb. The original linear Lean binder remains `k`. Here q is the field cardinality, while individual quotient/vector alphabet sizes qᵢ may vary.

| Mathematical step/result | Exact Lean declarations | Actual assumptions and proof step |
| --- | --- | --- |
| Independent representatives and separation | `LinearCosetSunflower.independent_representatives`, `exists_separating_map`, `exists_parameter_flower_of_dual_map` | Finite-dimensional linear algebra over a finite field; tight-subset quotient induction, simultaneous ℓ-copy separation, and a dual-map construction. |
| Dimension/cardinality bound | `LinearCosetSunflower.full_linear_dimension_lt`, `full_linear_dimension_le_clog`, `full_linear_card_bound_clog` | Full image, trivial common kernel, sunflower-freeness, n ≥ 1, r ≥ 3; integer deficiency and row-map injectivity. |
| Field-independent strict bound | `LinearCosetSunflower.full_linear_card_lt_sq_pow` | The same full-image hypotheses and positive n imply M < (r²)^n. |
| Word/set bridge | `LinearCosetSunflower.taggedRow_card`, `taggedRow_injective`, `wordSunflower_iff_tagged`, `isSunflower_iff_tagged`, `full_tagged_card_lt_sq_pow` | Tagged n-element row sets, distinct petals, and a common pairwise-intersection core. |
| Ambient affine translates | `LinearCosetSunflower.affineSunflowerFree_iff`, `affine_code_card`, `full_affine_card_lt_sq_pow`, `affine_tagged_card_lt_sq_pow` | An arbitrary ambient translating tuple; translation preserves the sunflower predicate and cardinality. |
| Product lower example | `LinearCosetSunflower.product_dimension`, `product_code_card`, `product_sunflowerFree`, `lower_product_construction`, `lower_product_clog` | Product dimension ns and cardinality q^(ns), sunflower-free when q^s < r. No upper-bound sharpness claim. |

Every original audit-required name remains required in the new audit, including the additional affine and product helper names beyond this grouped table.

## Weighted intersections and ordinary fractional covers

For a finite row-index type V and finite ground type X, the rows are `A : V → Finset X`. Set M = |V|. `Probability μ` permits zero weights and requires nonnegativity and total mass one. Write α = Σᵢ μᵢ², mₓ = Σᵢ:x∈Aᵢ μᵢ, and P = Σₓ mₓ². The formal sunflower-freeness condition concerns r distinct **indices**. For a simple set system, index the distinct rows once, so M is its row cardinality. The formal indexed theorem also covers the stronger indexed condition without a separate injectivity assumption.

| Mathematical step/result | Exact Lean declarations | Actual assumptions and proof step |
| --- | --- | --- |
| Weighted clique-free graph inequality | `WeightedGraph.ordered_weight_bound` in `WeightedGraph.lean` | A finite simple graph with no r-clique, r ≥ 3, and nonnegative weights. Merge nonadjacent positive weights while preserving total mass and not decreasing ordered-edge energy, until the support is a clique. |
| Exact point-mass identities and corrected inequality | `WeightedIntersection.sum_pointMass`, `collision_expand`, `weighted_corrected` | Uniform row rank n, probability μ, r ≥ 3, sunflower-freeness. Link good-pair graphs are clique-free; the disjoint-pair correction is retained. |
| P ≥ [2+(r−1)(n−2)α]/(2r−3) | `WeightedIntersection.weighted_collision` | The same finite probability/uniformity/sunflower-freeness hypotheses; apply the graph inequality also to disjoint pairs. |
| Intersecting improvement | `WeightedIntersection.weighted_intersecting_collision` | Every pair of rows intersects; the constant 2 in the numerator becomes 2(r−1). |
| A collision-energy minimum exists | `WeightedIntersection.exists_collision_minimizer` | A nonempty finite row-index type; continuity on the full compact real probability simplex. This is a different measure from private-certificate Gibbs weights. |
| Test every row direction | `WeightedIntersection.minimizer_rowDot` | A genuine collision minimizer over the full simplex. Perturb toward each row's unit mass, including rows with zero current weight. |
| A feasible ordinary fractional cover | `WeightedIntersection.minimizer_fractional_cover` | Uniform rank n, a probability μ, global collision minimality against every probability ν, and positive collision energy. The resulting point weights yₓ=mₓ/P cover every row and have total cost n/P. Positivity alone is insufficient. |
| Cost ≤ (2r−3)nM/[2M+(r−1)(n−2)] ≤ (r−3/2)n | `WeightedIntersection.ordinary_fractional_cover_bound` | Nonempty finite row-index type, n ≥ 2, r ≥ 3, uniformity and sunflower-freeness. Use α ≥ 1/M and the independently established minimizer cover. |

These weighted results concern a real **ordinary fractional cover**. They do not prove an integral cover, an integral private certificate, a conflict-aware private cover, or an unrestricted sunflower cardinality bound.
