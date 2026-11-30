module

public import Sunflower2
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-! Transitive allowlist audit of declarations originating in every proof module,
including private and top-level helper declarations. Namespace matching also
covers negative controls appended to a new module after importing this audit.
-/

public meta section

open Lean Elab Command

private def projectNamePart : Name → Bool
  | .anonymous => false
  | .str parent component =>
      #["LinearCosetSunflower", "NonlinearPrivate", "WeightedIntersection", "WeightedGraph", "SunflowerCardinality"].contains component ||
        projectNamePart parent
  | .num parent _ => projectNamePart parent

elab "audit_project_axioms" : command => do
  let env ← getEnv
  let required : Array Name := #[
    ``LinearCosetSunflower.exists_parameter_flower_of_dual_map,
    ``LinearCosetSunflower.independent_representatives,
    ``LinearCosetSunflower.exists_separating_map,
    ``LinearCosetSunflower.full_linear_dimension_lt,
    ``LinearCosetSunflower.full_linear_dimension_le_clog,
    ``LinearCosetSunflower.full_linear_card_bound_clog,
    ``LinearCosetSunflower.dimension_zero_of_field_card_ge,
    ``LinearCosetSunflower.full_linear_card_lt_sq_pow,
    ``LinearCosetSunflower.taggedRow_card,
    ``LinearCosetSunflower.taggedRow_injective,
    ``LinearCosetSunflower.wordSunflower_iff_tagged,
    ``LinearCosetSunflower.isSunflower_iff_tagged,
    ``LinearCosetSunflower.full_tagged_card_lt_sq_pow,
    ``LinearCosetSunflower.wordSunflower_add_iff,
    ``LinearCosetSunflower.affineSunflowerFree_iff,
    ``LinearCosetSunflower.affineSunflower_iff_tagged,
    ``LinearCosetSunflower.affine_code_card_eq,
    ``LinearCosetSunflower.affine_code_card,
    ``LinearCosetSunflower.full_affine_card_bound_clog,
    ``LinearCosetSunflower.full_affine_card_lt_sq_pow,
    ``LinearCosetSunflower.affine_tagged_card,
    ``LinearCosetSunflower.affine_tagged_card_lt_sq_pow,
    ``LinearCosetSunflower.product_common_kernel,
    ``LinearCosetSunflower.product_dimension,
    ``LinearCosetSunflower.product_code_card,
    ``LinearCosetSunflower.product_sunflowerFree,
    ``LinearCosetSunflower.lower_product_construction,
    ``LinearCosetSunflower.lower_product_clog,
    ``NonlinearPrivate.exists_certificate,
    ``NonlinearPrivate.sunflowerFree_iff_exact,
    ``NonlinearPrivate.price_spec,
    ``NonlinearPrivate.price_le,
    ``NonlinearPrivate.quadratic_certificate,
    ``NonlinearPrivate.quadratic_price,
    ``NonlinearPrivate.Q_formula,
    ``NonlinearPrivate.Q_three,
    ``NonlinearPrivate.code_bounds,
    ``NonlinearPrivate.minprivate_bound,
    ``NonlinearPrivate.kraft_bound,
    ``NonlinearPrivate.minprivate_three,
    ``NonlinearPrivate.kraft_three,
    ``NonlinearPrivate.kraft_singleton,
    ``WeightedGraph.ordered_weight_bound,
    ``WeightedIntersection.goodGraph_cliqueFree,
    ``WeightedIntersection.sum_pointMass,
    ``WeightedIntersection.collision_expand,
    ``WeightedIntersection.weighted_corrected,
    ``WeightedIntersection.weighted_collision,
    ``WeightedIntersection.weighted_intersecting_collision,
    ``WeightedIntersection.exists_collision_minimizer,
    ``WeightedIntersection.minimizer_rowDot,
    ``WeightedIntersection.minimizer_fractional_cover,
    ``WeightedIntersection.ordinary_fractional_cover_bound,
    ``SunflowerCardinality.factor_mono,
    ``SunflowerCardinality.bound_mono,
    ``SunflowerCardinality.bound_succ,
    ``SunflowerCardinality.factorial_le_two_pow_sq,
    ``SunflowerCardinality.sub_one_le_two_pow_sub_two,
    ``SunflowerCardinality.bound_le_exp,
    ``SunflowerCardinality.bound_le_exp_of_sq_le,
    ``SunflowerCardinality.bound_three_le_exp_of_sq_le,
    ``SunflowerCardinality.strip_card_eq,
    ``SunflowerCardinality.uniform_card_le_factorial,
    ``SunflowerCardinality.strip_card,
    ``SunflowerCardinality.code_card_bound_nonempty,
    ``SunflowerCardinality.code_card_bound,
    ``SunflowerCardinality.code_card_le_factorial,
    ``SunflowerCardinality.code_card_le_exp,
    ``SunflowerCardinality.code_card_le_exp_of_sq_le,
    ``SunflowerCardinality.code_card_three_le_exp_of_sq_le]
  let projectModules : Array Name := #[`DualFlower, `LinearCosetSunflower,
    `SunflowerExtensions, `SunflowerFree, `NonlinearPrivate, `WeightedGraph,
    `WeightedIntersection, `CardinalityArithmetic, `UniformCardinality,
    `NonlinearCardinality]
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in required do
    unless env.contains name do
      throwError "Missing required declaration: {name}"
  let mut checked := 0
  let mut counts : Array Nat := #[0, 0, 0, 0]
  let namespaces := #[`LinearCosetSunflower, `NonlinearPrivate, `WeightedIntersection,
    `SunflowerCardinality]
  for (name, _) in env.constants.toList do
    let fromModule := match env.getModuleIdxFor? name with
      | none => false
      | some index => projectModules.contains env.header.moduleNames[index.toNat]!
    if fromModule || projectNamePart name then
      let axioms ← Lean.collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Disallowed axiom {axiomName} in {name}"
      checked := checked + 1
      for index in [:namespaces.size] do
        if namespaces[index]!.isPrefixOf name then
          counts := counts.modify index (· + 1)
      logInfo m!"AXIOMS {name}: {axioms}"
  unless checked ≥ required.size do
    throwError "Incomplete module audit: {checked} declarations"
  for index in [:namespaces.size] do
    unless counts[index]! > 0 do
      throwError "Missing namespace coverage: {namespaces[index]!}"
    logInfo m!"AXIOM_SCOPE {namespaces[index]!} checked={counts[index]!}"
  logInfo m!"PROJECT_AXIOM_AUDIT_OK checked={checked} required={required.size} namespaces=4"

audit_project_axioms
