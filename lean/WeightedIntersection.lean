module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Tactic
public import WeightedGraph

@[expose] public section

/-!
# Weighted quadratic intersection bounds

Finite rows are indexed; simple families use injective indexing. Sunflower
freedom concerns distinct indices and includes the empty core. All energies
below use ordered pairs. The probability minimizing the collision energy is
used only for an ordinary fractional cover.
-/

open scoped BigOperators
open Finset

namespace WeightedIntersection

variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

/-- No `r` distinct actual rows have one common pairwise intersection. -/
def SunflowerFree (A : V → Finset X) (r : ℕ) : Prop :=
  ∀ (s : Finset V) (core : Finset X), s.card = r →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i ∩ A j = core) → False

def Probability (μ : V → ℝ) : Prop := (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1

def pointMass (A : V → Finset X) (μ : V → ℝ) (x : X) : ℝ :=
  ∑ i, if x ∈ A i then μ i else 0

def collision (A : V → Finset X) (μ : V → ℝ) : ℝ :=
  ∑ x, pointMass A μ x ^ 2

def diagonal (μ : V → ℝ) : ℝ := ∑ i, μ i ^ 2

def overlap (A : V → Finset X) (i j : V) : ℝ := ((A i ∩ A j).card : ℝ)

def disjointMass (A : V → Finset X) (μ : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if i ≠ j ∧ Disjoint (A i) (A j) then μ i * μ j else 0

def badMass (A : V → Finset X) (μ : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if i ≠ j ∧ 2 ≤ (A i ∩ A j).card then
    overlap A i j * μ i * μ j else 0

def goodGraph (A : V → Finset X) (x : X) : SimpleGraph V where
  Adj i j := i ≠ j ∧ A i ∩ A j = {x}
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def disjointGraph (A : V → Finset X) : SimpleGraph V where
  Adj i j := i ≠ j ∧ Disjoint (A i) (A j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (A : V → Finset X) (x : X) : DecidableRel (goodGraph A x).Adj :=
  inferInstanceAs (DecidableRel (fun i j => i ≠ j ∧ A i ∩ A j = {x}))
instance (A : V → Finset X) : DecidableRel (disjointGraph A).Adj :=
  inferInstanceAs (DecidableRel (fun i j => i ≠ j ∧ Disjoint (A i) (A j)))

omit [Fintype V] [DecidableEq V] [Fintype X] in
theorem goodGraph_cliqueFree (A : V → Finset X) (r : ℕ)
    (hf : SunflowerFree A r) (x : X) : (goodGraph A x).CliqueFree r := by
  intro s hs
  exact hf s {x} hs.2 (fun i hi j hj hij => (hs.1 hi hj hij).2)

omit [Fintype V] [DecidableEq V] [Fintype X] in
theorem disjointGraph_cliqueFree (A : V → Finset X) (r : ℕ)
    (hf : SunflowerFree A r) : (disjointGraph A).CliqueFree r := by
  intro s hs
  exact hf s ∅ hs.2 (fun i hi j hj hij =>
    disjoint_iff_inter_eq_empty.mp (hs.1 hi hj hij).2)

theorem sum_indicator (s : Finset X) (c : ℝ) :
    (∑ x : X, if x ∈ s then c else 0) = (s.card : ℝ) * c := by
  simp

omit [DecidableEq V] in
theorem sum_pointMass (A : V → Finset X) (μ : V → ℝ) (n : ℕ)
    (hn : ∀ i, (A i).card = n) :
    ∑ x, pointMass A μ x = (n : ℝ) * ∑ i, μ i := by
  unfold pointMass
  rw [Finset.sum_comm]
  simp_rw [sum_indicator, hn]
  rw [Finset.mul_sum]

omit [DecidableEq V] in
theorem collision_expand (A : V → Finset X) (μ : V → ℝ) :
    collision A μ = ∑ i, ∑ j, overlap A i j * μ i * μ j := by
  unfold collision pointMass
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have h : (∑ x : X, (if x ∈ A i then μ i else 0) *
      (if x ∈ A j then μ j else 0)) =
      ∑ x : X, if x ∈ A i ∩ A j then μ i * μ j else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [hi, hj]
  rw [h, sum_indicator]
  simp [overlap, mul_assoc]

omit [DecidableEq V] in
theorem collision_nonneg (A : V → Finset X) (μ : V → ℝ) :
    0 ≤ collision A μ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

omit [DecidableEq V] [Fintype X] in
theorem pointMass_nonneg (A : V → Finset X) {μ : V → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (x : X) : 0 ≤ pointMass A μ x := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact hμ i
  · exact le_rfl

theorem badMass_upper (A : V → Finset X) (μ : V → ℝ) (n : ℕ)
    (hn : ∀ i, (A i).card = n) (hμ : Probability μ) :
    badMass A μ ≤ 2 * collision A μ - 2 -
      2 * ((n : ℝ) - 1) * diagonal μ + 2 * disjointMass A μ := by
  have hterm (i j : V) :
      (if i ≠ j ∧ 2 ≤ (A i ∩ A j).card then overlap A i j * μ i * μ j else 0) ≤
      2 * (overlap A i j * μ i * μ j - μ i * μ j -
        (if i = j then ((n : ℝ) - 1) * μ i ^ 2 else 0) +
        (if i ≠ j ∧ Disjoint (A i) (A j) then μ i * μ j else 0)) := by
    have hp : 0 ≤ μ i * μ j := mul_nonneg (hμ.1 i) (hμ.1 j)
    by_cases hij : i = j
    · subst j
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, inter_self,
        hn, overlap]
      ring_nf
      exact le_refl _
    · by_cases hd : Disjoint (A i) (A j)
      · have hk : (A i ∩ A j).card = 0 := by
          rw [disjoint_iff_inter_eq_empty.mp hd]; rfl
        simp [hij, hd, overlap, hk]
      · have hk : 1 ≤ (A i ∩ A j).card := by
          have : (A i ∩ A j).Nonempty :=
            Finset.nonempty_iff_ne_empty.mpr (fun he => hd (disjoint_iff_inter_eq_empty.mpr he))
          exact this.card_pos
        by_cases hk2 : 2 ≤ (A i ∩ A j).card
        · have hkR : (2 : ℝ) ≤ overlap A i j := by
            unfold overlap
            exact_mod_cast hk2
          have := mul_nonneg (by linarith : 0 ≤ overlap A i j - 2) hp
          simp [hij, hk2, hd]
          nlinarith
        · have hk1 : (A i ∩ A j).card = 1 := by omega
          simp [hij, hd, overlap, hk1]
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset V)) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (univ : Finset V)) => hterm i j))
  have htotal : (∑ i : V, μ i * ∑ j : V, μ j) = 1 := by
    rw [hμ.2]
    simpa using hμ.2
  have hdiag : (∑ i : V, ∑ j : V,
      if i = j then ((n : ℝ) - 1) * μ i ^ 2 else 0) =
      ((n : ℝ) - 1) * diagonal μ := by
    simp [diagonal, Finset.mul_sum]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at h
  rw [htotal, hdiag, ← collision_expand] at h
  change badMass A μ ≤ _ at h
  unfold disjointMass
  linarith

def FractionalCover (A : V → Finset X) (y : X → ℝ) : Prop :=
  (∀ x, 0 ≤ y x) ∧ ∀ i, 1 ≤ ∑ x ∈ A i, y x

def localGood (A : V → Finset X) (μ : V → ℝ) (x : X) : ℝ :=
  ∑ i, ∑ j, if (goodGraph A x).Adj i j then μ i * μ j else 0

def localBad (A : V → Finset X) (μ : V → ℝ) (x : X) : ℝ :=
  ∑ i, ∑ j, if i ≠ j ∧ x ∈ A i ∩ A j ∧ 2 ≤ (A i ∩ A j).card then
    μ i * μ j else 0

omit [Fintype X] in
theorem link_partition (A : V → Finset X) (μ : V → ℝ) (x : X) :
    pointMass A μ x ^ 2 = localGood A μ x + localBad A μ x +
      pointMass A (fun i => μ i ^ 2) x := by
  have ht (i j : V) :
      (if x ∈ A i then μ i else 0) * (if x ∈ A j then μ j else 0) =
      (if (goodGraph A x).Adj i j then μ i * μ j else 0) +
      (if i ≠ j ∧ x ∈ A i ∩ A j ∧ 2 ≤ (A i ∩ A j).card then
        μ i * μ j else 0) +
      (if i = j then (if x ∈ A i then μ i ^ 2 else 0) else 0) := by
    by_cases hij : i = j
    · subst j
      by_cases hxi : x ∈ A i <;> simp [goodGraph, pow_two, hxi]
    · by_cases hxi : x ∈ A i <;> by_cases hxj : x ∈ A j
      · have hx : x ∈ A i ∩ A j := mem_inter.mpr ⟨hxi, hxj⟩
        by_cases hk : 2 ≤ (A i ∩ A j).card
        · have he : A i ∩ A j ≠ {x} := by
            intro he; rw [he] at hk; simp at hk
          simp [goodGraph, hij, hxi, hxj, hx, hk, he]
        · have hk1 : (A i ∩ A j).card = 1 := by
            have := card_pos.mpr ⟨x, hx⟩; omega
          obtain ⟨z, hz⟩ := card_eq_one.mp hk1
          have hxz : x = z := by simpa [hz] using hx
          have : z = x := hxz.symm
          subst z
          simp [goodGraph, hij, hxi, hxj, hz]
      · have he : A i ∩ A j ≠ {x} := by
          intro he
          have hm : x ∈ A i ∩ A j := he.symm ▸ mem_singleton_self x
          exact hxj (mem_inter.mp hm).2
        simp [goodGraph, hij, hxi, hxj, he]
      · have he : A i ∩ A j ≠ {x} := by
          intro he
          have hm : x ∈ A i ∩ A j := he.symm ▸ mem_singleton_self x
          exact hxi (mem_inter.mp hm).1
        simp [goodGraph, hij, hxi, hxj, he]
      · have he : A i ∩ A j ≠ {x} := by
          intro he
          have hm : x ∈ A i ∩ A j := he.symm ▸ mem_singleton_self x
          exact hxi (mem_inter.mp hm).1
        simp [goodGraph, hij, hxi, hxj, he]
  unfold pointMass localGood localBad
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum, ht]
  simp [Finset.sum_add_distrib, pow_two]

theorem sum_localBad (A : V → Finset X) (μ : V → ℝ) :
    (∑ x, localBad A μ x) = badMass A μ := by
  unfold localBad badMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j; simp
  · by_cases hk : 2 ≤ (A i ∩ A j).card
    · simp only [ne_eq, hij, not_false_eq_true, true_and, hk, and_true]
      rw [sum_indicator]
      simp [overlap, mul_assoc]
    · simp [hij, hk]

omit [Fintype X] in
theorem good_mask (A : V → Finset X) (μ : V → ℝ) (x : X) :
    (∑ i, ∑ j, if (goodGraph A x).Adj i j then
      (if x ∈ A i then μ i else 0) * (if x ∈ A j then μ j else 0) else 0) =
      localGood A μ x := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (goodGraph A x).Adj i j
  · have hx : x ∈ A i ∩ A j := h.2.symm ▸ mem_singleton_self x
    simp [h, (mem_inter.mp hx).1, (mem_inter.mp hx).2]
  · simp [h]

theorem link_lower (A : V → Finset X) (μ : V → ℝ) (r n : ℕ)
    (hr : 3 ≤ r) (hf : SunflowerFree A r)
    (hn : ∀ i, (A i).card = n) (hμ : Probability μ) :
    collision A μ - ((r : ℝ) - 1) * (n : ℝ) * diagonal μ ≤
      ((r : ℝ) - 1) * badMass A μ := by
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hx (x : X) : pointMass A μ x ^ 2 -
      ((r : ℝ) - 1) * pointMass A (fun i => μ i ^ 2) x ≤
      ((r : ℝ) - 1) * localBad A μ x := by
    have h := WeightedGraph.ordered_weight_bound (goodGraph A x) r hr
      (goodGraph_cliqueFree A r hf x)
      (fun i => if x ∈ A i then μ i else 0)
      (by
        intro i
        split_ifs
        · exact hμ.1 i
        · exact le_rfl)
    rw [good_mask] at h
    change ((r : ℝ) - 1) * localGood A μ x ≤
      ((r : ℝ) - 2) * pointMass A μ x ^ 2 at h
    have hp := link_partition A μ x
    nlinarith
  have h := Finset.sum_le_sum (fun x (_ : x ∈ (univ : Finset X)) => hx x)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [sum_pointMass A (fun i => μ i ^ 2) n hn, sum_localBad] at h
  change collision A μ - ((r : ℝ) - 1) * ((n : ℝ) * diagonal μ) ≤ _ at h
  nlinarith

/-- The disjoint correction is retained before the graph bound is used. -/
theorem weighted_corrected (A : V → Finset X) (μ : V → ℝ) (r n : ℕ)
    (hr : 3 ≤ r) (hf : SunflowerFree A r)
    (hn : ∀ i, (A i).card = n) (hμ : Probability μ) :
    2 * ((r : ℝ) - 1) * (1 - disjointMass A μ) +
      ((r : ℝ) - 1) * ((n : ℝ) - 2) * diagonal μ ≤
      (2 * (r : ℝ) - 3) * collision A μ := by
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hl := link_lower A μ r n hr hf hn hμ
  have hu := badMass_upper A μ n hn hμ
  have hm := mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ (r : ℝ) - 1)
  nlinarith

/-- Universal weighted bound for all `r ≥ 3`; the empty-core graph is essential. -/
theorem weighted_collision_bound (A : V → Finset X) (μ : V → ℝ) (r n : ℕ)
    (hr : 3 ≤ r) (hf : SunflowerFree A r)
    (hn : ∀ i, (A i).card = n) (hμ : Probability μ) :
    2 + ((r : ℝ) - 1) * ((n : ℝ) - 2) * diagonal μ ≤
      (2 * (r : ℝ) - 3) * collision A μ := by
  have hd := WeightedGraph.ordered_weight_bound (disjointGraph A) r hr
    (disjointGraph_cliqueFree A r hf) μ hμ.1
  change ((r : ℝ) - 1) * disjointMass A μ ≤
    ((r : ℝ) - 2) * (∑ i, μ i) ^ 2 at hd
  rw [hμ.2] at hd
  have h := weighted_corrected A μ r n hr hf hn hμ
  nlinarith

/-- Intersecting families have zero disjoint mass and the stronger constant. -/
theorem weighted_intersecting_bound (A : V → Finset X) (μ : V → ℝ) (r n : ℕ)
    (hr : 3 ≤ r) (hf : SunflowerFree A r)
    (hn : ∀ i, (A i).card = n) (hμ : Probability μ)
    (hi : ∀ i j, ¬Disjoint (A i) (A j)) :
    2 * ((r : ℝ) - 1) + ((r : ℝ) - 1) * ((n : ℝ) - 2) * diagonal μ ≤
      (2 * (r : ℝ) - 3) * collision A μ := by
  have hd : disjointMass A μ = 0 := by simp [disjointMass, hi]
  have h := weighted_corrected A μ r n hr hf hn hμ
  simpa [hd] using h

theorem weighted_collision (A : V → Finset X) (μ : V → ℝ) (r n : ℕ)
    (hr : 3 ≤ r) (hf : SunflowerFree A r)
    (hn : ∀ i, (A i).card = n) (hμ : Probability μ) :
    (2 + ((r : ℝ) - 1) * ((n : ℝ) - 2) * diagonal μ) /
      (2 * (r : ℝ) - 3) ≤ collision A μ := by
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  apply (div_le_iff₀ (by linarith : 0 < 2 * (r : ℝ) - 3)).mpr
  simpa [mul_comm] using weighted_collision_bound A μ r n hr hf hn hμ

theorem weighted_intersecting_collision (A : V → Finset X) (μ : V → ℝ) (r n : ℕ)
    (hr : 3 ≤ r) (hf : SunflowerFree A r)
    (hn : ∀ i, (A i).card = n) (hμ : Probability μ)
    (hi : ∀ i j, ¬Disjoint (A i) (A j)) :
    (2 * ((r : ℝ) - 1) + ((r : ℝ) - 1) * ((n : ℝ) - 2) * diagonal μ) /
      (2 * (r : ℝ) - 3) ≤ collision A μ := by
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  apply (div_le_iff₀ (by linarith : 0 < 2 * (r : ℝ) - 3)).mpr
  simpa [mul_comm] using weighted_intersecting_bound A μ r n hr hf hn hμ hi

/-- The full real probability simplex; zero row weights are allowed. -/
def simplex : Set (V → ℝ) := {μ | Probability μ}

theorem probability_single [Nonempty V] (i : V) :
    Probability (fun j => if j = i then 1 else 0) := by
  constructor
  · intro j; dsimp only; split_ifs <;> norm_num
  · simp

theorem simplex_nonempty [Nonempty V] : (simplex (V := V)).Nonempty :=
  ⟨_, probability_single (Classical.arbitrary V)⟩

omit [DecidableEq V] in
theorem simplex_isCompact : IsCompact (simplex (V := V)) := by
  classical
  have hclosed : IsClosed (simplex (V := V)) := by
    change IsClosed ({μ : V → ℝ | ∀ i, 0 ≤ μ i} ∩ {μ : V → ℝ | ∑ i, μ i = 1})
    apply IsClosed.inter
    · have he : {μ : V → ℝ | ∀ i, 0 ≤ μ i} = ⋂ i, {μ : V → ℝ | 0 ≤ μ i} := by
        ext μ; simp
      rw [he]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    · exact isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_Icc : IsCompact (Set.Icc (0 : V → ℝ) 1)).of_isClosed_subset hclosed
  intro μ hμ
  constructor
  · exact hμ.1
  · intro i
    have : μ i ≤ ∑ j, μ j := Finset.single_le_sum (fun j _ => hμ.1 j) (mem_univ i)
    simpa [hμ.2] using this

omit [DecidableEq V] in
theorem collision_continuous (A : V → Finset X) : Continuous (collision A) := by
  unfold collision pointMass
  apply continuous_finsetSum
  intro x _
  apply Continuous.pow
  apply continuous_finsetSum
  intro i _
  by_cases hxi : x ∈ A i
  · simpa only [hxi, ↓reduceIte] using (continuous_apply i : Continuous (fun μ : V → ℝ => μ i))
  · simpa only [hxi, ↓reduceIte] using (continuous_const : Continuous (fun _ : V → ℝ => (0 : ℝ)))

/-- Existence is proved on the actual simplex, not assumed as a hypothesis. -/
theorem exists_collision_minimizer [Nonempty V] (A : V → Finset X) :
    ∃ μ, Probability μ ∧ ∀ ν, Probability ν → collision A μ ≤ collision A ν := by
  obtain ⟨μ, hμ, hmin⟩ := simplex_isCompact.exists_isMinOn
    simplex_nonempty (collision_continuous A).continuousOn
  exact ⟨μ, hμ, fun ν hν => hmin hν⟩

def mixture (μ : V → ℝ) (i : V) (t : ℝ) : V → ℝ :=
  fun j => (1 - t) * μ j + t * (if j = i then 1 else 0)

def rowDot (A : V → Finset X) (μ : V → ℝ) (i : V) : ℝ :=
  ∑ x ∈ A i, pointMass A μ x

def directionEnergy (A : V → Finset X) (μ : V → ℝ) (i : V) : ℝ :=
  ∑ x, ((if x ∈ A i then (1 : ℝ) else 0) - pointMass A μ x) ^ 2

theorem mixture_probability {μ : V → ℝ} (hμ : Probability μ) (i : V)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Probability (mixture μ i t) := by
  constructor
  · intro j
    unfold mixture
    have hm := hμ.1 j
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    split_ifs <;> positivity
  · simp [mixture, Finset.sum_add_distrib, ← Finset.mul_sum, hμ.2]

omit [Fintype X] in
theorem pointMass_mixture (A : V → Finset X) (μ : V → ℝ) (i : V)
    (t : ℝ) (x : X) :
    pointMass A (mixture μ i t) x = (1 - t) * pointMass A μ x +
      t * (if x ∈ A i then 1 else 0) := by
  unfold pointMass mixture
  have ht (j : V) :
      (if x ∈ A j then (1 - t) * μ j + t * (if j = i then 1 else 0) else 0) =
      (1 - t) * (if x ∈ A j then μ j else 0) +
      t * (if j = i then (if x ∈ A i then 1 else 0) else 0) := by
    by_cases hji : j = i
    · subst j; by_cases hx : x ∈ A i <;> simp [hx]
    · by_cases hx : x ∈ A j <;> simp [hji, hx]
  simp_rw [ht]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp

theorem collision_mixture (A : V → Finset X) (μ : V → ℝ) (i : V) (t : ℝ) :
    collision A (mixture μ i t) = collision A μ +
      2 * t * (rowDot A μ i - collision A μ) + t ^ 2 * directionEnergy A μ i := by
  unfold collision directionEnergy rowDot
  simp_rw [pointMass_mixture]
  calc
    _ = ∑ x : X, (pointMass A μ x ^ 2 +
        2 * t * ((if x ∈ A i then (1 : ℝ) else 0) * pointMass A μ x -
          pointMass A μ x ^ 2) +
        t ^ 2 * ((if x ∈ A i then (1 : ℝ) else 0) - pointMass A μ x) ^ 2) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_sub_distrib]
      simp [ite_mul]

/-- Elementary one-sided quadratic optimality, with no differentiability axiom. -/
theorem quadratic_right_derivative_nonneg (a b : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ 2 * t * a + t ^ 2 * b) : 0 ≤ a := by
  by_contra ha
  have ha : a < 0 := lt_of_not_ge ha
  let d := 1 - a + |b|
  have hd : 0 < d := by dsimp [d]; have := abs_nonneg b; linarith
  let t := -a / d
  have ht : 0 < t := div_pos (by linarith) hd
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (by dsimp [d]; have := abs_nonneg b; linarith)
  have htd : t * d = -a := by dsimp [t]; field_simp
  have hb : b ≤ d := by dsimp [d]; have := le_abs_self b; linarith
  have htb : t * b ≤ -a := by
    calc t * b ≤ t * d := mul_le_mul_of_nonneg_left hb ht.le
         _ = -a := htd
  have hq := h t ht.le ht1
  have hneg : t * a < 0 := mul_neg_of_pos_of_neg ht ha
  nlinarith [mul_le_mul_of_nonneg_left htb ht.le]

/-- Every actual row is tested, including rows of zero minimizing weight. -/
theorem minimizer_rowDot (A : V → Finset X) {μ : V → ℝ}
    (hμ : Probability μ)
    (hmin : ∀ ν, Probability ν → collision A μ ≤ collision A ν) (i : V) :
    collision A μ ≤ rowDot A μ i := by
  have h := quadratic_right_derivative_nonneg
    (rowDot A μ i - collision A μ) (directionEnergy A μ i) (by
      intro t ht0 ht1
      have hm := hmin (mixture μ i t) (mixture_probability hμ i ht0 ht1)
      rw [collision_mixture] at hm
      linarith)
  linarith

omit [DecidableEq V] in
theorem diagonal_card_lower {μ : V → ℝ} (hμ : Probability μ) :
    1 ≤ (Fintype.card V : ℝ) * diagonal μ := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V) μ (fun _ => (1 : ℝ))
  simpa [hμ.2, diagonal, mul_comm] using h

theorem collision_pos_of_rank (A : V → Finset X) (μ : V → ℝ) (r n : ℕ)
    (hr : 3 ≤ r) (hn2 : 2 ≤ n) (hf : SunflowerFree A r)
    (hn : ∀ i, (A i).card = n) (hμ : Probability μ) : 0 < collision A μ := by
  have h := weighted_collision_bound A μ r n hr hf hn hμ
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have ha : 0 ≤ diagonal μ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc : 0 ≤ ((r : ℝ) - 1) * ((n : ℝ) - 2) * diagonal μ :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) ha
  nlinarith [collision_nonneg A μ]

/-- The real-simplex minimizer produces a cover of every row, not a private cut. -/
theorem minimizer_fractional_cover (A : V → Finset X) (μ : V → ℝ) (n : ℕ)
    (hn : ∀ i, (A i).card = n) (hμ : Probability μ)
    (hmin : ∀ ν, Probability ν → collision A μ ≤ collision A ν)
    (hP : 0 < collision A μ) :
    FractionalCover A (fun x => pointMass A μ x / collision A μ) ∧
      (∑ x, pointMass A μ x / collision A μ) = (n : ℝ) / collision A μ := by
  constructor
  · constructor
    · intro x; exact div_nonneg (pointMass_nonneg A hμ.1 x) hP.le
    · intro i
      rw [← Finset.sum_div]
      change 1 ≤ rowDot A μ i / collision A μ
      exact (one_le_div hP).mpr (minimizer_rowDot A hμ hmin i)
  · rw [← Finset.sum_div, sum_pointMass A μ n hn, hμ.2, mul_one]

/-- Pure algebra used after the actual weighted inequality has been proved. -/
theorem fractional_cost_arithmetic (P α M r n : ℝ) (hr : 3 ≤ r) (hn : 2 ≤ n)
    (hM : 0 < M) (hP : 0 < P) (hα : 1 ≤ M * α)
    (hw : 2 + (r - 1) * (n - 2) * α ≤ (2 * r - 3) * P) :
    n / P ≤ (2 * r - 3) * n * M / (2 * M + (r - 1) * (n - 2)) ∧
      n / P ≤ (r - 3 / 2) * n := by
  have hr1 : 0 ≤ r - 1 := by linarith
  have hn2 : 0 ≤ n - 2 := by linarith
  have hr15 : 0 ≤ r - 3 / 2 := by linarith
  have hn0 : 0 ≤ n := by linarith
  let c : ℝ := (r - 1) * (n - 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hden : 0 < 2 * M + c := by positivity
  have hm := mul_le_mul_of_nonneg_left hw hM.le
  have hcα := mul_le_mul_of_nonneg_left hα hc
  have hkey : 2 * M + c ≤ (2 * r - 3) * M * P := by
    dsimp [c] at hcα ⊢
    nlinarith
  have hbound : n / P ≤ (2 * r - 3) * n * M / (2 * M + c) := by
    apply (div_le_div_iff₀ hP hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ n)]
  refine ⟨hbound, hbound.trans ?_⟩
  apply (div_le_iff₀ hden).mpr
  have hprod : 0 ≤ (r - 3 / 2) * n * c := by positivity
  nlinarith

/-- An existing ordinary fractional cover with the explicit finite-row bound.

`V` is the actual finite row index type and `M = card V`. Injective indexing of
simple families is included as a special case; the indexed statement is stronger.
-/
theorem ordinary_fractional_cover_bound [Nonempty V] (A : V → Finset X) (r n : ℕ)
    (hr : 3 ≤ r) (hn2 : 2 ≤ n) (hf : SunflowerFree A r)
    (hn : ∀ i, (A i).card = n) :
    ∃ y : X → ℝ, FractionalCover A y ∧
      (∑ x, y x) ≤ (2 * (r : ℝ) - 3) * (n : ℝ) * (Fintype.card V : ℝ) /
        (2 * (Fintype.card V : ℝ) + ((r : ℝ) - 1) * ((n : ℝ) - 2)) ∧
      (∑ x, y x) ≤ ((r : ℝ) - 3 / 2) * (n : ℝ) := by
  obtain ⟨μ, hμ, hmin⟩ := exists_collision_minimizer A
  have hP := collision_pos_of_rank A μ r n hr hn2 hf hn hμ
  obtain ⟨hcover, hcost⟩ := minimizer_fractional_cover A μ n hn hμ hmin hP
  have hbounds := fractional_cost_arithmetic (collision A μ) (diagonal μ)
    (Fintype.card V) r n (by exact_mod_cast hr) (by exact_mod_cast hn2)
    (by exact_mod_cast Fintype.card_pos) hP (diagonal_card_lower hμ)
    (weighted_collision_bound A μ r n hr hf hn hμ)
  refine ⟨_, hcover, ?_, ?_⟩
  · rw [hcost]
    exact hbounds.1
  · rw [hcost]
    exact hbounds.2

end WeightedIntersection
