module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# A weighted clique-free graph inequality

The proof merges nonadjacent positive vertices. It uses only finite sums,
support induction, the clique-free hypothesis, and Cauchy's inequality.
The edge energy uses ordered pairs throughout.
-/

open scoped BigOperators
open Finset

namespace WeightedGraph

variable {V : Type*} [Fintype V]

private def pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j then u i * v j else 0

private noncomputable def bump (a : V) (t : ℝ) : V → ℝ := by
  classical
  exact fun i => if i = a then t else 0

private theorem pair_symm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V → ℝ) :
    pair G u v = pair G v u := by
  unfold pair
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : G.Adj j i
  · have h' : G.Adj i j := (G.adj_comm i j).mpr h
    simp [h, h', mul_comm]
  · have h' : ¬G.Adj i j := fun h' => h ((G.adj_comm i j).mp h')
    simp [h, h']

private theorem pair_add_left (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v z : V → ℝ) :
    pair G (fun i => u i + v i) z = pair G u z + pair G v z := by
  have h (p : Prop) [Decidable p] (x y : ℝ) :
      (if p then x+y else 0) = (if p then x else 0)+(if p then y else 0) := by
    split <;> simp
  simp only [pair, add_mul, h, sum_add_distrib]

private theorem pair_sub_left (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v z : V → ℝ) :
    pair G (fun i => u i - v i) z = pair G u z - pair G v z := by
  have h (p : Prop) [Decidable p] (x y : ℝ) :
      (if p then x-y else 0) = (if p then x else 0)-(if p then y else 0) := by
    split <;> simp
  simp only [pair, sub_mul, h, sum_sub_distrib]

private theorem pair_add_right (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v z : V → ℝ) :
    pair G u (fun i => v i + z i) = pair G u v + pair G u z := by
  rw [pair_symm, pair_add_left, pair_symm G v u, pair_symm G z u]

private theorem pair_sub_right (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v z : V → ℝ) :
    pair G u (fun i => v i - z i) = pair G u v - pair G u z := by
  rw [pair_symm, pair_sub_left, pair_symm G v u, pair_symm G z u]

private theorem pair_bump (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (s t : ℝ) :
    pair G (bump a s) (bump b t) = if G.Adj a b then s*t else 0 := by
  classical
  unfold pair
  rw [sum_eq_single a]
  · rw [sum_eq_single b]
    · simp [bump]
    · intro j _ hj; simp [bump, hj]
    · simp
  · intro i _ hi; simp [bump, hi]
  · simp

private theorem pair_bump_left (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (t : ℝ) (w : V → ℝ) :
    pair G (bump a t) w = t * (∑ j, if G.Adj a j then w j else 0) := by
  classical
  unfold pair
  rw [sum_eq_single a]
  · simp only [bump]
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    split <;> simp
  · intro i _ hi; simp [bump, hi]
  · simp

private theorem energy_merge (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (a b : V) (hab : ¬G.Adj a b) :
    pair G (fun i => w i + bump b (w a) i - bump a (w a) i)
      (fun i => w i + bump b (w a) i - bump a (w a) i) =
      pair G w w + 2 * w a *
        ((∑ j, if G.Adj b j then w j else 0) -
         (∑ j, if G.Adj a j then w j else 0)) := by
  rw [pair_sub_left, pair_add_left]
  simp only [pair_sub_right, pair_add_right]
  rw [pair_symm G w (bump b (w a)), pair_symm G w (bump a (w a))]
  have hba : ¬G.Adj b a := by simpa only [G.adj_comm b a] using hab
  simp only [pair_bump]
  simp only [G.irrefl, hab, hba, ite_false]
  simp only [pair_bump_left]
  ring

private theorem mass_merge (w : V → ℝ) (a b : V) :
    (∑ i, (w i + bump b (w a) i - bump a (w a) i)) = ∑ i, w i := by
  classical
  simp [sum_sub_distrib, sum_add_distrib, bump]

private theorem clique_energy (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (hs : G.IsClique (s : Set V)) (w : V → ℝ)
    (hzero : ∀ i ∉ s, w i = 0) :
    pair G w w = (∑ i, w i)^2 - ∑ i ∈ s, w i^2 := by
  classical
  have hsum : (∑ i, w i) = ∑ i ∈ s, w i :=
    (sum_subset (subset_univ s) (by intro i _ hi; exact hzero i hi)).symm
  have he : pair G w w = ∑ i ∈ s, ∑ j ∈ s, if i ≠ j then w i*w j else 0 := by
    unfold pair
    rw [← sum_subset (subset_univ s)]
    · apply sum_congr rfl
      intro i hi
      rw [← sum_subset (subset_univ s)]
      · apply sum_congr rfl
        intro j hj
        by_cases hij : i = j
        · subst j; simp
        · simp [hij, hs hi hj hij]
      · intro j _ hj; simp [hzero j hj]
    · intro i _ hi; simp [hzero i hi]
  rw [he, hsum, pow_two, sum_mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  calc
    (∑ j ∈ s, if i ≠ j then w i*w j else 0) =
        ∑ j ∈ s, (w i*w j - if i = j then w i*w j else 0) := by
      apply sum_congr rfl
      intro j _
      by_cases hij : i = j <;> simp [hij]
    _ = _ := by rw [sum_sub_distrib]; simp [hi, pow_two]

/-- Ordered-pair weighted clique-free graph bound, proved by support merging. -/
theorem ordered_weight_bound [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 3 ≤ r) (hfree : G.CliqueFree r)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ((r : ℝ)-1) * (∑ i, ∑ j, if G.Adj i j then w i*w j else 0) ≤
      ((r : ℝ)-2) * (∑ i, w i)^2 := by
  classical
  suffices main : ∀ (s : Finset V) (u : V → ℝ), (∀ i, 0 ≤ u i) →
      (∀ i ∉ s, u i = 0) →
      ((r : ℝ)-1) * pair G u u ≤ ((r : ℝ)-2) * (∑ i, u i)^2 by
    exact main univ w hw (by simp)
  intro s
  induction s using Finset.strongInductionOn
  next s ih =>
    intro u hu hz
    by_cases hc : G.IsClique (s : Set V)
    · have hcard : s.card < r := by
        by_contra hn
        obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (Nat.le_of_not_lt hn)
        exact hfree t ⟨hc.subset hts, htc⟩
      have hcardR : (s.card : ℝ) ≤ (r : ℝ)-1 := by
        have h : (s.card : ℝ)+1 ≤ r := by
          exact_mod_cast (Nat.succ_le_iff.mpr hcard)
        linarith
      have hcs : (∑ i ∈ s, u i)^2 ≤ (s.card : ℝ)*(∑ i ∈ s, u i^2) := by
        simpa [mul_comm] using (sum_mul_sq_le_sq_mul_sq s u (fun _ => (1 : ℝ)))
      have hsum : (∑ i, u i) = ∑ i ∈ s, u i :=
        (sum_subset (subset_univ s) (by intro i _ hi; exact hz i hi)).symm
      have hn : 0 ≤ ∑ i ∈ s, u i^2 := sum_nonneg (by intro i _; positivity)
      have hrr : (3 : ℝ) ≤ r := by exact_mod_cast hr
      rw [clique_energy G s hc u hz]
      rw [← hsum] at hcs
      nlinarith [mul_le_mul_of_nonneg_right hcardR hn]
    · obtain ⟨a, ha, b, hb, hab, hn, hd⟩ :
          ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ¬G.Adj a b ∧
            (∑ j, if G.Adj a j then u j else 0) ≤
              (∑ j, if G.Adj b j then u j else 0) := by
        obtain ⟨a, ha, b, hb, hab, hn⟩ :
            ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ¬G.Adj a b := by
          by_contra h
          apply hc
          intro a ha b hb hab
          by_contra hn
          exact h ⟨a, ha, b, hb, hab, hn⟩
        rcases le_total (∑ j, if G.Adj a j then u j else 0)
          (∑ j, if G.Adj b j then u j else 0) with h | h
        · exact ⟨a, ha, b, hb, hab, hn, h⟩
        · exact ⟨b, hb, a, ha, hab.symm, (by simpa [G.adj_comm] using hn), h⟩
      let v : V → ℝ := fun i => u i + bump b (u a) i - bump a (u a) i
      have hv : ∀ i, 0 ≤ v i := by
        intro i
        by_cases hia : i = a
        · subst i; simp [v, bump, hab]
        · by_cases hib : i = b
          · subst i
            simpa [v, bump, hab.symm] using add_nonneg (hu b) (hu a)
          · simpa [v, bump, hia, hib] using hu i
      have hvz : ∀ i ∉ s.erase a, v i = 0 := by
        intro i hi
        by_cases hia : i = a
        · subst i; simp [v, bump, hab]
        · have his : i ∉ s := by simpa [hia] using hi
          have hib : i ≠ b := by intro h; subst i; exact his hb
          simp [v, bump, hia, hib, hz i his]
      have hi := ih (s.erase a) (erase_ssubset ha) v hv hvz
      have he : pair G u u ≤ pair G v v := by
        rw [show pair G v v = _ from energy_merge G u a b hn]
        nlinarith [mul_nonneg (hu a) (sub_nonneg.mpr hd)]
      have hm : (∑ i, v i) = ∑ i, u i := mass_merge u a b
      rw [hm] at hi
      have hrr : 0 ≤ (r : ℝ)-1 := by
        have h : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
        linarith
      exact (mul_le_mul_of_nonneg_left he hrr).trans hi

end WeightedGraph
