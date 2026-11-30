module

public import UniformCardinality
public import CardinalityArithmetic

@[expose] public section

/-!
# Counting full fibres in coordinate-tagged sunflower-free families

This is a direct cardinality argument. It does not infer cardinality from
private certificates or Kraft mass: it counts complete, disjoint fibres and
uses the ordinary uniform-family counting bound at the nonbinary terminal.
-/

namespace SunflowerCardinality

open Finset NonlinearPrivate

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Deleting a point common to every row preserves the number of actual rows. -/
theorem strip_card {F : Finset (Finset α)} {x : α}
    (hx : ∀ A ∈ F, x ∈ A) : (strip F x).card = F.card :=
  card_image_iff.mpr (erase_injective hx)

/-- The exact full-fibre counting induction for a nonempty genuine code. -/
theorem code_card_bound_nonempty (r : ℕ) (hr : 3 ≤ r) (coord : α → ι) :
    ∀ I (F : Finset (Finset α)), F.Nonempty → Genuine coord I F →
      SunflowerFree r F → F.card ≤ bound r I.card (k coord I F) := by
  classical
  intro I
  exact Finset.strongInductionOn I (fun I ih => by
    intro F hF hG hSF
    let K := k coord I F
    by_cases hall : nonbinary coord I F = I
    · have hK : k coord I F = I.card := congrArg Finset.card hall
      simpa only [hK, bound, Nat.sub_self, pow_zero, one_mul, factor] using
        uniform_card_le_factorial r I.card hr F (genuine_uniform hG) hSF
    · have hex : ∃ i ∈ I, i ∉ nonbinary coord I F := by
        by_contra hn
        apply hall
        apply Subset.antisymm (filter_subset _ _)
        intro i hi
        by_contra hni
        exact hn ⟨i, hi, hni⟩
      obtain ⟨i, hiI, hiK⟩ := hex
      have htwo : (used coord F i).card ≤ 2 := by
        have h : ¬ 3 ≤ (used coord F i).card :=
          fun h => hiK (mem_filter.mpr ⟨hiI, h⟩)
        omega
      obtain ⟨W, hW⟩ := hF
      have hiW : i ∈ W.image coord := (hG W hW).1.symm ▸ hiI
      obtain ⟨x, hxW, hxi⟩ := mem_image.mp hiW
      have hxused : x ∈ used coord F i :=
        mem_filter.mpr ⟨mem_biUnion.mpr ⟨W, hW, hxW⟩, hxi⟩
      let E := F.filter fun A => x ∈ A
      have hEF : E ⊆ F := filter_subset _ _
      have hxE : ∀ A ∈ E, x ∈ A := fun A hA => (mem_filter.mp hA).2
      have hEne : E.Nonempty := ⟨W, mem_filter.mpr ⟨hW, hxW⟩⟩
      have hxI : coord x ∈ I := hxi.symm ▸ hiI
      let D := strip E x
      have hDG := genuine_strip (genuine_mono hG hEF) hxE
      have hDSF := strip_free (sunflowerFree_mono hSF hEF) hxE
      have hcD := ih _ (erase_ssubset hxI) D (hEne.image _) hDG hDSF
      have hkd : k coord (I.erase (coord x)) D ≤ K := k_strip_le hEF x
      -- The removed coordinate was not nonbinary in the original family.
      -- Consequently the original nonbinary set fits inside the child rank.
      have hKchild : K ≤ (I.erase (coord x)).card := by
        apply card_le_card
        intro j hj
        refine mem_erase.mpr ⟨?_, (mem_filter.mp hj).1⟩
        intro he
        apply hiK
        simpa only [he, hxi] using hj
      have hEc : E.card ≤ bound r (I.erase (coord x)).card K := by
        calc
          E.card = D.card := (strip_card hxE).symm
          _ ≤ bound r (I.erase (coord x)).card (k coord (I.erase (coord x)) D) := hcD
          _ ≤ bound r (I.erase (coord x)).card K := bound_mono hr hkd hKchild
      have hstep : bound r I.card K = 2 * bound r (I.erase (coord x)).card K := by
        have hn : I.card = (I.erase (coord x)).card + 1 := by
          have := card_erase_of_mem hxI
          have := card_pos.mpr ⟨coord x, hxI⟩
          omega
        rw [hn]
        exact bound_succ hr hKchild
      by_cases hcommon : ∀ A ∈ F, x ∈ A
      · have hEeq : E = F := by
          ext A
          simp only [E, mem_filter]
          exact ⟨And.left, fun h => ⟨h, hcommon A h⟩⟩
        rw [hEeq] at hEc
        change F.card ≤ bound r I.card K
        omega
      · push Not at hcommon
        obtain ⟨V, hV, hxV⟩ := hcommon
        have hiV : i ∈ V.image coord := (hG V hV).1.symm ▸ hiI
        obtain ⟨y, hyV, hyi⟩ := mem_image.mp hiV
        have hxy : x ≠ y := by
          intro he
          exact hxV (he.symm ▸ hyV)
        have hyused : y ∈ used coord F i :=
          mem_filter.mpr ⟨mem_biUnion.mpr ⟨V, hV, hyV⟩, hyi⟩
        have hlabels : used coord F i = {x, y} := by
          apply (eq_of_subset_of_card_le (by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption) ?_).symm
          simpa [hxy] using htwo
        have hsplit : ∀ A ∈ F, x ∈ A ∨ y ∈ A := by
          intro A hA
          have hiA : i ∈ A.image coord := (hG A hA).1.symm ▸ hiI
          obtain ⟨z, hzA, hzi⟩ := mem_image.mp hiA
          have hzu : z ∈ used coord F i :=
            mem_filter.mpr ⟨mem_biUnion.mpr ⟨A, hA, hzA⟩, hzi⟩
          rw [hlabels] at hzu
          rcases mem_insert.mp hzu with rfl | hz
          · exact Or.inl hzA
          · exact Or.inr (mem_singleton.mp hz ▸ hzA)
        have hexcl : ∀ A ∈ F, x ∈ A → y ∉ A := by
          intro A hA hxA hyA
          exact hxy ((hG A hA).2 hxA hyA (hxi.trans hyi.symm))
        let E' := F.filter fun A => y ∈ A
        have hE'F : E' ⊆ F := filter_subset _ _
        have hyE' : ∀ A ∈ E', y ∈ A := fun A hA => (mem_filter.mp hA).2
        have hE'ne : E'.Nonempty := ⟨V, mem_filter.mpr ⟨hV, hyV⟩⟩
        have hyI : coord y ∈ I := hyi.symm ▸ hiI
        let D' := strip E' y
        have hD'G := genuine_strip (genuine_mono hG hE'F) hyE'
        have hcD' := ih _ (erase_ssubset hyI) D' (hE'ne.image _)
          hD'G (strip_free (sunflowerFree_mono hSF hE'F) hyE')
        have hkD' : k coord (I.erase (coord y)) D' ≤ K := k_strip_le hE'F y
        have hKchild' : K ≤ (I.erase (coord y)).card := by
          simpa only [hxi, hyi] using hKchild
        have hEc' : E'.card ≤ bound r (I.erase (coord x)).card K := by
          calc
            E'.card = D'.card := (strip_card hyE').symm
            _ ≤ bound r (I.erase (coord y)).card (k coord (I.erase (coord y)) D') := hcD'
            _ ≤ bound r (I.erase (coord y)).card K := bound_mono hr hkD' hKchild'
            _ = bound r (I.erase (coord x)).card K := by rw [hxi, hyi]
        have hunion : E ∪ E' = F := by
          ext A
          simp only [mem_union, E, E', mem_filter]
          exact ⟨fun h => h.elim And.left And.left, fun hA => (hsplit A hA).elim
            (fun hxA => Or.inl ⟨hA, hxA⟩) (fun hyA => Or.inr ⟨hA, hyA⟩)⟩
        have hdisj : Disjoint E E' := disjoint_left.mpr fun A hA hA' =>
          hexcl A (hEF hA) (hxE A hA) (hyE' A hA')
        have hcard : F.card = E.card + E'.card := by
          rw [← hunion, card_union_of_disjoint hdisj]
        change F.card ≤ bound r I.card K
        omega)

/-- The cardinality bound, including the empty family. Here `k` counts
coordinates with at least three actual used labels. -/
theorem code_card_bound {r : ℕ} (hr : 3 ≤ r) {coord : α → ι} {I : Finset ι}
    {F : Finset (Finset α)} (hG : Genuine coord I F) (hSF : SunflowerFree r F) :
    F.card ≤ bound r I.card (k coord I F) := by
  classical
  by_cases hF : F.Nonempty
  · exact code_card_bound_nonempty r hr coord I F hF hG hSF
  · have hzero : F = ∅ := not_nonempty_iff_eq_empty.mp hF
    simp only [hzero, card_empty, Nat.zero_le]

/-- Expanded cardinality statement for genuine coordinate-tagged families. -/
theorem code_card_le_factorial {r : ℕ} (hr : 3 ≤ r) {coord : α → ι} {I : Finset ι}
    {F : Finset (Finset α)} (hG : Genuine coord I F) (hSF : SunflowerFree r F) :
    F.card ≤ 2 ^ (I.card - k coord I F) * (r - 1) ^ (k coord I F) *
      (k coord I F).factorial := by
  simpa only [bound, factor, Nat.mul_assoc] using code_card_bound hr hG hSF

/-- A fully explicit exponential consequence of the full-fibre count. -/
theorem code_card_le_exp {r : ℕ} (hr : 3 ≤ r) {coord : α → ι} {I : Finset ι}
    {F : Finset (Finset α)} (hG : Genuine coord I F) (hSF : SunflowerFree r F) :
    F.card ≤ 2 ^ (I.card + (r - 2) * (k coord I F) * (k coord I F)) :=
  (code_card_bound hr hG hSF).trans (bound_le_exp hr (card_filter_le _ _))

/-- Few nonbinary coordinates give an exponential-in-rank cardinality bound.
The hypothesis concerns actual used labels, including every positive fibre. -/
theorem code_card_le_exp_of_sq_le {r b : ℕ} (hr : 3 ≤ r) {coord : α → ι}
    {I : Finset ι} {F : Finset (Finset α)} (hG : Genuine coord I F)
    (hSF : SunflowerFree r F) (hb : k coord I F * k coord I F ≤ b * I.card) :
    F.card ≤ 2 ^ (((r - 2) * b + 1) * I.card) :=
  (code_card_bound hr hG hSF).trans
    (bound_le_exp_of_sq_le hr (card_filter_le _ _) hb)

/-- The sunflower-free-three specialization has exponent `(b+1)*rank`. -/
theorem code_card_three_le_exp_of_sq_le {b : ℕ} {coord : α → ι}
    {I : Finset ι} {F : Finset (Finset α)} (hG : Genuine coord I F)
    (hSF : SunflowerFree 3 F) (hb : k coord I F * k coord I F ≤ b * I.card) :
    F.card ≤ 2 ^ ((b + 1) * I.card) :=
  (code_card_bound (by decide : 3 ≤ 3) hG hSF).trans
    (bound_three_le_exp_of_sq_le (card_filter_le _ _) hb)

end SunflowerCardinality
