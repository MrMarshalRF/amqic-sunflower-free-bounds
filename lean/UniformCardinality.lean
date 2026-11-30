module

public import NonlinearPrivate
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-!
# A cardinality bound from ordinary covers and full point links

The family is an actual finite set of finite sets. No private-price,
cardinality, skew-pair, or prescribed-cover premise is assumed.
-/

namespace SunflowerCardinality

open Finset

variable {α : Type*} [DecidableEq α]

/-- Erasing a common point preserves the cardinality of the entire family. -/
theorem strip_card_eq {F : Finset (Finset α)} {x : α}
    (hx : ∀ A ∈ F, x ∈ A) : (NonlinearPrivate.strip F x).card = F.card := by
  classical
  exact card_image_iff.mpr (NonlinearPrivate.erase_injective hx)

/-- A finite simple uniform family with no `r`-sunflower has at most
`(r-1)^n * n!` rows. The statement includes empty families and rank zero. -/
theorem uniform_card_le_factorial (r n : ℕ) (_hr : 3 ≤ r)
    (F : Finset (Finset α)) (hU : NonlinearPrivate.Uniform n F)
    (hSF : NonlinearPrivate.SunflowerFree r F) : F.card ≤ (r-1)^n * n.factorial := by
  classical
  induction n generalizing F with
  | zero =>
    have hsub : F ⊆ {∅} := by
      intro A hA
      exact mem_singleton.mpr (card_eq_zero.mp (hU A hA))
    simpa using card_le_card hsub
  | succ n ih =>
    obtain ⟨X, hX, hXcard⟩ := NonlinearPrivate.exists_small_cover
      (by omega : 0 < n+1) hU hSF
    let E : α → Finset (Finset α) := fun x => F.filter fun A => x ∈ A
    have hlink : ∀ x ∈ X, (E x).card ≤ (r-1)^n * n.factorial := by
      intro x _
      have hEF : E x ⊆ F := filter_subset _ _
      have hx : ∀ A ∈ E x, x ∈ A := fun A hA => (mem_filter.mp hA).2
      have hEU : NonlinearPrivate.Uniform (n+1) (E x) :=
        fun A hA => hU A (hEF hA)
      have hDSF := NonlinearPrivate.strip_free
        (NonlinearPrivate.sunflowerFree_mono hSF hEF) hx
      have hbound' := ih (NonlinearPrivate.strip (E x) x)
        (NonlinearPrivate.strip_uniform hEU hx) hDSF
      rwa [strip_card_eq hx] at hbound'
    have hsub : F ⊆ X.biUnion E := by
      intro A hA
      obtain ⟨x, hxA, hxX⟩ := not_disjoint_iff.mp (hX A hA)
      exact mem_biUnion.mpr ⟨x, hxX, mem_filter.mpr ⟨hA, hxA⟩⟩
    calc
      F.card ≤ (X.biUnion E).card := card_le_card hsub
      _ ≤ X.card * ((r-1)^n * n.factorial) := card_biUnion_le_card_mul X E _ hlink
      _ ≤ ((r-1)*(n+1)) * ((r-1)^n * n.factorial) :=
        Nat.mul_le_mul_right _ hXcard
      _ = (r-1)^(n+1) * (n+1).factorial := by
        rw [pow_succ, Nat.factorial_succ]
        ac_rfl

end SunflowerCardinality
