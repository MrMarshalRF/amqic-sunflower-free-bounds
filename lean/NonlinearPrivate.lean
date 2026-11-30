module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Tauto

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Integral private certificates for finite uniform families

All families are actual finite sets of finite sets; in particular no repeated
rows or representative-only fibres occur in the definitions below.
-/

namespace NonlinearPrivate

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

def Sunflower (S : Finset (Finset α)) : Prop :=
  ∃ K : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

/-- No sunflower with at least `r` distinct actual rows, including empty cores. -/
def SunflowerFree (r : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ S ⊆ F, r ≤ S.card → ¬ Sunflower S

def Uniform (n : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, A.card = n

/-- An outside-target point set hitting every other actual row. -/
def Certificate (F : Finset (Finset α)) (A Q : Finset α) : Prop :=
  Disjoint A Q ∧ ∀ B ∈ F, B ≠ A → ¬ Disjoint B Q

theorem sunflowerFree_mono {r : ℕ} {F E : Finset (Finset α)}
    (h : SunflowerFree r F) (hEF : E ⊆ F) : SunflowerFree r E :=
  fun S hS hcard => h S (Subset.trans hS hEF) hcard

theorem sunflower_mono {S T : Finset (Finset α)} (h : Sunflower S) (hTS : T ⊆ S) :
    Sunflower T := by
  obtain ⟨K,hK⟩ := h
  exact ⟨K,fun A hA B hB hne => hK A (hTS hA) B (hTS hB) hne⟩

/-- The convenient hereditary definition is equivalent to forbidding exactly
`r` distinct rows with a common pairwise intersection. -/
theorem sunflowerFree_iff_exact {r : ℕ} {F : Finset (Finset α)} :
    SunflowerFree r F ↔ ∀ S ⊆ F, S.card = r → ¬ Sunflower S := by
  constructor
  · intro h S hS hc
    exact h S hS (by omega)
  · intro h S hS hc hflower
    obtain ⟨T,hTS,hTcard⟩ := exists_subset_card_eq hc
    exact h T (hTS.trans hS) hTcard (sunflower_mono hflower hTS)

theorem exists_certificate {n : ℕ} {F : Finset (Finset α)}
    (hU : Uniform n F) {A : Finset α} (hA : A ∈ F) :
    ∃ Q, Certificate F A Q := by
  classical
  refine ⟨F.biUnion id \ A, ?_, ?_⟩
  · exact disjoint_left.mpr fun x hxa hxq => (mem_sdiff.mp hxq).2 hxa
  · intro B hB hBA hdis
    have hsub : B ⊆ A := by
      intro x hx
      by_contra hxa
      have hxQ : x ∈ F.biUnion id \ A :=
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨B, hB, hx⟩, hxa⟩
      exact disjoint_left.mp hdis hx hxQ
    exact hBA (eq_of_subset_of_card_le hsub (by rw [hU A hA, hU B hB]))

/-- The genuine minimum certificate cardinality; the irrelevant infeasible
case is assigned zero. `price_spec` proves feasibility for every actual row of
a uniform family, and `price_le` proves minimality there. -/
noncomputable def price (F : Finset (Finset α)) (A : Finset α) : ℕ :=
  by
    classical
    exact if h : ∃ m : ℕ, ∃ Q, Certificate F A Q ∧ Q.card = m then Nat.find h else 0

theorem price_spec {n : ℕ} {F : Finset (Finset α)} (hU : Uniform n F)
    {A : Finset α} (hA : A ∈ F) :
    ∃ Q, Certificate F A Q ∧ Q.card = price F A := by
  classical
  obtain ⟨Q, hQ⟩ := exists_certificate hU hA
  have h : ∃ m : ℕ, ∃ Q, Certificate F A Q ∧ Q.card = m :=
    ⟨Q.card, Q, hQ, rfl⟩
  simpa only [price, dite_eq_left h] using Nat.find_spec h

theorem price_le {F : Finset (Finset α)} {A Q : Finset α}
    (hQ : Certificate F A Q) : price F A ≤ Q.card := by
  classical
  have h : ∃ m : ℕ, ∃ Q, Certificate F A Q ∧ Q.card = m :=
    ⟨Q.card, Q, hQ, rfl⟩
  simpa only [price, dite_eq_left h] using Nat.find_min' h ⟨Q, hQ, rfl⟩

@[simp] theorem price_singleton (A : Finset α) : price {A} A = 0 := by
  have h : Certificate {A} A ∅ := by
    refine ⟨by simp, ?_⟩
    intro B hB hne
    exact (hne (mem_singleton.mp hB)).elim
  have := price_le h
  simpa using this

/-- Recursive form avoids truncated subtraction in the combinatorial proof. -/
def Q (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Q r n + ((r - 1) * (n + 1) - 1)

@[simp] theorem Q_zero (r : ℕ) : Q r 0 = 0 := rfl
@[simp] theorem Q_succ (r n : ℕ) :
    Q r (n+1) = Q r n + ((r-1)*(n+1)-1) := rfl

theorem Q_three (n : ℕ) : Q 3 n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Q_succ, ih, Nat.mul_add, Nat.add_mul]; omega

def Cover (F : Finset (Finset α)) (X : Finset α) : Prop :=
  ∀ A ∈ F, ¬ Disjoint A X

private theorem union_card_le {n : ℕ} {M : Finset (Finset α)}
    (h : Uniform n M) : (M.biUnion id).card ≤ M.card * n := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | @insert A M hAM ih =>
    rw [biUnion_insert, card_insert_of_notMem hAM]
    calc
      (A ∪ M.biUnion id).card ≤ A.card + (M.biUnion id).card := card_union_le _ _
      _ ≤ n + M.card * n := Nat.add_le_add (le_of_eq (h A (mem_insert_self _ _)))
        (ih (fun B hB => h B (mem_insert_of_mem hB)))
      _ = (M.card + 1) * n := by simp [Nat.add_mul, Nat.add_comm]

/-- Maximal disjoint rows give a small ordinary cover. -/
theorem exists_small_cover {r n : ℕ} {F : Finset (Finset α)}
    (hn : 0 < n) (hU : Uniform n F) (hSF : SunflowerFree r F) :
    ∃ X, Cover F X ∧ X.card ≤ (r-1)*n := by
  classical
  let D := F.powerset.filter fun M =>
    ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B
  have hempty : ∅ ∈ D := by simp [D]
  obtain ⟨M, hMD, hmax⟩ := D.exists_max_image Finset.card ⟨∅, hempty⟩
  have hMF : M ⊆ F := (mem_filter.mp hMD).1 |> mem_powerset.mp
  have hpair := (mem_filter.mp hMD).2
  have hsmall : M.card < r := by
    by_contra h
    apply hSF M hMF (Nat.le_of_not_gt h)
    refine ⟨∅, ?_⟩
    intro A hA B hB hne
    exact disjoint_iff_inter_eq_empty.mp (hpair A hA B hB hne)
  refine ⟨M.biUnion id, ?_, ?_⟩
  · intro A hA hdis
    have hAM : A ∉ M := by
      intro hAM
      have haa : Disjoint A A := hdis.mono_right (subset_biUnion_of_mem id hAM)
      have hzero : A = ∅ := disjoint_self.mp haa
      have hnzero : n = 0 := by simpa [hzero] using (hU A hA).symm
      omega
    have hnew : insert A M ∈ D := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hA hMF), ?_⟩
      intro B hB C hC hBC
      rcases mem_insert.mp hB with rfl | hBM
      · rcases mem_insert.mp hC with rfl | hCM
        · exact (hBC rfl).elim
        · exact hdis.mono_right (subset_biUnion_of_mem id hCM)
      · rcases mem_insert.mp hC with rfl | hCM
        · exact (hdis.mono_right (subset_biUnion_of_mem id hBM)).symm
        · exact hpair B hBM C hCM hBC
    have := hmax _ hnew
    rw [card_insert_of_notMem hAM] at this
    omega
  · exact (union_card_le (fun A hA => hU A (hMF hA))).trans
      (Nat.mul_le_mul_right n (by omega))

/-- A minimum-cardinality subcover has an exclusive actual row at every point. -/
theorem minimal_cover {F : Finset (Finset α)} {Y : Finset α}
    (hY : Cover F Y) :
    ∃ X ⊆ Y, Cover F X ∧
      ∀ x ∈ X, ∃ A ∈ F, A ∩ X = {x} := by
  classical
  let D := Y.powerset.filter (Cover F)
  have hYD : Y ∈ D := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hY⟩
  obtain ⟨X, hXD, hmin⟩ := D.exists_min_image Finset.card ⟨Y, hYD⟩
  have hXY : X ⊆ Y := mem_powerset.mp (mem_filter.mp hXD).1
  have hX : Cover F X := (mem_filter.mp hXD).2
  refine ⟨X, hXY, hX, ?_⟩
  intro x hx
  have hnot : ¬ Cover F (X.erase x) := by
    intro hcov
    have hXD' : X.erase x ∈ D := mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) hXY), hcov⟩
    have hmincard : X.card ≤ (X.erase x).card := hmin _ hXD'
    have herase : (X.erase x).card = X.card - 1 := card_erase_of_mem hx
    have hpos : 0 < X.card := card_pos.mpr ⟨x,hx⟩
    omega
  simp only [Cover, not_forall, not_not] at hnot
  obtain ⟨A, hA, hdis⟩ := hnot
  obtain ⟨z, hzA, hzX⟩ := not_disjoint_iff.mp (hX A hA)
  have hzx : z = x := by
    by_contra hz
    exact disjoint_left.mp hdis hzA (mem_erase.mpr ⟨hz, hzX⟩)
  refine ⟨A, hA, ?_⟩
  ext z
  simp only [mem_inter, mem_singleton]
  constructor
  · intro ⟨hzA, hzX⟩
    by_contra hz
    exact disjoint_left.mp hdis hzA (mem_erase.mpr ⟨hz, hzX⟩)
  · rintro rfl
    exact ⟨hzx ▸ hzA, hx⟩

def strip (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  F.image (fun A => A.erase x)

theorem erase_injective {F : Finset (Finset α)} {x : α}
    (hx : ∀ A ∈ F, x ∈ A) : Set.InjOn (fun A => A.erase x) (F : Set (Finset α)) := by
  intro A hA B hB he
  simpa only [insert_erase (hx A hA), insert_erase (hx B hB)] using
    congrArg (insert x) he

theorem strip_uniform {n : ℕ} {F : Finset (Finset α)} {x : α}
    (hU : Uniform (n+1) F) (hx : ∀ A ∈ F, x ∈ A) : Uniform n (strip F x) := by
  intro B hB
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
  have := card_erase_of_mem (hx A hA)
  have := hU A hA
  omega

theorem strip_free {r : ℕ} {F : Finset (Finset α)} {x : α}
    (hSF : SunflowerFree r F) (hx : ∀ A ∈ F, x ∈ A) :
    SunflowerFree r (strip F x) := by
  classical
  intro S hS hcard ⟨K, hK⟩
  have habsent : ∀ A ∈ S, x ∉ A := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (hS hA)
    simp
  let T := S.image (insert x)
  have hTF : T ⊆ F := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
    obtain ⟨C, hC, rfl⟩ := mem_image.mp (hS hB)
    simpa only [insert_erase (hx C hC)] using hC
  have hcardT : T.card = S.card := by
    apply card_image_iff.mpr
    intro A hA B hB he
    have := congrArg (fun A : Finset α => A.erase x) he
    simpa [habsent A hA, habsent B hB] using this
  apply hSF T hTF (hcardT ▸ hcard)
  refine ⟨insert x K, ?_⟩
  intro A hA B hB hne
  obtain ⟨A', hA', rfl⟩ := mem_image.mp hA
  obtain ⟨B', hB', rfl⟩ := mem_image.mp hB
  have he : A' ≠ B' := fun he => hne (congrArg (insert x) he)
  rw [← hK A' hA' B' hB' he]
  ext z
  simp only [mem_inter, mem_insert]
  tauto

theorem lift_strip_certificate {F : Finset (Finset α)} {x : α}
    (hx : ∀ A ∈ F, x ∈ A) {A Q : Finset α} (hA : A ∈ F)
    (hQ : Certificate (strip F x) (A.erase x) Q) :
    Certificate F A (Q.erase x) := by
  constructor
  · apply disjoint_left.mpr
    intro y hyA hyQ
    exact disjoint_left.mp hQ.1 (mem_erase.mpr ⟨(mem_erase.mp hyQ).1, hyA⟩)
      (mem_erase.mp hyQ).2
  · intro B hB hBA
    have hne : B.erase x ≠ A.erase x :=
      fun he => hBA (erase_injective hx hB hA he)
    obtain ⟨y, hyB, hyQ⟩ := not_disjoint_iff.mp
      (hQ.2 _ (mem_image.mpr ⟨B, hB, rfl⟩) hne)
    exact not_disjoint_iff.mpr ⟨y, (mem_erase.mp hyB).2,
      mem_erase.mpr ⟨(mem_erase.mp hyB).1, hyQ⟩⟩

/-- Every nonempty finite uniform sunflower-free family has an actual cheap
target. This is a minimum-target theorem, with no prescribed-target premise. -/
theorem quadratic_certificate (r : ℕ) (_hr : 3 ≤ r) :
    ∀ n (F : Finset (Finset α)), F.Nonempty → Uniform n F → SunflowerFree r F →
      ∃ A ∈ F, ∃ Q', Certificate F A Q' ∧ Q'.card ≤ Q r n := by
  classical
  intro n
  induction n with
  | zero =>
    intro F hF hU hSF
    obtain ⟨A, hA⟩ := hF
    refine ⟨A, hA, ∅, ⟨by simp, ?_⟩, by simp⟩
    intro B hB hne
    have ha : A = ∅ := card_eq_zero.mp (hU A hA)
    have hb : B = ∅ := card_eq_zero.mp (hU B hB)
    exact (hne (hb.trans ha.symm)).elim
  | succ n ih =>
    intro F hF hU hSF
    obtain ⟨Y, hY, hYcard⟩ := exists_small_cover (by omega) hU hSF
    obtain ⟨X, hXY, hX, hexcl⟩ := minimal_cover hY
    have hXcard : X.card ≤ (r-1)*(n+1) := (card_le_card hXY).trans hYcard
    have hXne : X.Nonempty := by
      obtain ⟨A, hA⟩ := hF
      exact (not_disjoint_iff.mp (hX A hA)).choose_spec.2 |> fun hx => ⟨_, hx⟩
    obtain ⟨x, hxX⟩ := hXne
    let E := F.filter fun A => Disjoint A (X.erase x)
    obtain ⟨W, hWF, hWX⟩ := hexcl x hxX
    have hWE : W ∈ E := by
      refine mem_filter.mpr ⟨hWF, disjoint_left.mpr ?_⟩
      intro y hyW hyX
      have hy : y ∈ W ∩ X := mem_inter.mpr ⟨hyW, (mem_erase.mp hyX).2⟩
      rw [hWX] at hy
      exact (mem_erase.mp hyX).1 (mem_singleton.mp hy)
    have hEF : E ⊆ F := filter_subset _ _
    have hcommon : ∀ A ∈ E, x ∈ A := by
      intro A hA
      obtain ⟨y, hyA, hyX⟩ := not_disjoint_iff.mp (hX A (hEF hA))
      have he : y = x := by
        by_contra h
        exact disjoint_left.mp (mem_filter.mp hA).2 hyA (mem_erase.mpr ⟨h, hyX⟩)
      exact he ▸ hyA
    have hEU : Uniform (n+1) E := fun A hA => hU A (hEF hA)
    obtain ⟨B, hB, R, hR, hRcard⟩ := ih (strip E x)
      ⟨W.erase x, mem_image.mpr ⟨W, hWE, rfl⟩⟩
      (strip_uniform hEU hcommon) (strip_free (sunflowerFree_mono hSF hEF) hcommon)
    obtain ⟨A, hAE, hAB⟩ := mem_image.mp hB
    subst B
    have hinner := lift_strip_certificate hcommon hAE hR
    refine ⟨A, hEF hAE, X.erase x ∪ R.erase x, ?_, ?_⟩
    · constructor
      · exact disjoint_union_right.mpr ⟨(mem_filter.mp hAE).2, hinner.1⟩
      · intro C hCF hCA hdis
        have hCE : C ∈ E := mem_filter.mpr ⟨hCF, (disjoint_union_right.mp hdis).1⟩
        exact hinner.2 C hCE hCA (disjoint_union_right.mp hdis).2
    · have h1 := card_union_le (X.erase x) (R.erase x)
      have h2 : (R.erase x).card ≤ R.card := card_erase_le
      have h3 := card_erase_of_mem hxX
      rw [Q_succ]
      omega

theorem quadratic_price {r n : ℕ} (hr : 3 ≤ r)
    {F : Finset (Finset α)} (hF : F.Nonempty) (hU : Uniform n F)
    (hSF : SunflowerFree r F) : ∃ A ∈ F, price F A ≤ Q r n := by
  obtain ⟨A, hA, R, hR, hcard⟩ := quadratic_certificate r hr n F hF hU hSF
  exact ⟨A, hA, (price_le hR).trans hcard⟩

theorem Q_step_ge {r : ℕ} (hr : 3 ≤ r) (n : ℕ) : Q r n + 1 ≤ Q r (n+1) := by
  rw [Q_succ]
  have h : 2 ≤ r-1 := by omega
  have : 2 ≤ (r-1)*(n+1) := by nlinarith
  omega

theorem Q_mono {r : ℕ} (hr : 3 ≤ r) : Monotone (Q r) :=
  monotone_nat_of_le_succ fun n => (Nat.le_succ _).trans (Q_step_ge hr n)

theorem Q_ge {r : ℕ} (hr : 3 ≤ r) (n : ℕ) : n ≤ Q r n := by
  induction n with
  | zero => simp
  | succ n ih => exact (Nat.succ_le_succ ih).trans (Q_step_ge hr n)

theorem Q_excess_mono {r : ℕ} (hr : 3 ≤ r) : Monotone (fun n => Q r n - n) := by
  apply monotone_nat_of_le_succ
  intro n
  have := Q_step_ge hr n
  have := Q_ge hr n
  omega

theorem Q_closed {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    2 * (Q r n + n) = (r-1)*n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Q_succ]
    have h : 1 ≤ (r-1)*(n+1) := by
      have hh : 2 ≤ r-1 := by omega
      nlinarith
    have hsub : (r-1)*(n+1)-1+1 = (r-1)*(n+1) := Nat.sub_add_cancel h
    nlinarith

theorem Q_formula {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    Q r n = (r-1)*n*(n+1)/2-n := by
  have := Q_closed hr n
  omega

variable {ι : Type*} [DecidableEq ι]

/-- Coordinate-tagged finite simple code on the exact physical coordinates `I`. -/
def Genuine (coord : α → ι) (I : Finset ι) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, A.image coord = I ∧ Set.InjOn coord (A : Set α)

def used (coord : α → ι) (F : Finset (Finset α)) (i : ι) : Finset α :=
  (F.biUnion id).filter fun x => coord x = i

/-- Nonbinary means at least THREE actual used labels. -/
def nonbinary (coord : α → ι) (I : Finset ι) (F : Finset (Finset α)) : Finset ι :=
  I.filter fun i => 3 ≤ (used coord F i).card

def k (coord : α → ι) (I : Finset ι) (F : Finset (Finset α)) : ℕ :=
  (nonbinary coord I F).card

theorem genuine_uniform {coord : α → ι} {I : Finset ι} {F : Finset (Finset α)}
    (hG : Genuine coord I F) : Uniform I.card F := by
  intro A hA
  have := card_image_iff.mpr (hG A hA).2
  rw [(hG A hA).1] at this
  exact this.symm

theorem genuine_mono {coord : α → ι} {I : Finset ι} {F E : Finset (Finset α)}
    (hG : Genuine coord I F) (hEF : E ⊆ F) : Genuine coord I E :=
  fun A hA => hG A (hEF hA)

theorem genuine_strip {coord : α → ι} {I : Finset ι} {F : Finset (Finset α)}
    (hG : Genuine coord I F) {x : α} (hx : ∀ A ∈ F, x ∈ A) :
    Genuine coord (I.erase (coord x)) (strip F x) := by
  classical
  intro A hA
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
  refine ⟨?_, (hG B hB).2.mono (erase_subset _ _)⟩
  ext i
  simp only [mem_image, mem_erase]
  constructor
  · rintro ⟨y, ⟨hyx, hyB⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · intro he
      exact hyx ((hG B hB).2 hyB (hx B hB) he)
    · rw [← (hG B hB).1]
      exact mem_image.mpr ⟨y, hyB, rfl⟩
  · rintro ⟨hix, hiI⟩
    rw [← (hG B hB).1] at hiI
    obtain ⟨y, hyB, rfl⟩ := mem_image.mp hiI
    exact ⟨y, ⟨fun he => hix (congrArg coord he), hyB⟩, rfl⟩

theorem used_mono {coord : α → ι} {F E : Finset (Finset α)}
    (hEF : E ⊆ F) (i : ι) : used coord E i ⊆ used coord F i := by
  intro x hx
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨A, hEF hA, hxA⟩, he⟩

theorem used_strip_subset {coord : α → ι} {F : Finset (Finset α)} (x : α) (i : ι) :
    used coord (strip F x) i ⊆ used coord F i := by
  intro y hy
  obtain ⟨hy, he⟩ := mem_filter.mp hy
  obtain ⟨A, hA, hyA⟩ := mem_biUnion.mp hy
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨B, hB, (mem_erase.mp hyA).2⟩, he⟩

theorem k_strip_le {coord : α → ι} {I : Finset ι} {F E : Finset (Finset α)}
    (hEF : E ⊆ F) (x : α) : k coord (I.erase (coord x)) (strip E x) ≤ k coord I F := by
  apply card_le_card
  intro i hi
  obtain ⟨hi, hc⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨(mem_erase.mp hi).2,
    hc.trans (card_le_card ((used_strip_subset x i).trans (used_mono hEF i)))⟩

noncomputable def kraft (F : Finset (Finset α)) : ℚ := ∑ A ∈ F, (1/2 : ℚ) ^ price F A

@[simp] theorem kraft_singleton (A : Finset α) : kraft {A} = 1 := by
  simp [kraft]

theorem kraft_quadratic {r n : ℕ} (hr : 3 ≤ r) {F : Finset (Finset α)}
    (hF : F.Nonempty) (hU : Uniform n F) (hSF : SunflowerFree r F) :
    (1/2 : ℚ)^Q r n ≤ kraft F := by
  obtain ⟨A, hA, hprice⟩ := quadratic_price hr hF hU hSF
  have hpow : (1/2 : ℚ)^Q r n ≤ (1/2 : ℚ)^price F A :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hprice
  exact hpow.trans (show (1/2 : ℚ)^price F A ≤ kraft F from
    single_le_sum (f := fun B => (1/2 : ℚ)^price F B)
      (fun _ _ => pow_nonneg (by norm_num) _) hA)

/-- A cut avoiding an entire full fibre combines with every inner target. -/
theorem lift_fibre_certificate {F E : Finset (Finset α)} {x : α} {T A R : Finset α}
    (_hEF : E ⊆ F) (hx : ∀ B ∈ E, x ∈ B)
    (havoid : ∀ B ∈ E, Disjoint B T)
    (hkill : ∀ B ∈ F, B ∉ E → ¬ Disjoint B T)
    (hA : A ∈ E) (hR : Certificate (strip E x) (A.erase x) R) :
    Certificate F A (T ∪ R.erase x) := by
  have hinner := lift_strip_certificate hx hA hR
  refine ⟨disjoint_union_right.mpr ⟨havoid A hA, hinner.1⟩, ?_⟩
  intro B hB hBA hdis
  by_cases hBE : B ∈ E
  · exact hinner.2 B hBE hBA (disjoint_union_right.mp hdis).2
  · exact hkill B hB hBE (disjoint_union_right.mp hdis).1

theorem fibre_price_le {n : ℕ} {F E : Finset (Finset α)} {x : α} {T : Finset α}
    (hEF : E ⊆ F) (hU : Uniform n (strip E x)) (hx : ∀ B ∈ E, x ∈ B)
    (havoid : ∀ B ∈ E, Disjoint B T)
    (hkill : ∀ B ∈ F, B ∉ E → ¬ Disjoint B T)
    {A : Finset α} (hA : A ∈ E) :
    price F A ≤ T.card + price (strip E x) (A.erase x) := by
  obtain ⟨R, hR, hcard⟩ := price_spec hU (mem_image.mpr ⟨A, hA, rfl⟩)
  have hcert := lift_fibre_certificate hEF hx havoid hkill hA hR
  exact (price_le hcert).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_erase_le.trans (le_of_eq hcard)) _))

theorem fibre_mass_le {n : ℕ} {F E : Finset (Finset α)} {x : α} {T : Finset α}
    (hEF : E ⊆ F) (hU : Uniform n (strip E x)) (hx : ∀ B ∈ E, x ∈ B)
    (havoid : ∀ B ∈ E, Disjoint B T)
    (hkill : ∀ B ∈ F, B ∉ E → ¬ Disjoint B T) :
    (1/2 : ℚ)^T.card * kraft (strip E x) ≤ ∑ A ∈ E, (1/2 : ℚ)^price F A := by
  classical
  unfold kraft strip
  rw [sum_image (erase_injective hx), mul_sum]
  apply sum_le_sum
  intro A hA
  rw [← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (fibre_price_le hEF hU hx havoid hkill hA)

theorem code_bounds (r : ℕ) (hr : 3 ≤ r) (coord : α → ι) :
    ∀ I (F : Finset (Finset α)), F.Nonempty → Genuine coord I F → SunflowerFree r F →
      (∃ A ∈ F, price F A ≤ I.card - k coord I F + Q r (k coord I F)) ∧
      (1/2 : ℚ)^Q r (k coord I F) ≤ kraft F := by
  classical
  intro I
  exact Finset.strongInductionOn I (fun I ih => by
    intro F hF hG hSF
    let K := k coord I F
    have hKn : K ≤ I.card := card_filter_le _ _
    by_cases hall : nonbinary coord I F = I
    · have hK : K = I.card := congrArg Finset.card hall
      have hp := quadratic_price hr hF (genuine_uniform hG) hSF
      have hz := kraft_quadratic hr hF (genuine_uniform hG) hSF
      have hK' : k coord I F = I.card := hK
      simpa only [hK', Nat.sub_self, Nat.zero_add] using And.intro hp hz
    · have hex : ∃ i ∈ I, i ∉ nonbinary coord I F := by
        by_contra hn
        apply hall
        apply Subset.antisymm (filter_subset _ _)
        intro i hi
        by_contra hni
        exact hn ⟨i,hi,hni⟩
      obtain ⟨i, hiI, hiK⟩ := hex
      have hIpos : 0 < I.card := card_pos.mpr ⟨i,hiI⟩
      have htwo : (used coord F i).card ≤ 2 := by
        have h : ¬ 3 ≤ (used coord F i).card := fun h => hiK (mem_filter.mpr ⟨hiI,h⟩)
        omega
      obtain ⟨W, hW⟩ := hF
      have hiW : i ∈ W.image coord := (hG W hW).1.symm ▸ hiI
      obtain ⟨x, hxW, hxi⟩ := mem_image.mp hiW
      have hxused : x ∈ used coord F i :=
        mem_filter.mpr ⟨mem_biUnion.mpr ⟨W,hW,hxW⟩, hxi⟩
      let E := F.filter fun A => x ∈ A
      have hEF : E ⊆ F := filter_subset _ _
      have hxE : ∀ A ∈ E, x ∈ A := fun A hA => (mem_filter.mp hA).2
      have hEne : E.Nonempty := ⟨W,mem_filter.mpr ⟨hW,hxW⟩⟩
      have hxI : coord x ∈ I := hxi.symm ▸ hiI
      have hIlt : I.erase (coord x) ⊂ I := erase_ssubset hxI
      let D := strip E x
      have hDne : D.Nonempty := hEne.image _
      have hDG := genuine_strip (genuine_mono hG hEF) hxE
      have hDSF := strip_free (sunflowerFree_mono hSF hEF) hxE
      obtain ⟨hpD,hzD⟩ := ih _ hIlt D hDne hDG hDSF
      have hkd : k coord (I.erase (coord x)) D ≤ K := k_strip_le hEF x
      have hkdN : k coord (I.erase (coord x)) D ≤ (I.erase (coord x)).card := card_filter_le _ _
      have hmono := Q_excess_mono hr hkd
      have hqn := Q_ge hr (k coord (I.erase (coord x)) D)
      have hqK := Q_ge hr K
      have hnchild := card_erase_of_mem hxI
      by_cases hcommon : ∀ A ∈ F, x ∈ A
      · have hEeq : E = F := by ext A; simp only [E,mem_filter]; exact ⟨And.left, fun h => ⟨h,hcommon A h⟩⟩
        have havoid : ∀ A ∈ E, Disjoint A (∅ : Finset α) := by simp
        have hkill : ∀ A ∈ F, A ∉ E → ¬ Disjoint A (∅ : Finset α) := by
          intro A hA hn; exact (hn (hEeq.symm ▸ hA)).elim
        obtain ⟨B,hB,hp⟩ := hpD
        obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
        have hprice := fibre_price_le hEF (genuine_uniform hDG) hxE havoid hkill hA
        have hmass := fibre_mass_le hEF (genuine_uniform hDG) hxE havoid hkill
        change price F A ≤ (∅ : Finset α).card + price D (A.erase x) at hprice
        constructor
        · refine ⟨A,hEF hA, ?_⟩
          simp only [card_empty, Nat.zero_add] at hprice
          dsimp [K] at *
          omega
        · have hpow : (1/2 : ℚ)^Q r K ≤ (1/2 : ℚ)^Q r (k coord (I.erase (coord x)) D) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Q_mono hr hkd)
          have hm : kraft D ≤ kraft F := by
            simpa only [card_empty,pow_zero,one_mul,hEeq,kraft,D] using hmass
          exact hpow.trans (hzD.trans hm)
      · -- The second nonempty full child is treated below.
        push Not at hcommon
        obtain ⟨V,hV,hxV⟩ := hcommon
        have hiV : i ∈ V.image coord := (hG V hV).1.symm ▸ hiI
        obtain ⟨y,hyV,hyi⟩ := mem_image.mp hiV
        have hxy : x ≠ y := by intro he; exact hxV (he.symm ▸ hyV)
        have hyused : y ∈ used coord F i :=
          mem_filter.mpr ⟨mem_biUnion.mpr ⟨V,hV,hyV⟩,hyi⟩
        have hlabels : used coord F i = {x,y} := by
          apply (eq_of_subset_of_card_le (by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption) ?_).symm
          simpa [hxy] using htwo
        have hsplit : ∀ A ∈ F, x ∈ A ∨ y ∈ A := by
          intro A hA
          have hiA : i ∈ A.image coord := (hG A hA).1.symm ▸ hiI
          obtain ⟨z,hzA,hzi⟩ := mem_image.mp hiA
          have hzu : z ∈ used coord F i := mem_filter.mpr ⟨mem_biUnion.mpr ⟨A,hA,hzA⟩,hzi⟩
          rw [hlabels] at hzu
          rcases mem_insert.mp hzu with rfl|hz
          · exact Or.inl hzA
          · exact Or.inr (mem_singleton.mp hz ▸ hzA)
        have hexcl : ∀ A ∈ F, x ∈ A → y ∉ A := by
          intro A hA hxA hyA
          exact hxy ((hG A hA).2 hxA hyA (hxi.trans hyi.symm))
        let E' := F.filter fun A => y ∈ A
        have hE'F : E' ⊆ F := filter_subset _ _
        have hyE' : ∀ A ∈ E', y ∈ A := fun A hA => (mem_filter.mp hA).2
        have hE'ne : E'.Nonempty := ⟨V,mem_filter.mpr ⟨hV,hyV⟩⟩
        have hyI : coord y ∈ I := hyi.symm ▸ hiI
        let D' := strip E' y
        have hD'G := genuine_strip (genuine_mono hG hE'F) hyE'
        obtain ⟨_,hzD'⟩ := ih _ (erase_ssubset hyI) D' (hE'ne.image _)
          hD'G (strip_free (sunflowerFree_mono hSF hE'F) hyE')
        have hkD' : k coord (I.erase (coord y)) D' ≤ K := k_strip_le hE'F y
        have havoid : ∀ A ∈ E, Disjoint A ({y} : Finset α) := by
          intro A hA; simpa using hexcl A (hEF hA) (hxE A hA)
        have hkill : ∀ A ∈ F, A ∉ E → ¬ Disjoint A ({y} : Finset α) := by
          intro A hA hn
          have hyA := (hsplit A hA).resolve_left (fun hxA => hn (mem_filter.mpr ⟨hA,hxA⟩))
          simpa using hyA
        have havoid' : ∀ A ∈ E', Disjoint A ({x} : Finset α) := by
          intro A hA
          have hn : x ∉ A := fun hxA => hexcl A (hE'F hA) hxA (hyE' A hA)
          simpa using hn
        have hkill' : ∀ A ∈ F, A ∉ E' → ¬ Disjoint A ({x} : Finset α) := by
          intro A hA hn
          have hxA := (hsplit A hA).resolve_right (fun hyA => hn (mem_filter.mpr ⟨hA,hyA⟩))
          simpa using hxA
        obtain ⟨B,hB,hp⟩ := hpD
        obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
        have hprice := fibre_price_le hEF (genuine_uniform hDG) hxE havoid hkill hA
        change price F A ≤ ({y} : Finset α).card + price D (A.erase x) at hprice
        have hmass := fibre_mass_le hEF (genuine_uniform hDG) hxE havoid hkill
        have hmass' := fibre_mass_le hE'F (genuine_uniform hD'G) hyE' havoid' hkill'
        constructor
        · refine ⟨A,hEF hA, ?_⟩
          simp only [card_singleton] at hprice
          dsimp [K] at *
          omega
        · have hpow := pow_le_pow_of_le_one (a := (1/2 : ℚ)) (by norm_num) (by norm_num) (Q_mono hr hkd)
          have hpow' := pow_le_pow_of_le_one (a := (1/2 : ℚ)) (by norm_num) (by norm_num) (Q_mono hr hkD')
          have hunion : E ∪ E' = F := by
            ext A
            simp only [mem_union,E,E',mem_filter]
            exact ⟨fun h => h.elim And.left And.left,fun hA => (hsplit A hA).elim
              (fun hxA => Or.inl ⟨hA,hxA⟩) (fun hyA => Or.inr ⟨hA,hyA⟩)⟩
          have hdisj : Disjoint E E' := disjoint_left.mpr fun A hA hA' =>
            hexcl A (hEF hA) (hxE A hA) (hyE' A hA')
          have hsum : (∑ A ∈ E, (1/2 : ℚ)^price F A) + (∑ A ∈ E', (1/2 : ℚ)^price F A) = kraft F := by
            rw [← sum_union hdisj,hunion]
            rfl
          simp only [card_singleton,pow_one] at hmass hmass'
          linarith)

theorem minprivate_bound {r : ℕ} (hr : 3 ≤ r) {coord : α → ι} {I : Finset ι}
    {F : Finset (Finset α)} (hF : F.Nonempty) (hG : Genuine coord I F)
    (hSF : SunflowerFree r F) :
    ∃ A ∈ F, price F A ≤ I.card - k coord I F + Q r (k coord I F) :=
  (code_bounds r hr coord I F hF hG hSF).1

theorem kraft_bound {r : ℕ} (hr : 3 ≤ r) {coord : α → ι} {I : Finset ι}
    {F : Finset (Finset α)} (hF : F.Nonempty) (hG : Genuine coord I F)
    (hSF : SunflowerFree r F) :
    (1/2 : ℚ)^Q r (k coord I F) ≤ kraft F :=
  (code_bounds r hr coord I F hF hG hSF).2

theorem minprivate_three {coord : α → ι} {I : Finset ι} {F : Finset (Finset α)}
    (hF : F.Nonempty) (hG : Genuine coord I F) (hSF : SunflowerFree 3 F) :
    ∃ A ∈ F, price F A ≤ I.card + (k coord I F)^2 - k coord I F := by
  have h := minprivate_bound (by decide : 3 ≤ 3) hF hG hSF
  have hk : k coord I F ≤ I.card := card_filter_le _ _
  simpa only [Q_three, pow_two, Nat.sub_add_comm hk] using h

theorem kraft_three {coord : α → ι} {I : Finset ι} {F : Finset (Finset α)}
    (hF : F.Nonempty) (hG : Genuine coord I F) (hSF : SunflowerFree 3 F) :
    (1/2 : ℚ)^((k coord I F)^2) ≤ kraft F := by
  simpa only [Q_three,pow_two] using kraft_bound (by decide : 3 ≤ 3) hF hG hSF

end NonlinearPrivate
