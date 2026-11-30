module

public import LinearCosetSunflower

/-!
# Tagged sets, affine translates, a uniform bound, and product examples

These consequences are derived from this project's independent proof and
standard mathlib. They concern full linear/affine images with arbitrary quotient
alphabets; they do not prove the unrestricted sunflower conjecture.
-/

@[expose] public section

noncomputable section

open Function Module

namespace LinearCosetSunflower

universe u v w

/-- The coordinate definition for a family of words with varying alphabets. -/
def WordSunflower {n r : ℕ} {A : Fin n → Type u}
    (x : Fin r → (i : Fin n) → A i) : Prop :=
  Injective x ∧ ∀ i, (∀ a b, x a i = x b i) ∨ Injective (fun a => x a i)

/-- A word as an `n`-element set of tagged symbols, including varying alphabets. -/
def taggedRow {n : ℕ} {A : Fin n → Type u} (x : (i : Fin n) → A i) :
    Finset (Sigma A) :=
  Finset.univ.map ⟨fun i => ⟨i, x i⟩, by
    intro i j h
    exact congrArg Sigma.fst h⟩

@[simp] theorem mem_taggedRow {n : ℕ} {A : Fin n → Type u}
    (x : (i : Fin n) → A i) (i : Fin n) (a : A i) :
    Sigma.mk i a ∈ taggedRow x ↔ x i = a := by
  classical
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    change Sigma.mk j (x j) = Sigma.mk i a at hj
    cases hj
    rfl
  · intro h
    apply Finset.mem_map.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    change Sigma.mk i (x i) = Sigma.mk i a
    rw [h]

@[simp] theorem taggedRow_card {n : ℕ} {A : Fin n → Type u}
    (x : (i : Fin n) → A i) : (taggedRow x).card = n := by
  simp [taggedRow]

theorem taggedRow_injective {n : ℕ} {A : Fin n → Type u} :
    Injective (@taggedRow n A) := by
  intro x y h
  funext i
  have hm : Sigma.mk i (x i) ∈ taggedRow x := by simp
  rw [h] at hm
  exact (mem_taggedRow y i (x i)).mp hm |>.symm

/-- Standard distinct-set sunflower: every pair of different petals has the
same intersection. The common core may be empty. -/
def SetSunflower {r : ℕ} {X : Type u} (S : Fin r → Finset X) : Prop := by
  classical
  exact Injective S ∧ ∃ core : Finset X, ∀ a b, a ≠ b → S a ∩ S b = core

/-- The tagged-set and coordinate definitions agree for `r ≥ 3`. -/
theorem wordSunflower_iff_tagged {n r : ℕ} {A : Fin n → Type u}
    (hr : 3 ≤ r) (x : Fin r → (i : Fin n) → A i) :
    WordSunflower x ↔ SetSunflower (fun a => taggedRow (x a)) := by
  classical
  let : DecidableEq (Sigma A) := Classical.decEq _
  let a0 : Fin r := ⟨0, by omega⟩
  let a1 : Fin r := ⟨1, by omega⟩
  have h01 : a0 ≠ a1 := by intro h; have := congrArg Fin.val h; simp [a0, a1] at this
  constructor
  · rintro ⟨hx, hc⟩
    refine ⟨taggedRow_injective.comp hx, taggedRow (x a0) ∩ taggedRow (x a1), ?_⟩
    intro a b hab
    ext ⟨i, z⟩
    simp only [Finset.mem_inter, mem_taggedRow]
    rcases hc i with he | hi
    · rw [he a a0, he b a0, he a1 a0]
    · have hp : ¬ (x a i = z ∧ x b i = z) := by
        rintro ⟨ha, hb⟩
        exact hab (hi (ha.trans hb.symm))
      have hq : ¬ (x a0 i = z ∧ x a1 i = z) := by
        rintro ⟨ha, hb⟩
        exact h01 (hi (ha.trans hb.symm))
      simp [hp, hq]
  · rintro ⟨hx, core, hcore⟩
    refine ⟨fun a b h => hx (congrArg taggedRow h), ?_⟩
    intro i
    by_cases hc : ∀ a b, x a i = x b i
    · exact Or.inl hc
    right
    intro a b hab
    by_contra hne
    have hm : Sigma.mk i (x a i) ∈ core := by
      rw [← hcore a b hne]
      simp [hab]
    have hall : ∀ c, x c i = x a i := by
      intro c
      obtain ⟨d, hd⟩ : ∃ d : Fin r, c ≠ d := by
        by_cases hc0 : c = a0
        · exact ⟨a1, hc0 ▸ h01⟩
        · exact ⟨a0, hc0⟩
      have hm' := hm
      rw [← hcore c d hd] at hm'
      exact (mem_taggedRow (x c) i (x a i)).mp (Finset.mem_inter.mp hm').1
    exact hc (fun c d => (hall c).trans (hall d).symm)

variable {F : Type u} [Field F]
variable {V : Type v} [AddCommGroup V] [Module F V]

theorem isSunflower_iff_tagged {n r : ℕ} (K : Fin n → Submodule F V)
    (hr : 3 ≤ r) (x : Fin r → V) :
    IsSunflower K x ↔ SetSunflower (fun a => taggedRow (cosetRow K (x a))) :=
  wordSunflower_iff_tagged hr (fun a => cosetRow K (x a))

section FiniteField

variable [Fintype F] [FiniteDimensional F V]

/-- Field-independent strict bound for the entire full linear row family. -/
theorem full_linear_card_lt_sq_pow {n r : ℕ} (K : Fin n → Submodule F V)
    (hn : 0 < n) (hr : 3 ≤ r) (hK : (⨅ i, K i) = ⊥)
    (hfree : SunflowerFree r K) :
    Nat.card (Set.range (cosetRow K)) < (r ^ 2) ^ n := by
  by_cases hqr : r ≤ Fintype.card F
  · rw [full_linear_card_one_of_field_card_ge K hK hfree hqr]
    have hh : (1 : ℕ) < r ^ 2 := by nlinarith
    simpa using Nat.pow_lt_pow_left hh (Nat.ne_of_gt hn)
  · have hqr' : Fintype.card F < r := by omega
    let q := Fintype.card F
    let k := Nat.clog q r
    have hk : 0 < k := Nat.clog_pos Fintype.one_lt_card (by omega)
    have hp : q ^ k < r ^ 2 := by
      calc
        q ^ k = q ^ (k - 1) * q := by rw [← pow_succ]; congr 1; omega
        _ < r * q := Nat.mul_lt_mul_of_pos_right
          (Nat.pow_pred_clog_lt_self q (by omega)) Fintype.card_pos
        _ < r * r := Nat.mul_lt_mul_of_pos_left hqr' (by omega)
        _ = r ^ 2 := by ring
    calc
      Nat.card (Set.range (cosetRow K)) ≤ q ^ (k * n - 1) :=
        full_linear_card_bound_clog K hn hr hK hfree
      _ ≤ q ^ (k * n) := Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le _ _)
      _ = (q ^ k) ^ n := pow_mul q k n
      _ < (r ^ 2) ^ n := Nat.pow_lt_pow_left hp (Nat.ne_of_gt hn)

/-- The faithful tagged-set family has the same size as its linear word family. -/
theorem full_tagged_card {n : ℕ} (K : Fin n → Submodule F V)
    (hK : (⨅ i, K i) = ⊥) :
    Nat.card (Set.range (fun v => taggedRow (cosetRow K v))) =
      Fintype.card F ^ finrank F V := by
  calc
    _ = Nat.card V :=
      (Nat.card_congr (Equiv.ofInjective _
        (taggedRow_injective.comp (cosetRow_injective K hK)))).symm
    _ = _ := by simpa only [Nat.card_eq_fintype_card] using
      (Module.natCard_eq_pow_finrank (K := F) (V := V))

/-- A set-family version, with set sunflower-freeness stated explicitly. -/
theorem full_tagged_card_lt_sq_pow {n r : ℕ} (K : Fin n → Submodule F V)
    (hn : 0 < n) (hr : 3 ≤ r) (hK : (⨅ i, K i) = ⊥)
    (hfree : ¬ ∃ x : Fin r → V,
      SetSunflower (fun a => taggedRow (cosetRow K (x a)))) :
    Nat.card (Set.range (fun v => taggedRow (cosetRow K v))) < (r ^ 2) ^ n := by
  have hf : SunflowerFree r K := by
    rintro ⟨x, hx⟩
    exact hfree ⟨x, (isSunflower_iff_tagged K hr x).mp hx⟩
  rw [full_tagged_card K hK, ← full_code_card K hK]
  exact full_linear_card_lt_sq_pow K hn hr hK hf

end FiniteField

/-- A translate by an arbitrary tuple in the ambient product, not necessarily
itself a codeword. -/
def affineCosetRow {n : ℕ} (K : Fin n → Submodule F V)
    (a : (i : Fin n) → V ⧸ K i) (v : V) : (i : Fin n) → V ⧸ K i :=
  a + cosetRow K v

theorem wordSunflower_add_iff {n r : ℕ} (K : Fin n → Submodule F V)
    (a : (i : Fin n) → V ⧸ K i) (x : Fin r → V) :
    WordSunflower (fun j => affineCosetRow K a (x j)) ↔ IsSunflower K x := by
  simp only [WordSunflower, IsSunflower, affineCosetRow]
  constructor
  · rintro ⟨hx, hc⟩
    refine ⟨fun i j hij => hx (congrArg (fun z => a + z) hij), ?_⟩
    intro i
    rcases hc i with he | hi
    · exact Or.inl (fun j k => add_left_cancel (he j k))
    · exact Or.inr (fun j k h => hi (congrArg (fun z => a i + z) h))
  · rintro ⟨hx, hc⟩
    refine ⟨fun i j hij => hx (add_left_cancel hij), ?_⟩
    intro i
    rcases hc i with he | hi
    · exact Or.inl (fun j k => congrArg (fun z => a i + z) (he j k))
    · exact Or.inr (fun j k h => hi (add_left_cancel h))

def AffineSunflowerFree {n : ℕ} (r : ℕ) (K : Fin n → Submodule F V)
    (a : (i : Fin n) → V ⧸ K i) : Prop :=
  ¬ ∃ x : Fin r → V, WordSunflower (fun j => affineCosetRow K a (x j))

theorem affineSunflowerFree_iff {n r : ℕ} (K : Fin n → Submodule F V)
    (a : (i : Fin n) → V ⧸ K i) :
    AffineSunflowerFree r K a ↔ SunflowerFree r K := by
  simp only [AffineSunflowerFree, SunflowerFree, wordSunflower_add_iff]

theorem affineSunflower_iff_tagged {n r : ℕ} (K : Fin n → Submodule F V)
    (a : (i : Fin n) → V ⧸ K i) (hr : 3 ≤ r) (x : Fin r → V) :
    IsSunflower K x ↔ SetSunflower (fun j => taggedRow (affineCosetRow K a (x j))) := by
  rw [← wordSunflower_add_iff K a x]
  exact wordSunflower_iff_tagged hr _

theorem affine_code_card_eq {n : ℕ} (K : Fin n → Submodule F V)
    (a : (i : Fin n) → V ⧸ K i) :
    Nat.card (Set.range (affineCosetRow K a)) = Nat.card (Set.range (cosetRow K)) := by
  let e : Set.range (cosetRow K) ≃ Set.range (affineCosetRow K a) :=
    { toFun := fun x => ⟨a + x.val, by obtain ⟨v, hv⟩ := x.property; exact ⟨v, by rw [affineCosetRow, hv]⟩⟩
      invFun := fun x => ⟨-a + x.val, by obtain ⟨v, hv⟩ := x.property; exact ⟨v, by rw [← hv]; simp [affineCosetRow]⟩⟩
      left_inv := fun x => by apply Subtype.ext; simp
      right_inv := fun x => by apply Subtype.ext; simp }
  exact (Nat.card_congr e).symm

theorem affineCosetRow_injective {n : ℕ} (K : Fin n → Submodule F V)
    (a : (i : Fin n) → V ⧸ K i) (hK : (⨅ i, K i) = ⊥) :
    Injective (affineCosetRow K a) := by
  intro x y h
  exact cosetRow_injective K hK (add_left_cancel h)

theorem affine_code_card [Fintype F] [FiniteDimensional F V]
    {n : ℕ} (K : Fin n → Submodule F V) (a : (i : Fin n) → V ⧸ K i)
    (hK : (⨅ i, K i) = ⊥) :
    Nat.card (Set.range (affineCosetRow K a)) = Fintype.card F ^ finrank F V := by
  rw [affine_code_card_eq K a, full_code_card K hK]

theorem full_affine_card_bound_clog [Fintype F] [FiniteDimensional F V]
    {n r : ℕ} (K : Fin n → Submodule F V) (a : (i : Fin n) → V ⧸ K i)
    (hn : 0 < n) (hr : 3 ≤ r) (hK : (⨅ i, K i) = ⊥)
    (hfree : AffineSunflowerFree r K a) :
    Nat.card (Set.range (affineCosetRow K a)) ≤
      Fintype.card F ^ (Nat.clog (Fintype.card F) r * n - 1) := by
  rw [affine_code_card_eq K a]
  exact full_linear_card_bound_clog K hn hr hK ((affineSunflowerFree_iff K a).mp hfree)

theorem full_affine_card_lt_sq_pow [Fintype F] [FiniteDimensional F V]
    {n r : ℕ} (K : Fin n → Submodule F V) (a : (i : Fin n) → V ⧸ K i)
    (hn : 0 < n) (hr : 3 ≤ r) (hK : (⨅ i, K i) = ⊥)
    (hfree : AffineSunflowerFree r K a) :
    Nat.card (Set.range (affineCosetRow K a)) < (r ^ 2) ^ n := by
  rw [affine_code_card_eq K a]
  exact full_linear_card_lt_sq_pow K hn hr hK ((affineSunflowerFree_iff K a).mp hfree)

theorem affine_tagged_card [Fintype F] [FiniteDimensional F V]
    {n : ℕ} (K : Fin n → Submodule F V) (a : (i : Fin n) → V ⧸ K i)
    (hK : (⨅ i, K i) = ⊥) :
    Nat.card (Set.range (fun v => taggedRow (affineCosetRow K a v))) =
      Fintype.card F ^ finrank F V := by
  calc
    _ = Nat.card V :=
      (Nat.card_congr (Equiv.ofInjective _
        (taggedRow_injective.comp (affineCosetRow_injective K a hK)))).symm
    _ = _ := by simpa only [Nat.card_eq_fintype_card] using
      (Module.natCard_eq_pow_finrank (K := F) (V := V))

theorem affine_tagged_card_lt_sq_pow [Fintype F] [FiniteDimensional F V]
    {n r : ℕ} (K : Fin n → Submodule F V) (a : (i : Fin n) → V ⧸ K i)
    (hn : 0 < n) (hr : 3 ≤ r) (hK : (⨅ i, K i) = ⊥)
    (hfree : ¬ ∃ x : Fin r → V,
      SetSunflower (fun j => taggedRow (affineCosetRow K a (x j)))) :
    Nat.card (Set.range (fun v => taggedRow (affineCosetRow K a v))) < (r ^ 2) ^ n := by
  have hf : AffineSunflowerFree r K a := by
    rintro ⟨x, hx⟩
    exact hfree ⟨x, (wordSunflower_iff_tagged hr _).mp hx⟩
  rw [affine_tagged_card K a hK, ← affine_code_card K a hK]
  exact full_affine_card_lt_sq_pow K a hn hr hK hf

section Products

variable (F) [Fintype F]

/-- Kernels of the `n` coordinate-block projections on blocks of dimension `s`. -/
def productKernels (n s : ℕ) : Fin n → Submodule F (Fin n → Fin s → F) :=
  fun i => LinearMap.ker (LinearMap.proj i)

omit [Fintype F] in
@[simp] theorem product_quotient_eq_iff {n s : ℕ} (i : Fin n)
    (x y : Fin n → Fin s → F) :
    (productKernels F n s i).mkQ x = (productKernels F n s i).mkQ y ↔ x i = y i := by
  constructor
  · intro h
    have hm := (Submodule.Quotient.eq (productKernels F n s i)).mp h
    simpa [productKernels, LinearMap.mem_ker, sub_eq_zero] using hm
  · intro h
    apply (Submodule.Quotient.eq (productKernels F n s i)).mpr
    simpa [productKernels, LinearMap.mem_ker, sub_eq_zero] using h

omit [Fintype F] in
theorem product_common_kernel (n s : ℕ) :
    (⨅ i, productKernels F n s i) = ⊥ := by
  apply bot_unique
  intro x hx
  change x = 0
  funext i
  have hm : x ∈ productKernels F n s i := (iInf_le (productKernels F n s) i) hx
  simpa [productKernels, LinearMap.mem_ker] using hm

omit [Fintype F] in
theorem product_dimension (n s : ℕ) :
    finrank F (Fin n → Fin s → F) = n * s := by
  simp [Module.finrank_pi_fintype]

theorem product_code_card (n s : ℕ) :
    Nat.card (Set.range (cosetRow (productKernels F n s))) =
      Fintype.card F ^ (n * s) := by
  rw [full_code_card _ (product_common_kernel F n s), product_dimension F n s]

/-- A full product of fewer than `r` symbols per coordinate is sunflower-free. -/
theorem product_sunflowerFree {n s r : ℕ} (hr : 3 ≤ r)
    (hsmall : Fintype.card F ^ s < r) : SunflowerFree r (productKernels F n s) := by
  classical
  rintro ⟨x, hx⟩
  have hc : ∀ i : Fin n, ∀ a b : Fin r, x a i = x b i := by
    intro i
    rcases hx.2 i with he | hi
    · exact fun a b => (product_quotient_eq_iff F i _ _).mp (he a b)
    · have hinj : Injective (fun a => x a i) := by
        intro a b hab
        exact hi ((product_quotient_eq_iff F i _ _).mpr hab)
      have hb := Fintype.card_le_of_injective _ hinj
      have hb' : r ≤ Fintype.card F ^ s := by simpa using hb
      omega
  have heq : x ⟨0, by omega⟩ = x ⟨1, by omega⟩ := funext (fun i => hc i _ _)
  have hh := hx.1 (congrArg (cosetRow (productKernels F n s)) heq)
  have := congrArg Fin.val hh
  norm_num at this

/-- The classical product construction with the headline block size `k-1`. -/
theorem lower_product_construction {n k r : ℕ} (hr : 3 ≤ r)
    (hsmall : Fintype.card F ^ (k - 1) < r) :
    SunflowerFree r (productKernels F n (k - 1)) ∧
      finrank F (Fin n → Fin (k - 1) → F) = n * (k - 1) ∧
      Nat.card (Set.range (cosetRow (productKernels F n (k - 1)))) =
        Fintype.card F ^ (n * (k - 1)) :=
  ⟨product_sunflowerFree F hr hsmall, product_dimension F n (k - 1),
    product_code_card F n (k - 1)⟩

/-- The least sufficient field-power exponent always supplies the product example. -/
theorem lower_product_clog {n r : ℕ} (hr : 3 ≤ r) :
    SunflowerFree r (productKernels F n (Nat.clog (Fintype.card F) r - 1)) ∧
      Nat.card (Set.range (cosetRow
        (productKernels F n (Nat.clog (Fintype.card F) r - 1)))) =
        Fintype.card F ^ (n * (Nat.clog (Fintype.card F) r - 1)) := by
  have h := lower_product_construction F (n := n) hr
    (Nat.pow_pred_clog_lt_self (Fintype.card F) (by omega : 1 < r))
  exact ⟨h.1, h.2.2⟩

end Products

end LinearCosetSunflower
