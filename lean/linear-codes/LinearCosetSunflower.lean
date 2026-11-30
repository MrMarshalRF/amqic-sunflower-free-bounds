module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic
public import Mathlib.Data.Nat.Log
public import DualFlower

/-!
# Full finite-field linear coset codes

The full image over arbitrary quotient alphabets has dimension less than `k*n`
when it is `r`-sunflower-free and `r ≤ q^k`. Here `n` counts coordinate blocks,
`r` counts petals, and `k` is a field-power exponent. The proof uses the classical
linear independent-transversal criterion associated with Rado (1942), integer
deficiency, and duality. This is an independent derivation of a known bound;
the external publication review identifies an earlier informal record as
Plasma AI's L268. No priority or first-formalization claim is made.
-/

@[expose] public section

noncomputable section

open Function Set Submodule Module
open scoped BigOperators

namespace LinearCosetSunflower

universe u v w z

variable {F : Type u} [Field F]
variable {V : Type v} [AddCommGroup V] [Module F V]

/-- The full coset row at a parameter. -/
def cosetRow {n : ℕ} (K : Fin n → Submodule F V) (x : V) :
    (i : Fin n) → V ⧸ K i :=
  fun i => (K i).mkQ x

/-- Exactly the coordinate-wise constant-or-pairwise-distinct flower predicate. -/
def IsSunflower {n r : ℕ} (K : Fin n → Submodule F V) (x : Fin r → V) : Prop :=
  Injective (fun a => cosetRow K (x a)) ∧
    ∀ i, (∀ a b, (K i).mkQ (x a) = (K i).mkQ (x b)) ∨
      Injective (fun a => (K i).mkQ (x a))

/-- The full image contains no `r` distinct rows forming a sunflower. -/
def SunflowerFree {n : ℕ} (r : ℕ) (K : Fin n → Submodule F V) : Prop :=
  ¬ ∃ x : Fin r → V, IsSunflower K x

theorem cosetRow_injective {n : ℕ} (K : Fin n → Submodule F V)
    (hK : (⨅ i, K i) = ⊥) : Injective (cosetRow K) := by
  intro x y hxy
  apply sub_eq_zero.mp
  have hm : x - y ∈ ⨅ i, K i := by
    simp only [Submodule.mem_iInf]
    intro i
    exact (Submodule.Quotient.eq (K i)).mp (congrFun hxy i)
  simpa [hK] using hm

theorem sunflower_iff_parameters {n r : ℕ} (K : Fin n → Submodule F V)
    (hK : (⨅ i, K i) = ⊥) (x : Fin r → V) :
    IsSunflower K x ↔ Injective x ∧
      ∀ i, (∀ a b, (K i).mkQ (x a) = (K i).mkQ (x b)) ∨
        Injective (fun a => (K i).mkQ (x a)) := by
  constructor
  · rintro ⟨hx, hc⟩
    exact ⟨fun a b hab => hx (congrArg (cosetRow K) hab), hc⟩
  · rintro ⟨hx, hc⟩
    exact ⟨(cosetRow_injective K hK).comp hx, hc⟩

section Representatives

variable {ι : Type w} [DecidableEq ι]

/-- Sum of an indexed finite family of subspaces. -/
def familySum (U : ι → Submodule F V) (s : Finset ι) : Submodule F V :=
  ⨆ i ∈ s, U i

omit [DecidableEq ι] in
@[simp] theorem familySum_empty (U : ι → Submodule F V) :
    familySum U ∅ = ⊥ := by simp [familySum]

omit [DecidableEq ι] in
theorem le_familySum (U : ι → Submodule F V) (s : Finset ι)
    {i : ι} (hi : i ∈ s) : U i ≤ familySum U s :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

omit [DecidableEq ι] in
@[simp] theorem familySum_singleton (U : ι → Submodule F V) (j : ι) :
    familySum U {j} = U j := by
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    have hij : i = j := Finset.mem_singleton.mp hi
    subst i
    exact le_rfl
  · exact le_familySum U {j} (by simp)

omit [DecidableEq ι] in
theorem familySum_mono (U : ι → Submodule F V) {s t : Finset ι}
    (h : s ⊆ t) : familySum U s ≤ familySum U t := by
  refine iSup_le fun i => iSup_le fun hi => ?_
  exact le_familySum U t (h hi)

@[simp] theorem familySum_union (U : ι → Submodule F V) (s t : Finset ι) :
    familySum U (s ∪ t) = familySum U s ⊔ familySum U t := by
  classical
  simp only [familySum, Finset.mem_union, iSup_or]
  exact iSup_sup_eq

variable {V' : Type z} [AddCommGroup V'] [Module F V']

omit [DecidableEq ι] in
theorem familySum_map (U : ι → Submodule F V) (s : Finset ι)
    (f : V →ₗ[F] V') :
    familySum (fun i => (U i).map f) s = (familySum U s).map f := by
  simp [familySum, Submodule.map_iSup]

theorem familySum_image {κ : Type z} [DecidableEq κ]
    (U : ι → Submodule F V) (s : Finset κ) (g : κ → ι) :
    familySum (fun j => U (g j)) s = familySum U (s.image g) := by
  classical
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun hj => ?_
    exact le_familySum U (s.image g) (Finset.mem_image_of_mem g hj)
  · refine iSup_le fun i => iSup_le fun hi => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact le_familySum (fun j => U (g j)) s hj

/-- The rank loss of restricting any linear map is at most its full kernel rank. -/
theorem finrank_le_map_add_ker [FiniteDimensional F V]
    (W : Submodule F V) (f : V →ₗ[F] V') :
    finrank F W ≤ finrank F (W.map f) + finrank F (LinearMap.ker f) := by
  have hk : (LinearMap.ker (f.domRestrict W)).map W.subtype ≤ LinearMap.ker f := by
    rintro x ⟨y, hy, rfl⟩
    exact hy
  have hdim := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq] at hdim
  have hr := (f.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hr
  omega

theorem finrank_sup_le_map_mkQ_add [FiniteDimensional F V]
    (W P : Submodule F V) :
    finrank F (W ⊔ P : Submodule F V) ≤ finrank F (P.map W.mkQ) + finrank F W := by
  have h := finrank_le_map_add_ker (W ⊔ P) W.mkQ
  rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.ker_mkQ] at h
  exact h

/-- Lifts are chosen only at the actual indexed members. -/
theorem lift_family (U : ι → Submodule F V) (s : Finset ι)
    (f : V →ₗ[F] V') (w : ι → V')
    (hw : ∀ i ∈ s, w i ∈ (U i).map f) :
    ∃ v : ι → V, (∀ i ∈ s, v i ∈ U i) ∧ ∀ i ∈ s, f (v i) = w i := by
  classical
  have h : ∀ i, ∃ x : V, i ∈ s → x ∈ U i ∧ f x = w i := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨x, hx, hfx⟩ := hw i hi
      exact ⟨x, fun _ => ⟨hx, hfx⟩⟩
    · exact ⟨0, fun hmem => (hi hmem).elim⟩
  choose v hv using h
  exact ⟨v, fun i hi => (hv i hi).1, fun i hi => (hv i hi).2⟩

/-- Independence inside a kernel and in the quotient glues on a disjoint partition. -/
theorem independent_glue (s t : Finset ι) (hd : Disjoint s t)
    (a : ι → V) (f : V →ₗ[F] V')
    (hs : LinearIndepOn F a (s : Set ι))
    (hz : ∀ i ∈ s, f (a i) = 0)
    (ht : LinearIndepOn F (fun i => f (a i)) (t : Set ι)) :
    LinearIndepOn F a ((s ∪ t : Finset ι) : Set ι) := by
  classical
  rw [linearIndepOn_finset_iff] at hs ht ⊢
  intro c hc i hi
  rw [Finset.sum_union hd] at hc
  have hmap := congrArg f hc
  simp only [map_add, map_sum, map_smul, map_zero] at hmap
  have hzero : ∑ j ∈ s, c j • f (a j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [hz j hj]
  rw [hzero, zero_add] at hmap
  have hct : ∀ j ∈ t, c j = 0 := ht c hmap
  have htzero : ∑ j ∈ t, c j • a j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [hct j hj]
  rw [htzero, add_zero] at hc
  rcases Finset.mem_union.mp hi with his | hit
  · exact hs c hc i his
  · exact hct i hit

/-- The independent-representative lemma, with its tight-subset quotient induction. -/
theorem independent_representatives (s : Finset ι) :
    ∀ (E : Type v) [AddCommGroup E] [Module F E] [FiniteDimensional F E]
      (U : ι → Submodule F E),
      (∀ t ⊆ s, t.card ≤ finrank F (familySum U t)) →
      ∃ a : ι → E, (∀ i ∈ s, a i ∈ U i) ∧ LinearIndepOn F a (s : Set ι) := by
  classical
  refine Finset.strongInductionOn s ?_
  intro s ih
  · intro E _ _ _ U h
    by_cases hs : s = ∅
    · subst s
      exact ⟨fun _ => 0, by simp, by simp⟩
    by_cases ht : ∃ t : Finset ι, t ⊂ s ∧ t.Nonempty ∧
        finrank F (familySum U t) = t.card
    · obtain ⟨t, hts, htne, hdim⟩ := ht
      obtain ⟨a, hamem, haind⟩ := ih t hts E U
        (fun q hq => h q (hq.trans hts.1))
      let W := familySum U t
      let U' : ι → Submodule F (E ⧸ W) := fun i => (U i).map W.mkQ
      have hrem : ∀ q ⊆ s \ t, q.card ≤ finrank F (familySum U' q) := by
        intro q hq
        have hqs : q ⊆ s := fun i hi => (Finset.mem_sdiff.mp (hq hi)).1
        have hd : Disjoint t q := by
          apply Finset.disjoint_left.mpr
          intro i hit hiq
          exact (Finset.mem_sdiff.mp (hq hiq)).2 hit
        have hb := h (t ∪ q) (Finset.union_subset hts.1 hqs)
        rw [Finset.card_union_of_disjoint hd, familySum_union] at hb
        have hbig : t.card + q.card ≤ finrank F (W ⊔ familySum U q : Submodule F E) := by
          exact hb
        have hloss := finrank_sup_le_map_mkQ_add W (familySum U q)
        have hW : finrank F W = t.card := hdim
        rw [hW] at hloss
        rw [show familySum U' q = (familySum U q).map W.mkQ from
          familySum_map U q W.mkQ]
        omega
      obtain ⟨b, hbmem, hbind⟩ := ih (s \ t)
        (Finset.sdiff_ssubset hts.1 htne) (E ⧸ W) U' hrem
      obtain ⟨c, hcmem, hcmap⟩ := lift_family U (s \ t) W.mkQ b hbmem
      let v : ι → E := fun i => if i ∈ t then a i else c i
      have hvleft : LinearIndepOn F v (t : Set ι) := by
        apply haind.congr
        intro i hi
        change i ∈ t at hi
        simp [v, hi]
      have hvzero : ∀ i ∈ t, W.mkQ (v i) = 0 := by
        intro i hi
        simp only [v, ite_eq_left hi]
        exact (Submodule.Quotient.mk_eq_zero W).mpr
          (le_familySum U t hi (hamem i hi))
      have hvright : LinearIndepOn F (fun i => W.mkQ (v i)) ((s \ t : Finset ι) : Set ι) := by
        apply hbind.congr
        intro i hi
        have hnot : i ∉ t := (Finset.mem_sdiff.mp hi).2
        simpa [v, hnot] using (hcmap i hi).symm
      have hdis : Disjoint t (s \ t) := by
        apply Finset.disjoint_left.mpr
        intro i hi hit
        exact (Finset.mem_sdiff.mp hit).2 hi
      have hpart : t ∪ (s \ t) = s := Finset.union_sdiff_of_subset hts.1
      refine ⟨v, ?_, ?_⟩
      · intro i hi
        by_cases hit : i ∈ t
        · simpa [v, hit] using hamem i hit
        · have hir : i ∈ s \ t := Finset.mem_sdiff.mpr ⟨hi, hit⟩
          simpa [v, hit] using hcmem i hir
      · rw [← hpart]
        exact independent_glue t (s \ t) hdis v W.mkQ hvleft hvzero hvright
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hsingle : 1 ≤ finrank F (U j) := by
        have h := h {j} (Finset.singleton_subset_iff.mpr hj)
        rw [Finset.card_singleton, familySum_singleton] at h
        exact h
      have hbot : U j ≠ ⊥ := by
        intro hz
        simp [hz] at hsingle
      obtain ⟨x, hx, hx0⟩ := (U j).ne_bot_iff.mp hbot
      let W : Submodule F E := Submodule.span F {x}
      have hW : finrank F W = 1 := finrank_span_singleton hx0
      let U' : ι → Submodule F (E ⧸ W) := fun i => (U i).map W.mkQ
      have hrem : ∀ q ⊆ s.erase j, q.card ≤ finrank F (familySum U' q) := by
        intro q hq
        by_cases hq0 : q = ∅
        · subst q
          simp
        have hqs : q ⊆ s := fun i hi => (Finset.mem_erase.mp (hq hi)).2
        have hqproper : q ⊂ s := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hqs, ?_⟩
          intro heq
          subst q
          simpa using hq hj
        have hneq : finrank F (familySum U q) ≠ q.card := by
          intro heq
          exact ht ⟨q, hqproper, Finset.nonempty_iff_ne_empty.mpr hq0, heq⟩
        have hbase := h q hqs
        have hstrict : q.card + 1 ≤ finrank F (familySum U q) := by omega
        have hloss := finrank_le_map_add_ker (familySum U q) W.mkQ
        rw [Submodule.ker_mkQ, hW] at hloss
        rw [show familySum U' q = (familySum U q).map W.mkQ from
          familySum_map U q W.mkQ]
        omega
      obtain ⟨b, hbmem, hbind⟩ := ih (s.erase j) (Finset.erase_ssubset hj)
        (E ⧸ W) U' hrem
      obtain ⟨c, hcmem, hcmap⟩ := lift_family U (s.erase j) W.mkQ b hbmem
      let v : ι → E := fun i => if i = j then x else c i
      have hvleft : LinearIndepOn F v (({j} : Finset ι) : Set ι) := by
        simp [v, hx0]
      have hvzero : ∀ i ∈ ({j} : Finset ι), W.mkQ (v i) = 0 := by
        intro i hi
        have hij : i = j := Finset.mem_singleton.mp hi
        subst i
        simp only [v, ite_eq_left rfl]
        exact (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span (by simp))
      have hvright : LinearIndepOn F (fun i => W.mkQ (v i)) ((s.erase j : Finset ι) : Set ι) := by
        apply hbind.congr
        intro i hi
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simpa [v, hij] using (hcmap i hi).symm
      have hdis : Disjoint ({j} : Finset ι) (s.erase j) := by simp
      have hpart : ({j} : Finset ι) ∪ s.erase j = s := by
        simpa using Finset.insert_erase hj
      refine ⟨v, ?_, ?_⟩
      · intro i hi
        by_cases hij : i = j
        · simpa [v, hij] using hx
        · simpa [v, hij] using hcmem i (Finset.mem_erase.mpr ⟨hij, hi⟩)
      · rw [← hpart]
        exact independent_glue {j} (s.erase j) hdis v W.mkQ hvleft hvzero hvright

end Representatives

section SeparatingMap

variable [FiniteDimensional F V]

/-- The k-copy construction produces ONE map, surjective on each remaining subspace. -/
theorem exists_separating_map {n k : ℕ} (U : Fin n → Submodule F V)
    (I : Finset (Fin n)) (hproper : I ≠ Finset.univ)
    (hhall : ∀ J ⊆ Finset.univ \ I,
      k * J.card ≤ finrank F ((familySum U J).map (familySum U I).mkQ)) :
    ∃ T : V →ₗ[F] (Fin k → F), Surjective T ∧
      (∀ i ∈ I, ∀ x ∈ U i, T x = 0) ∧
      ∀ i ∉ I, Surjective (T.domRestrict (U i)) := by
  classical
  let W := familySum U I
  let Q := W.mkQ
  let R := {i : Fin n // i ∉ I}
  let C := R × Fin k
  let A : C → Submodule F (V ⧸ W) := fun ja => (U ja.1.val).map Q
  have hcopies : ∀ s : Finset C, s.card ≤ finrank F (familySum A s) := by
    intro s
    let J : Finset (Fin n) := s.image (fun ja => ja.1.val)
    have hJ : J ⊆ Finset.univ \ I := by
      intro i hi
      obtain ⟨ja, hja, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ja.1.property⟩
    have hg : Injective (fun ja : C => (ja.1.val, ja.2)) := by
      intro a b hab
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst hab
      · exact congrArg (fun z : Fin n × Fin k => z.2) hab
    have hsub : s.image (fun ja : C => (ja.1.val, ja.2)) ⊆ J ×ˢ Finset.univ := by
      intro p hp
      obtain ⟨ja, hja, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem (fun ja => ja.1.val) hja, Finset.mem_univ _⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective s hg, Finset.card_product,
      Finset.card_univ, Fintype.card_fin] at hc
    have hsum : familySum A s = (familySum U J).map Q := by
      calc
        familySum A s = familySum (fun i => (U i).map Q) J :=
          familySum_image (fun i => (U i).map Q) s (fun ja : C => ja.1.val)
        _ = (familySum U J).map Q := familySum_map U J Q
    rw [hsum]
    exact hc.trans (by simpa [Nat.mul_comm, Q, W] using hhall J hJ)
  obtain ⟨a, hamem, haind⟩ := independent_representatives (F := F)
    (Finset.univ : Finset C) (V ⧸ W) A (fun s _ => hcopies s)
  have ha : LinearIndependent F a := by simpa only [Finset.coe_univ, linearIndepOn_univ_iff] using haind
  let b := Basis.span ha
  let e := Pi.basisFun F (Fin k)
  let f : Submodule.span F (Set.range a) →ₗ[F] (Fin k → F) :=
    b.constr F (fun ja => e ja.2)
  obtain ⟨t, ht⟩ := f.exists_extend
  have hta : ∀ ja : C, t (a ja) = e ja.2 := by
    intro ja
    have he := LinearMap.congr_fun ht (b ja)
    change t ((b ja : Submodule.span F (Set.range a)) : V ⧸ W) = f (b ja) at he
    rw [show f (b ja) = e ja.2 from b.constr_basis F (fun ja => e ja.2) ja] at he
    simpa only [b, Basis.coe_span_apply] using he
  let T := t.comp Q
  have hzero : ∀ i ∈ I, ∀ x ∈ U i, T x = 0 := by
    intro i hi x hx
    have hxW : x ∈ W := le_familySum U I hi hx
    have hq : Q x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hxW
    simp [T, hq]
  have honto : ∀ i ∉ I, Surjective (T.domRestrict (U i)) := by
    intro i hi
    let j : R := ⟨i, hi⟩
    have hunit : ∀ z : Fin k, e z ∈ LinearMap.range (T.domRestrict (U i)) := by
      intro z
      obtain ⟨x, hx, hQ⟩ := hamem (j, z) (Finset.mem_univ _)
      refine ⟨⟨x, hx⟩, ?_⟩
      change t (Q x) = e z
      rw [hQ]
      exact hta (j, z)
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← e.span_eq]
    apply Submodule.span_le.mpr
    rintro x ⟨z, rfl⟩
    exact hunit z
  have hmissing : ∃ i : Fin n, i ∉ I := by
    by_contra hno
    push Not at hno
    exact hproper (Finset.eq_univ_iff_forall.mpr hno)
  obtain ⟨i, hi⟩ := hmissing
  refine ⟨T, ?_, hzero, honto⟩
  intro y
  obtain ⟨x, hx⟩ := honto i hi y
  exact ⟨x.val, hx⟩

end SeparatingMap

section Deficiency

variable [FiniteDimensional F V]

/-- This is INTEGER deficiency; the natural multiplication is cast before subtraction. -/
def deficiency {n : ℕ} (U : Fin n → Submodule F V) (k : ℕ)
    (I : Finset (Fin n)) : ℤ :=
  ((k * I.card : ℕ) : ℤ) - (finrank F (familySum U I) : ℤ)

theorem quotient_hall_of_max {n k : ℕ} (U : Fin n → Submodule F V)
    (I : Finset (Fin n)) (hmax : ∀ J, deficiency U k J ≤ deficiency U k I) :
    ∀ J ⊆ Finset.univ \ I,
      k * J.card ≤ finrank F ((familySum U J).map (familySum U I).mkQ) := by
  classical
  intro J hJ
  have hd : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro i hi hij
    exact (Finset.mem_sdiff.mp (hJ hij)).2 hi
  have hm := hmax (I ∪ J)
  simp only [deficiency, Finset.card_union_of_disjoint hd, Nat.mul_add,
    Int.natCast_add] at hm
  have hdim : finrank F (familySum U I) + k * J.card ≤
      finrank F (familySum U (I ∪ J)) := by omega
  rw [familySum_union] at hdim
  have hloss := finrank_sup_le_map_mkQ_add (familySum U I) (familySum U J)
  omega

theorem proper_max_has_separating_map {n k : ℕ} (U : Fin n → Submodule F V)
    (I : Finset (Fin n)) (hproper : I ≠ Finset.univ)
    (hmax : ∀ J, deficiency U k J ≤ deficiency U k I) :
    ∃ T : V →ₗ[F] (Fin k → F), Surjective T ∧
      (∀ i ∈ I, ∀ x ∈ U i, T x = 0) ∧
      ∀ i ∉ I, Surjective (T.domRestrict (U i)) :=
  exists_separating_map U I hproper (quotient_hall_of_max U I hmax)

omit [FiniteDimensional F V] in
theorem full_annihilator_sum {n : ℕ} (K : Fin n → Submodule F V)
    (hK : (⨅ i, K i) = ⊥) :
    familySum (fun i => (K i).dualAnnihilator) Finset.univ = ⊤ := by
  have he := Subspace.dualAnnihilator_iInf_eq K
  rw [hK, Submodule.dualAnnihilator_bot] at he
  simpa [familySum] using he.symm

omit [FiniteDimensional F V] in
theorem full_annihilator_rank {n : ℕ} (K : Fin n → Submodule F V)
    (hK : (⨅ i, K i) = ⊥) :
    finrank F (familySum (fun i => (K i).dualAnnihilator) Finset.univ) = finrank F V := by
  rw [full_annihilator_sum K hK, finrank_top, Subspace.dual_finrank_eq]

end Deficiency

section FullCardinality

variable [Fintype F] [FiniteDimensional F V]

/-- Cardinality of the full row image. -/
theorem full_code_card {n : ℕ} (K : Fin n → Submodule F V)
    (hK : (⨅ i, K i) = ⊥) :
    Nat.card (Set.range (cosetRow K)) = Fintype.card F ^ finrank F V := by
  calc
    Nat.card (Set.range (cosetRow K)) = Nat.card V :=
      (Nat.card_congr (Equiv.ofInjective (cosetRow K) (cosetRow_injective K hK))).symm
    _ = Fintype.card F ^ finrank F V := by
      simpa only [Nat.card_eq_fintype_card] using
        (Module.natCard_eq_pow_finrank (K := F) (V := V))

omit [FiniteDimensional F V] in
/-- Over a field with at least r scalars, a nonzero parameter line is a forbidden flower. -/
theorem dimension_zero_of_field_card_ge {n r : ℕ} (K : Fin n → Submodule F V)
    (hK : (⨅ i, K i) = ⊥) (hfree : SunflowerFree r K)
    (hqr : r ≤ Fintype.card F) : finrank F V = 0 := by
  classical
  have hzero : ∀ v : V, v = 0 := by
    intro v
    by_contra hv
    have hcard : Fintype.card (Fin r) ≤ Fintype.card F := by simpa using hqr
    obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hcard
    let x : Fin r → V := fun a => j a • v
    have hx : Injective x := (smul_left_injective F hv).comp j.injective
    have hc : ∀ i : Fin n,
        (∀ a b, (K i).mkQ (x a) = (K i).mkQ (x b)) ∨
          Injective (fun a => (K i).mkQ (x a)) := by
      intro i
      by_cases hi : v ∈ K i
      · left
        have hz : ∀ a, (K i).mkQ (x a) = 0 := by
          intro a
          exact (Submodule.Quotient.mk_eq_zero (K i)).mpr ((K i).smul_mem (j a) hi)
        intro a b
        exact (hz a).trans (hz b).symm
      · right
        have hqv : (K i).mkQ v ≠ 0 := by
          intro hz
          exact hi ((Submodule.Quotient.mk_eq_zero (K i)).mp hz)
        intro a b hab
        apply j.injective
        apply smul_left_injective F hqv
        simpa only [x, map_smul] using hab
    exact hfree ⟨x, (sunflower_iff_parameters K hK x).mpr ⟨hx, hc⟩⟩
  let : Subsingleton V := ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  exact Module.finrank_zero_of_subsingleton

end FullCardinality

section MainTheorem

variable [Fintype F] [FiniteDimensional F V]

theorem proper_max_impossible {n r k : ℕ} (K : Fin n → Submodule F V)
    (hK : (⨅ i, K i) = ⊥) (hfree : SunflowerFree r K)
    (hr : r ≤ Fintype.card F ^ k) (I : Finset (Fin n))
    (hproper : I ≠ Finset.univ)
    (hmax : ∀ J, deficiency (fun i => (K i).dualAnnihilator) k J ≤
      deficiency (fun i => (K i).dualAnnihilator) k I) : False := by
  classical
  obtain ⟨T, hT, hzero, honto⟩ := proper_max_has_separating_map
    (fun i => (K i).dualAnnihilator) I hproper hmax
  have hcoord : ∀ i,
      (∀ φ : Module.Dual F V, φ ∈ (K i).dualAnnihilator → T φ = 0) ∨
        Surjective (T.domRestrict (K i).dualAnnihilator) := by
    intro i
    by_cases hi : i ∈ I
    · exact Or.inl (hzero i hi)
    · exact Or.inr (honto i hi)
  obtain ⟨x, hx, hc⟩ := exists_parameter_flower_of_dual_map F V n r k K T hT hr hcoord
  exact hfree ⟨x, (sunflower_iff_parameters K hK x).mpr ⟨hx, hc⟩⟩

/-- Full-space theorem for any sufficient exponent. The `r ≥ 3` guard keeps
the statement in the usual sunflower regime, although the argument is stronger. -/
theorem full_linear_dimension_lt {n r k : ℕ} (K : Fin n → Submodule F V)
    (hn : 0 < n) (_hr3 : 3 ≤ r) (hK : (⨅ i, K i) = ⊥)
    (hfree : SunflowerFree r K) (hr : r ≤ Fintype.card F ^ k) :
    finrank F V < k * n := by
  classical
  let U := fun i => (K i).dualAnnihilator
  obtain ⟨I, _, hI⟩ := (Finset.univ : Finset (Finset (Fin n))).exists_max_image
    (deficiency U k) (by simp)
  have hmax : ∀ J, deficiency U k J ≤ deficiency U k I :=
    fun J => hI J (Finset.mem_univ J)
  have hIeq : I = Finset.univ := by
    by_contra hi
    exact proper_max_impossible K hK hfree hr I hi hmax
  subst I
  have hempty : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    intro he
    have hm : (⟨0, hn⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := by
      rw [he]
      exact Finset.mem_univ _
    simp at hm
  have hpos : 0 < deficiency U k Finset.univ := by
    by_contra hnot
    have hle : deficiency U k Finset.univ ≤ 0 := le_of_not_gt hnot
    have he : deficiency U k ∅ = 0 := by simp [deficiency]
    have hmaxempty : ∀ J, deficiency U k J ≤ deficiency U k ∅ := by
      intro J
      rw [he]
      exact (hmax J).trans hle
    exact proper_max_impossible K hK hfree hr ∅ hempty hmaxempty
  have hpos' : (0 : ℤ) < ((k * n : ℕ) : ℤ) - (finrank F V : ℤ) := by
    simpa only [deficiency, U, Finset.card_univ, Fintype.card_fin,
      full_annihilator_rank K hK] using hpos
  omega

theorem full_linear_dimension_le {n r k : ℕ} (K : Fin n → Submodule F V)
    (hn : 0 < n) (hr3 : 3 ≤ r) (hK : (⨅ i, K i) = ⊥)
    (hfree : SunflowerFree r K) (hr : r ≤ Fintype.card F ^ k) :
    finrank F V ≤ k * n - 1 := by
  have h := full_linear_dimension_lt K hn hr3 hK hfree hr
  omega

theorem full_linear_card_bound {n r k : ℕ} (K : Fin n → Submodule F V)
    (hn : 0 < n) (hr3 : 3 ≤ r) (hK : (⨅ i, K i) = ⊥)
    (hfree : SunflowerFree r K) (hr : r ≤ Fintype.card F ^ k) :
    Nat.card (Set.range (cosetRow K)) ≤ Fintype.card F ^ (k * n - 1) := by
  rw [full_code_card K hK]
  exact Nat.pow_le_pow_right Fintype.card_pos
    (full_linear_dimension_le K hn hr3 hK hfree hr)

/-- `Nat.clog` is exactly the least sufficient integer exponent. -/
theorem least_exponent (r : ℕ) :
    r ≤ Fintype.card F ^ Nat.clog (Fintype.card F) r ∧
      ∀ t, r ≤ Fintype.card F ^ t → Nat.clog (Fintype.card F) r ≤ t := by
  exact ⟨Nat.le_pow_clog Fintype.one_lt_card r,
    fun _ ht => (Nat.clog_le_iff_le_pow Fintype.one_lt_card).mpr ht⟩

theorem full_linear_dimension_le_clog {n r : ℕ} (K : Fin n → Submodule F V)
    (hn : 0 < n) (hr3 : 3 ≤ r) (hK : (⨅ i, K i) = ⊥)
    (hfree : SunflowerFree r K) :
    finrank F V ≤ Nat.clog (Fintype.card F) r * n - 1 :=
  full_linear_dimension_le K hn hr3 hK hfree (least_exponent (F := F) r).1

theorem full_linear_card_bound_clog {n r : ℕ} (K : Fin n → Submodule F V)
    (hn : 0 < n) (hr3 : 3 ≤ r) (hK : (⨅ i, K i) = ⊥)
    (hfree : SunflowerFree r K) :
    Nat.card (Set.range (cosetRow K)) ≤
      Fintype.card F ^ (Nat.clog (Fintype.card F) r * n - 1) :=
  full_linear_card_bound K hn hr3 hK hfree (least_exponent (F := F) r).1

theorem full_linear_card_one_of_field_card_ge {n r : ℕ}
    (K : Fin n → Submodule F V) (hK : (⨅ i, K i) = ⊥)
    (hfree : SunflowerFree r K) (hqr : r ≤ Fintype.card F) :
    Nat.card (Set.range (cosetRow K)) = 1 := by
  rw [full_code_card K hK, dimension_zero_of_field_card_ge K hK hfree hqr, pow_zero]

end MainTheorem

#print axioms independent_representatives
#print axioms exists_separating_map
#print axioms full_linear_dimension_le_clog
#print axioms full_linear_card_bound_clog
#print axioms dimension_zero_of_field_card_ge

end LinearCosetSunflower
