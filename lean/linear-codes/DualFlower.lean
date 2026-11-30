module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic

/-! The dual-map construction of a parameter sunflower.
This helper is independent of the main independent-transversal/dimension proof.
-/

@[expose] public section

namespace LinearCosetSunflower

universe u v

/-- A surjective dual map whose coordinate annihilator restrictions are zero or
surjective supplies actual distinct parameters with constant or injective cosets. -/
theorem exists_parameter_flower_of_dual_map
    (F : Type u) [Field F] [Fintype F]
    (V : Type v) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (n r k : Nat) (K : Fin n → Submodule F V)
    (T : Module.Dual F V →ₗ[F] (Fin k → F))
    (hT : Function.Surjective T)
    (hr : r ≤ (Fintype.card F) ^ k)
    (hcoord : ∀ i,
      (∀ φ : Module.Dual F V, φ ∈ (K i).dualAnnihilator → T φ = 0) ∨
      Function.Surjective (T.domRestrict (K i).dualAnnihilator)) :
    ∃ x : Fin r → V, Function.Injective x ∧ ∀ i,
      (∀ a b, (K i).mkQ (x a) = (K i).mkQ (x b)) ∨
      Function.Injective (fun a => (K i).mkQ (x a)) := by
  classical
  let W := Fin k → F
  let b : Module.Basis (Fin k) F W := Pi.basisFun F (Fin k)
  let d : W ≃ₗ[F] Module.Dual F W := b.toDualEquiv
  let e : W →ₗ[F] V :=
    (Module.evalEquiv F V).symm.toLinearMap.comp (T.dualMap.comp d.toLinearMap)
  have heval (φ : Module.Dual F V) (a : W) : φ (e a) = d a (T φ) := by
    simp [e]
  have he : Function.Injective e := by
    intro a b hab
    have hd : T.dualMap (d a) = T.dualMap (d b) :=
      (Module.evalEquiv F V).symm.injective hab
    exact d.injective ((LinearMap.dualMap_injective_of_surjective hT) hd)
  have hquot : ∀ i,
      (∀ a b : W, (K i).mkQ (e a) = (K i).mkQ (e b)) ∨
      Function.Injective (fun a : W => (K i).mkQ (e a)) := by
    intro i
    rcases hcoord i with hz | hs
    · left
      have hmem (a : W) : e a ∈ K i := by
        apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (K i) (e a)).mp
        intro φ hφ
        rw [heval, hz φ hφ]
        exact (d a).map_zero
      intro a b
      have ha : (K i).mkQ (e a) = 0 :=
        (Submodule.Quotient.mk_eq_zero (K i)).mpr (hmem a)
      have hb : (K i).mkQ (e b) = 0 :=
        (Submodule.Quotient.mk_eq_zero (K i)).mpr (hmem b)
      exact ha.trans hb.symm
    · right
      intro a b hab
      have hmem : e a - e b ∈ K i := (Submodule.Quotient.eq (K i)).mp hab
      have hd : d a = d b := by
        apply LinearMap.ext
        intro z
        obtain ⟨φ, hφ⟩ := hs z
        change T (φ : Module.Dual F V) = z at hφ
        have hzero : (φ : Module.Dual F V) (e a - e b) = 0 :=
          (Submodule.mem_dualAnnihilator (φ : Module.Dual F V)).mp φ.property _ hmem
        have habφ : (φ : Module.Dual F V) (e a) = (φ : Module.Dual F V) (e b) := by
          simpa only [map_sub, sub_eq_zero] using hzero
        rw [heval, heval, hφ] at habφ
        exact habφ
      exact d.injective hd
  have hcard : Fintype.card (Fin r) ≤ Fintype.card W := by
    simpa [W] using hr
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun a => e (j a), he.comp j.injective, ?_⟩
  intro i
  rcases hquot i with hc | hi
  · exact Or.inl (fun a b => hc (j a) (j b))
  · exact Or.inr (hi.comp j.injective)

#print axioms exists_parameter_flower_of_dual_map

end LinearCosetSunflower
