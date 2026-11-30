module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Elementary arithmetic for the full-fibre cardinality bound

These inequalities concern the explicit natural-number bound only. They do not
assume any cardinality theorem about a set family.
-/

namespace SunflowerCardinality

def factor (r k : Nat) : Nat := (r - 1) ^ k * k.factorial

def bound (r n k : Nat) : Nat := 2 ^ (n - k) * factor r k

theorem factor_succ (r k : Nat) :
    factor r (k + 1) = ((r - 1) * (k + 1)) * factor r k := by
  simp only [factor, pow_succ, Nat.factorial_succ]
  ring

theorem two_mul_factor_le_succ {r k : Nat} (hr : 3 ≤ r) :
    2 * factor r k ≤ factor r (k + 1) := by
  rw [factor_succ]
  apply Nat.mul_le_mul_right
  have h : 2 ≤ r - 1 := by omega
  exact h.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem factor_mono {r : Nat} (hr : 3 ≤ r) : Monotone (factor r) := by
  apply monotone_nat_of_le_succ
  intro k
  exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 2)).trans
    (two_mul_factor_le_succ hr)

theorem bound_step {r n k : Nat} (hr : 3 ≤ r) (hk : k + 1 ≤ n) :
    bound r n k ≤ bound r n (k + 1) := by
  have he : n - k = (n - (k + 1)) + 1 := by omega
  simp only [bound, he, pow_succ]
  calc
    2 ^ (n - (k + 1)) * 2 * factor r k =
        2 ^ (n - (k + 1)) * (2 * factor r k) := by ring
    _ ≤ 2 ^ (n - (k + 1)) * factor r (k + 1) :=
      Nat.mul_le_mul_left _ (two_mul_factor_le_succ hr)

theorem bound_mono {r n k k' : Nat} (hr : 3 ≤ r)
    (hk : k ≤ k') (hkn : k' ≤ n) : bound r n k ≤ bound r n k' := by
  induction k', hk using Nat.le_induction with
  | base => exact le_refl _
  | succ j hj ih =>
      exact (ih (by omega)).trans (bound_step hr hkn)

theorem bound_succ {r n k : Nat} (_hr : 3 ≤ r) (hk : k ≤ n) :
    bound r (n + 1) k = 2 * bound r n k := by
  have he : n + 1 - k = (n - k) + 1 := by omega
  simp only [bound, he, pow_succ]
  ring

theorem factorial_le_two_pow_sq (k : Nat) : k.factorial ≤ 2 ^ (k * k) := by
  calc
    k.factorial ≤ k ^ k := Nat.factorial_le_pow k
    _ ≤ (2 ^ k) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt k.lt_two_pow_self) k
    _ = 2 ^ (k * k) := (pow_mul _ _ _).symm

theorem sub_one_le_two_pow_sub_two {r : Nat} (hr : 3 ≤ r) :
    r - 1 ≤ 2 ^ (r - 2) := by
  have h := (r - 2).lt_two_pow_self
  omega

theorem self_le_sq (k : Nat) : k ≤ k * k := by
  cases k with
  | zero => simp
  | succ j => nlinarith

theorem bound_le_exp {r n k : Nat} (hr : 3 ≤ r) (hk : k ≤ n) :
    bound r n k ≤ 2 ^ (n + (r - 2) * k * k) := by
  have hp : (r - 1) ^ k ≤ 2 ^ ((r - 2) * k) := by
    calc
      (r - 1) ^ k ≤ (2 ^ (r - 2)) ^ k :=
        Nat.pow_le_pow_left (sub_one_le_two_pow_sub_two hr) k
      _ = 2 ^ ((r - 2) * k) := (pow_mul _ _ _).symm
  have he : n - k + ((r - 2) * k + k * k) ≤ n + (r - 2) * k * k := by
    have hsq := self_le_sq k
    have hcancel : n - k + k = n := Nat.sub_add_cancel hk
    have hr' : r - 2 = (r - 3) + 1 := by omega
    rw [hr']
    nlinarith [Nat.mul_le_mul_left (r - 3) hsq]
  calc
    bound r n k ≤ 2 ^ (n - k) *
        (2 ^ ((r - 2) * k) * 2 ^ (k * k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hp (factorial_le_two_pow_sq k))
    _ = 2 ^ (n - k + ((r - 2) * k + k * k)) := by
      rw [pow_add, pow_add]
    _ ≤ 2 ^ (n + (r - 2) * k * k) := Nat.pow_le_pow_right (by omega) he

theorem bound_le_exp_of_sq_le {r n k b : Nat} (hr : 3 ≤ r)
    (hk : k ≤ n) (hb : k * k ≤ b * n) :
    bound r n k ≤ 2 ^ (((r - 2) * b + 1) * n) := by
  apply (bound_le_exp hr hk).trans
  apply Nat.pow_le_pow_right (by omega)
  have h := Nat.mul_le_mul_left (r - 2) hb
  nlinarith

theorem bound_three_le_exp_of_sq_le {n k b : Nat}
    (hk : k ≤ n) (hb : k * k ≤ b * n) :
    bound 3 n k ≤ 2 ^ ((b + 1) * n) := by
  simpa using bound_le_exp_of_sq_le (by omega : 3 ≤ 3) hk hb

end SunflowerCardinality
