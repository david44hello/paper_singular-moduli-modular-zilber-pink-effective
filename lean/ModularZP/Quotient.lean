/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open scoped Matrix BigOperators
namespace ModularZP

def numerator (x y z : ℂ) := 27*(x^6 + 24*x^4*y*z + 192*x^3*z^3 + 512*x*y*z^4)
def denominator (x y z : ℂ) := (x*y-z^2)^3

/-- The homogeneous degree-six quotient on every scaled point of the open conic. -/
theorem quotient_on_conic (x y z : ℂ) (hc : x*z = y^2) (hd : denominator x y z ≠ 0) :
    z ≠ 0 ∧ (y/z)^3 ≠ 1 ∧ numerator x y z / denominator x y z =
      27*(y/z)^3*((y/z)^3+8)^3 / ((y/z)^3-1)^3 := by
  have hz : z ≠ 0 := by
    intro h
    subst z
    have ey : y = 0 := by simpa using hc.symm
    simp [denominator, ey] at hd
  have hx : x = y^2 / z := (eq_div_iff hz).2 hc
  subst x
  have hcusp : (y/z)^3 ≠ 1 := by
    intro h
    apply hd
    unfold denominator
    field_simp [hz] at h ⊢
    simp [h]
  refine ⟨hz, hcusp, ?_⟩
  have hd' : y^2 / z * y - z^2 ≠ 0 := by
    intro h
    simp [denominator, h] at hd
  unfold numerator denominator
  apply (div_eq_div_iff (pow_ne_zero _ hd') (pow_ne_zero _ (sub_ne_zero.mpr hcusp))).2
  field_simp [hz]
  <;> ring

/-- The unique maximal cusp exponent among normalized upper triangular representatives. -/
theorem cusp_exponent (A B D N : ℕ) (ha : 0 < A) (hd : 0 < D) (hb : B < D)
    (hN : A*D ≤ N) :
    (A : ℚ)/D ≤ N ∧ ((A : ℚ)/D = N ↔ A = N ∧ B = 0 ∧ D = 1) := by
  have hdq : (0:ℚ) < D := by exact_mod_cast hd
  have hmul : A ≤ N*D := by nlinarith [Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd), Nat.le_mul_of_pos_right N hd]
  refine ⟨(div_le_iff₀ hdq).2 (by exact_mod_cast hmul), ?_⟩
  constructor
  · intro h
    have e : A = N*D := by exact_mod_cast (div_eq_iff hdq.ne').1 h
    have hna : A ≤ N := le_trans (Nat.le_mul_of_pos_right A hd) hN
    have hp : 0 < N := lt_of_lt_of_le ha hna
    have hd1 : D = 1 := by
      by_contra h
      have : 2 ≤ D := by omega
      nlinarith [Nat.mul_le_mul_left N this]
    subst D
    simp_all
  · rintro ⟨rfl, rfl, rfl⟩
    simp


end ModularZP

