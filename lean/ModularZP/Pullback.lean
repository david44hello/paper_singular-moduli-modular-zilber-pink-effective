/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import ModularZP.Segre
public import ModularZP.Quotient
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section
noncomputable section
open MvPolynomial
namespace ModularZP
variable {n : ℕ} {K : Type*} [Field K]

def axis (i : Fin n) (j : Fin 3) : Index n := Function.update (fun _ => 2) i j

def numeratorPoly (i : Fin n) : MvPolynomial (Index n) K :=
  let x := X (axis i 0); let y := X (axis i 1); let z := X (axis i 2)
  C 27 * (x^6 + C 24*(x^4*y*z) + C 192*(x^3*z^3) + C 512*(x*y*z^4))

def denominatorPoly (i : Fin n) : MvPolynomial (Index n) K :=
  (X (axis i 0)*X (axis i 1) - X (axis i 2)^2)^3

def clearedPolynomial (P : MvPolynomial (Fin n) K) : MvPolynomial (Index n) K :=
  ∑ e ∈ P.support, C (P.coeff e) * ∏ i, numeratorPoly i ^ e i *
    denominatorPoly i ^ (P.degreeOf i - e i)

theorem numerator_homogeneous (i : Fin n) : (numeratorPoly (K := K) i).IsHomogeneous 6 := by
  unfold numeratorPoly
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.add
  · apply IsHomogeneous.add
    · apply IsHomogeneous.add
      · exact isHomogeneous_X_pow _ _
      · exact (((isHomogeneous_X_pow _ 4).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _)).C_mul _
    · exact ((isHomogeneous_X_pow _ 3).mul (isHomogeneous_X_pow _ 3)).C_mul _
  · exact (((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X_pow _ 4)).C_mul _

theorem denominator_homogeneous (i : Fin n) : (denominatorPoly (K := K) i).IsHomogeneous 6 := by
  unfold denominatorPoly
  exact (((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub (isHomogeneous_X_pow _ 2)).pow 3

/-- Homogeneity of the degree-six substitution, including the zero polynomial. -/
theorem cleared_homogeneous (P : MvPolynomial (Fin n) K) :
    (clearedPolynomial P).IsHomogeneous (6 * ∑ i, P.degreeOf i) := by
  unfold clearedPolynomial
  apply IsHomogeneous.sum
  intro e he
  apply IsHomogeneous.C_mul
  rw [Finset.mul_sum]
  apply IsHomogeneous.prod
  intro i _
  have h := le_degreeOf_of_mem_support i he
  convert ((numerator_homogeneous (K := K) i).pow (e i)).mul
    ((denominator_homogeneous (K := K) i).pow (P.degreeOf i - e i)) using 1 <;> omega

theorem cleared_degree (P : MvPolynomial (Fin n) K) (d : ℕ) (hd : ∀ i, P.degreeOf i ≤ d) :
    (clearedPolynomial P).totalDegree ≤ 6*n*d := by
  apply (cleared_homogeneous P).totalDegree_le.trans
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
  simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 6 h

/-- Exact denominator clearing, hence the same zero set on the common open chart. -/
theorem cleared_evaluation (P : MvPolynomial (Fin n) K) (x : Index n → K)
    (hd : ∀ i, eval x (denominatorPoly i) ≠ 0) :
    eval x (clearedPolynomial P) =
      (∏ i, eval x (denominatorPoly i) ^ P.degreeOf i) *
      eval (fun i => eval x (numeratorPoly i) / eval x (denominatorPoly i)) P := by
  classical
  rw [MvPolynomial.eval_eq' (fun i => _ / _) P]
  simp only [clearedPolynomial, map_sum, map_mul, eval_C, map_prod, map_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [← mul_assoc, mul_comm _ (P.coeff e), mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h := le_degreeOf_of_mem_support i he
  rw [div_pow]
  field_simp [hd i]
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]

theorem cleared_zero_iff (P : MvPolynomial (Fin n) K) (x : Index n → K)
    (hd : ∀ i, eval x (denominatorPoly i) ≠ 0) :
    eval x (clearedPolynomial P) = 0 ↔
      eval (fun i => eval x (numeratorPoly i) / eval x (denominatorPoly i)) P = 0 := by
  rw [cleared_evaluation P x hd, mul_eq_zero, or_iff_right]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hd i)
/-- The open Segre equations imply that all degree-six denominators are nonzero,
and identify the projective quotient entering every coordinate of the pullback. -/
theorem segre_quotients {n : ℕ} (X : Index n → ℂ) (h : quadrics X ∧ cuspQuad X ≠ 0) :
    ∃ t : Fin n → ℂ, ∀ i, t i ^ 3 ≠ 1 ∧ eval X (denominatorPoly i) ≠ 0 ∧
      eval X (numeratorPoly i) / eval X (denominatorPoly i) =
        27 * (t i)^3 * ((t i)^3+8)^3 / ((t i)^3-1)^3 := by
  obtain ⟨s, hs, t, ht, repr⟩ := (segre_open_chart X).mp h
  refine ⟨t, fun i => ?_⟩
  have coord (j : Fin 3) : X (axis i j) = s*t i^(2-j.val) := by
    rw [repr, Finset.prod_eq_single i]
    · simp [axis]
    · intro k _ hk
      simp [axis, Function.update_of_ne hk]
    · simp
  have c0 : X (axis i 0) = s*(t i)^2 := by simpa using coord 0
  have c1 : X (axis i 1) = s*t i := by simpa using coord 1
  have c2 : X (axis i 2) = s := by simpa using coord 2
  have hd : denominator (s*t i^2) (s*t i) s ≠ 0 := by
    unfold denominator
    rw [show s*t i^2*(s*t i)-s^2 = s^2*(t i^3-1) by ring]
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hs) (sub_ne_zero.mpr (ht i)))
  have eD : eval X (denominatorPoly i) = denominator (s*t i^2) (s*t i) s := by
    simp [denominatorPoly, denominator, c0, c1, c2]
  have eN : eval X (numeratorPoly i) = numerator (s*t i^2) (s*t i) s := by
    simp [numeratorPoly, numerator, c0, c1, c2]
    <;> ring
  rw [eD, eN]
  refine ⟨ht i, hd, ?_⟩
  simpa [hs] using (quotient_on_conic _ _ _ (by ring) hd).2.2

theorem segre_cleared_zero {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (X : Index n → ℂ)
    (h : quadrics X ∧ cuspQuad X ≠ 0) :
    ∃ t : Fin n → ℂ, (∀ i, t i^3 ≠ 1) ∧
      (eval X (clearedPolynomial P) = 0 ↔
        eval (fun i => 27*t i^3*(t i^3+8)^3/(t i^3-1)^3) P = 0) := by
  obtain ⟨t, ht⟩ := segre_quotients X h
  refine ⟨t, fun i => (ht i).1, ?_⟩
  rw [cleared_zero_iff P X (fun i => (ht i).2.1)]
  simp_rw [fun i => (ht i).2.2]
end ModularZP
