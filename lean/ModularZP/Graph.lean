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

def adjNumerator (p q r s : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![p*s+q*r, -p*r, q*s; -2*p*q, p^2, -q^2; 2*r*s, -r^2, s^2]

private theorem gcd_cube {N k x y : ℤ} (hx : N ∣ k*x^2) (hy : N ∣ k*y^2) :
    N ∣ k*(Int.gcd x y : ℤ)^3 := by
  rw [Int.gcd_eq_gcd_ab]
  let a := Int.gcdA x y
  let b := Int.gcdB x y
  convert dvd_add (dvd_mul_of_dvd_left hx (x*a^3 + 3*a^2*y*b))
    (dvd_mul_of_dvd_left hy (3*x*a*b^2 + y*b^3)) using 1 <;> dsimp [a,b] <;> ring

private theorem gcd_fifth {N k x y : ℤ} (hx : N ∣ k*x^3) (hy : N ∣ k*y^3) :
    N ∣ k*(Int.gcd x y : ℤ)^5 := by
  rw [Int.gcd_eq_gcd_ab]
  let a := Int.gcdA x y
  let b := Int.gcdB x y
  convert dvd_add (dvd_mul_of_dvd_left hx (x^2*a^5 + 5*x*a^4*y*b + 10*a^3*y^2*b^2))
    (dvd_mul_of_dvd_left hy (10*x^2*a^2*b^3 + 5*x*a*y*b^4 + y^2*b^5)) using 1 <;> dsimp [a,b] <;> ring

private def lengthSq (a b c : ℤ) := a^2+b^2+c^2

private theorem cauchy (a b c d e f : ℤ) :
    (a*d+b*e+c*f)^2 ≤ lengthSq a b c * lengthSq d e f := by
  dsimp [lengthSq]
  nlinarith only [sq_nonneg (a*e-b*d), sq_nonneg (b*f-c*e), sq_nonneg (c*d-a*f)]

private theorem hadamard (U : Matrix (Fin 3) (Fin 3) ℤ) (w : ℤ) (hw : ∀ i j, |U i j| ≤ w) :
    U.det^2 ≤ 27*w^6 := by
  let a := U 0 0; let b := U 0 1; let c := U 0 2
  let d := U 1 0; let e := U 1 1; let f := U 1 2
  let g := U 2 0; let h := U 2 1; let i := U 2 2
  have row (u : Fin 3) : lengthSq (U u 0) (U u 1) (U u 2) ≤ 3*w^2 := by
    have sq (v : Fin 3) : U u v ^2 ≤ w^2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hw u v) 2
      simpa using this
    dsimp [lengthSq]; linarith [sq 0, sq 1, sq 2]
  have nonneg (x y z : ℤ) : 0 ≤ lengthSq x y z := by dsimp [lengthSq]; positivity
  have hc : lengthSq (e*i-f*h) (f*g-d*i) (d*h-e*g) ≤ lengthSq d e f * lengthSq g h i := by
    dsimp [lengthSq]
    nlinarith only [sq_nonneg (d*g+e*h+f*i)]
  have hexp : U.det = a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g) := by
    simp [Matrix.det_fin_three, a,b,c,d,e,f,g,h,i]
    <;> ring
  rw [hexp]
  calc
    _ ≤ _ := cauchy _ _ _ _ _ _
    _ ≤ lengthSq a b c * (lengthSq d e f * lengthSq g h i) :=
      mul_le_mul_of_nonneg_left hc (nonneg _ _ _)
    _ ≤ (3*w^2) * ((3*w^2)*(3*w^2)) := by
      exact mul_le_mul (row 0) (mul_le_mul (row 1) (row 2) (nonneg _ _ _) (by positivity))
        (mul_nonneg (nonneg _ _ _) (nonneg _ _ _)) (by positivity)
    _ = _ := by ring

/-- Primitive denominator, Cramér divisibility and squared Hadamard bound for three graph columns. -/
theorem graph_complexity (p q r s : ℤ)
    (prim : Int.gcd (Int.gcd p q : ℤ) (Int.gcd r s : ℤ) = 1) (hpos : 0 < p*s-q*r)
    (U V : Matrix (Fin 3) (Fin 3) ℤ) (hU : U.det ≠ 0)
    (hgraph : adjNumerator p q r s * U = (p*s-q*r) • V)
    (w : ℤ) (hw : ∀ i j, |U i j| ≤ w) :
    (∀ k : ℤ, (∀ i j, (p*s-q*r) ∣ k * adjNumerator p q r s i j) ↔ (p*s-q*r) ∣ k) ∧
    (p*s-q*r) ∣ U.det ∧ (p*s-q*r)^2 ≤ 27*w^6 := by
  let N := p*s-q*r
  let B := adjNumerator p q r s
  have den (k : ℤ) : (∀ i j, N ∣ k * B i j) ↔ N ∣ k := by
    constructor
    · intro h
      have hp : N ∣ k*p^2 := h 1 1
      have hq : N ∣ k*q^2 := by simpa [B,adjNumerator] using h 1 2
      have hr : N ∣ k*r^2 := by simpa [B,adjNumerator] using h 2 1
      have hs : N ∣ k*s^2 := h 2 2
      simpa [prim] using gcd_fifth (gcd_cube hp hq) (gcd_cube hr hs)
    · intro h i j
      exact dvd_mul_of_dvd_left h _
  have mat : U.det • B = N • (V * U.adjugate) := calc
    U.det • B = B * (U * U.adjugate) := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, show B*U = N • V from hgraph, Matrix.smul_mul]
  have divides : N ∣ U.det := (den _).mp (fun i j => ⟨(V * U.adjugate) i j, congrFun (congrFun mat i) j⟩)
  have hn : N ≤ |U.det| := Int.le_of_dvd (abs_pos.mpr hU) (by simpa using divides)
  refine ⟨den, divides, ?_⟩
  have hsq := pow_le_pow_left₀ hpos.le hn 2
  exact (by simpa using hsq : N^2 ≤ U.det^2).trans (hadamard U w hw)


end ModularZP

