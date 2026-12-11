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

def frame (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![-z, z^2; -1, z]

def complexStructure (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 * (y : ℂ))⁻¹) • !![(x : ℂ), -((x : ℂ)^2 + (y : ℂ)^2); 1, -(x : ℂ)]

private theorem cleared_frame (u v : ℂ) (hv : v ≠ 0) :
    v^2 • frame (u/v) = !![-(u*v), u^2; -(v^2), u*v] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame, div_pow] <;> field_simp [hv] <;> ring

/-- Holomorphic frame eigenvalue, Killing norm, and Möbius covariance in one sl₂ block. -/
theorem frame_identities (x y : ℝ) (hy : 0 < y) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    let z : ℂ := x + y * Complex.I
    let G := g.val.map (Complex.ofReal)
    let j := complexStructure x y
    j * frame z - frame z * j = Complex.I • frame z ∧
    4 * ( (frame (star z)) * frame z).trace = 16 * (y : ℂ)^2 ∧
    G * frame z * G.adjugate =
      (G 1 0 * z + G 1 1)^2 • frame ((G 0 0 * z + G 0 1) / (G 1 0 * z + G 1 1)) := by
  dsimp only
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz : z.im ≠ 0 := by simpa [z] using hy.ne'
  have hden : (g.val 1 0 : ℂ)*z + (g.val 1 1 : ℂ) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero_of_im g.toGL hz
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [complexStructure, frame, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hyc] <;> ring_nf <;> simp [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four] <;> ring
  constructor
  · simp [frame, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def]
    <;> ring_nf <;> simp [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four] <;> ring
  · change g.val.map Complex.ofReal * frame z * _ = _ • frame _
    change _ = ((g.val 1 0 : ℂ)*z+(g.val 1 1 : ℂ))^2 • frame (((g.val 0 0 : ℂ)*z+(g.val 0 1 : ℂ))/((g.val 1 0 : ℂ)*z+(g.val 1 1 : ℂ)))
    rw [cleared_frame _ _ hden]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frame, Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two] <;> ring

end ModularZP
