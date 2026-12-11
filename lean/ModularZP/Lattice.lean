/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import ModularZP.Period
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
noncomputable section
open scoped Matrix
namespace ModularZP

def adBlock (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -v 2, v 1; -2*v 1, 2*v 0, 0; 2*v 2, 0, -2*v 0]

def killingBlock : Matrix (Fin 3) (Fin 3) ℝ := !![8,0,0; 0,0,4; 0,4,0]

theorem killing_trace (v w : Fin 3 → ℝ) :
    (adBlock v * adBlock w).trace = v ⬝ᵥ (killingBlock *ᵥ w) := by
  simp [adBlock, killingBlock, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  <;> ring

theorem ad_cubic (v : Fin 3 → ℝ) :
    adBlock v ^ 3 = (4*(v 0^2 + v 1*v 2)) • adBlock v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adBlock, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

def cartanForm (v : Fin 3 → ℝ) :=
  -(killingBlock * (1 + (2 : ℝ) • adBlock v ^ 2))

def periodLocus : Set (Fin 3 → ℝ) := {v | adBlock v ^ 3 = -adBlock v ∧ (cartanForm v).PosDef}

private theorem cartan_positive (x y : ℝ) (hy : y ≠ 0) : (cartanForm (period x y)).PosDef := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,-x; 2*x/y,1/y,-x^2/y; 0,0,y]
  let d : Fin 3 → ℝ := ![8,4,4]
  have hd : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal (by intro i; fin_cases i <;> norm_num [d])
  have hb : B.det ≠ 0 := by simp [Matrix.det_fin_three, B, hy]
  have form : cartanForm (period x y) = B.conjTranspose * Matrix.diagonal d * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [cartanForm, killingBlock, adBlock, period, B, d, pow_two, Matrix.mul_apply,
        Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.conjTranspose_apply, star_trivial, Fin.sum_univ_three] <;>
      norm_num [Matrix.diagonal, Matrix.one_apply, Matrix.cons_val] <;> field_simp [hy] <;> ring
  exact form ▸ hd.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_det_ne_zero hb)

theorem period_locus_eq_sheet : periodLocus = sheet := by
  ext v
  constructor
  · rintro ⟨cube, pos⟩
    rw [ad_cubic] at cube
    change v 0^2 + v 1*v 2 = -(1/4:ℝ)
    by_contra h
    have hs : 4*(v 0^2+v 1*v 2)+1 ≠ 0 := by intro e; apply h; linarith
    have zero (i j : Fin 3) : adBlock v i j = 0 := by
      have he := congrFun (congrFun cube i) j
      change 4*(v 0^2+v 1*v 2)*adBlock v i j = -adBlock v i j at he
      exact (mul_eq_zero.mp (show (4*(v 0^2+v 1*v 2)+1)*adBlock v i j = 0 by linarith)).resolve_left hs
    have bad := pos.diag_pos (i := 0)
    have e : adBlock v = 0 := Matrix.ext (fun i j => zero i j)
    norm_num [cartanForm, e, killingBlock] at bad
  · intro hv
    change v 0^2 + v 1*v 2 = -(1/4:ℝ) at hv
    have hc : v 2 ≠ 0 := by intro e; rw [e] at hv; nlinarith [sq_nonneg (v 0)]
    have repr : period (v 0/v 2) (1/(2*v 2)) = v := by
      funext i
      fin_cases i <;> simp [period] <;> field_simp [hc] <;> nlinarith
    refine ⟨?_, repr ▸ cartan_positive _ _ (by simp [hc])⟩
    rw [ad_cubic, hv]
    norm_num

theorem period_domain_eq_upper :
    connectedComponentIn periodLocus (period 0 1) = {v | v ∈ sheet ∧ 0 < v 2} := by
  rw [period_locus_eq_sheet, sheet_chart.1]
end ModularZP
