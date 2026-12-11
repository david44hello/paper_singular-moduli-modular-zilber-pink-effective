/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import ModularZP.Period

@[expose] public section
noncomputable section
open scoped Matrix BigOperators
namespace ModularZP

/-- Integral period lines give a negative-discriminant quadratic and lattice endomorphism. -/
theorem cm_period_line (x y : ℝ) (hy : 0 < y) (a b c w : ℤ) (k : ℝ)
    (h : period x y = k • ![(a : ℝ), (b : ℝ), (c : ℝ)])
    (hb : |b| ≤ w) (hc : |c| ≤ w) :
    let z : ℂ := x + y * Complex.I
    c ≠ 0 ∧ (c : ℂ)*z^2 - 2*(a : ℂ)*z - b = 0 ∧
    4*(a^2+b*c) < 0 ∧ |4*(a^2+b*c)| ≤ 4*w^2 ∧
    ∀ m l : ℤ, ∃ u v : ℤ, (c : ℂ)*z*(m*z+l) = u*z+v := by
  dsimp only
  let z : ℂ := (x:ℂ) + (y:ℂ)*Complex.I
  let t := 2*y*k
  have get (i : Fin 3) := congrFun h i
  have h0 := get 0
  have h1 := get 1
  have h2 := get 2
  change x/(2*y) = k*(a:ℝ) at h0
  change -(x^2+y^2)/(2*y) = k*(b:ℝ) at h1
  change 1/(2*y) = k*(c:ℝ) at h2
  field_simp [hy.ne'] at h0 h1 h2
  have hca : (c:ℝ)*x = a := by linear_combination (c:ℝ)*h0 - (a:ℝ)*h2
  have hcb : (c:ℝ)*(x^2+y^2) = -b := by linear_combination -(c:ℝ)*h1 + (b:ℝ)*h2
  have hcn : (c:ℝ) ≠ 0 := by intro e; rw [e] at h2; simp at h2
  have eqn : (c:ℂ)*z^2 - 2*(a:ℂ)*z - b = 0 := by
    apply Complex.ext <;> simp [z, pow_two, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [hca, hcb, congrArg (fun u : ℝ => x*u) hca, congrArg (fun u : ℝ => y*u) hca]
  have hdisc : (a:ℝ)^2 + b*c = -((c:ℝ)*y)^2 := by
    linear_combination (norm := ring) -((c:ℝ)*x+a)*hca + (c:ℝ)*hcb
  have hd : 4*(a^2+b*c) < 0 := by
    have hs := sq_pos_of_ne_zero (mul_ne_zero hcn hy.ne')
    exact_mod_cast (show 4*((a:ℝ)^2 + b*c) < 0 by linarith)
  refine ⟨by exact_mod_cast hcn, eqn, hd, ?_, ?_⟩
  · rw [abs_of_neg hd]
    have hbc : |b*c| ≤ w*w := by
      rw [abs_mul]
      exact mul_le_mul hb hc (abs_nonneg _) (le_trans (abs_nonneg _) hb)
    nlinarith [neg_le_abs (b*c), sq_nonneg a]
  · intro m l
    refine ⟨2*a*m+c*l, b*m, ?_⟩
    change (c:ℂ)*z*((m:ℂ)*z+l) = _
    push_cast
    linear_combination (m:ℂ)*eqn


end ModularZP

