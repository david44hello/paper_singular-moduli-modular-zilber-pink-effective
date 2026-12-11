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

def sheet : Set (Fin 3 → ℝ) := {v | v 0 ^ 2 + v 1 * v 2 = -(1 / 4 : ℝ)}

def period (x y : ℝ) : Fin 3 → ℝ :=
  ![x / (2*y), -(x^2 + y^2) / (2*y), 1 / (2*y)]

private theorem period_sheet (x y : ℝ) (hy : y ≠ 0) : period x y ∈ sheet := by
  change (x/(2*y))^2 + (-(x^2+y^2)/(2*y))*(1/(2*y)) = -(1/4:ℝ)
  field_simp
  <;> ring

private theorem coord_chart (v : Fin 3 → ℝ) (hv : v ∈ sheet) (h : 0 < v 2) :
    ∃! p : ℝ × ℝ, 0 < p.2 ∧ period p.1 p.2 = v := by
  change v 0 ^2 + v 1 * v 2 = -(1/4:ℝ) at hv
  refine ⟨(v 0/v 2, 1/(2*v 2)), ⟨by positivity, ?_⟩, ?_⟩
  · funext i
    fin_cases i <;> simp [period] <;> field_simp [h.ne'] <;> nlinarith
  · rintro ⟨x,y⟩ ⟨hy, he⟩
    have h0 := congrFun he 0
    have h2 := congrFun he 2
    change x/(2*y) = v 0 at h0
    change 1/(2*y) = v 2 at h2
    field_simp [hy.ne'] at h0 h2
    apply Prod.ext <;> dsimp <;> field_simp [h.ne'] <;> nlinarith [congrArg (fun z : ℝ => x*z) h2]

/-- The component of the base point in the real determinant quadric, with chart and inverse. -/
theorem sheet_chart :
    connectedComponentIn sheet (period 0 1) =
      {v | v ∈ sheet ∧ 0 < v 2} ∧
    ∀ v ∈ sheet, 0 < v 2 →
      ∃! p : ℝ × ℝ, 0 < p.2 ∧ period p.1 p.2 = v := by
  refine ⟨?_, coord_chart⟩
  let S : Set (Fin 3 → ℝ) := {v | v ∈ sheet ∧ 0 < v 2}
  let T : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi 0
  let F : ℝ × ℝ → Fin 3 → ℝ := fun p => period p.1 p.2
  have hbase : period 0 1 ∈ S := ⟨period_sheet 0 1 one_ne_zero, by norm_num [period]⟩
  have hconn : IsPreconnected T := isPreconnected_univ.prod isPreconnected_Ioi
  have hcont : ContinuousOn F T := by
    apply continuousOn_pi.2
    intro i
    have hn : ∀ p ∈ T, 2*p.2 ≠ 0 := fun p hp => ne_of_gt (mul_pos (by norm_num) hp.2)
    fin_cases i <;> dsimp [F, period] <;> apply ContinuousOn.div _ _ hn <;> fun_prop
  have himage : F '' T = S := by
    ext v
    constructor
    · rintro ⟨⟨x,y⟩, hp,rfl⟩
      exact ⟨period_sheet x y (ne_of_gt hp.2), by change 0 < 1/(2*y); have : 0 < y := hp.2; positivity⟩
    · rintro ⟨hv,h⟩
      obtain ⟨p, h1, _⟩ := coord_chart v hv h
      exact ⟨p, ⟨Set.mem_univ _, h1.1⟩, h1.2⟩
  apply Set.Subset.antisymm
  · intro v hv
    have hsub := connectedComponentIn_subset sheet (period 0 1)
    refine ⟨hsub hv, ?_⟩
    by_contra! h
    obtain ⟨w, hw, hw0⟩ := isPreconnected_connectedComponentIn.intermediate_value hv
      (mem_connectedComponentIn hbase.1) (continuous_apply (2 : Fin 3)).continuousOn
      (show (0:ℝ) ∈ Set.Icc (v 2) (period 0 1 2) from ⟨h, hbase.2.le⟩)
    have he := hsub hw
    change w 0 ^2 + w 1*w 2 = -(1/4:ℝ) at he
    change w 2 = 0 at hw0
    rw [hw0] at he
    nlinarith [sq_nonneg (w 0)]
  · exact (himage ▸ hconn.image F hcont : IsPreconnected S).subset_connectedComponentIn hbase (fun _ h => h.1)


end ModularZP

