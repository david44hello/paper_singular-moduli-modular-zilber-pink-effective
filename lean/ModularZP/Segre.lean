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

abbrev Index (n : ℕ) := Fin n → Fin 3

def quadrics {n : ℕ} (X : Index n → ℂ) : Prop :=
  ∀ a b c d : Index n, (∀ i, (a i).val + (b i).val = (c i).val + (d i).val) →
    X a * X b = X c * X d

def cuspQuad {n : ℕ} (X : Index n → ℂ) : ℂ :=
  ∑ e : Fin n → Bool, (∏ i, if e i then (-1 : ℂ) else 1) *
    X (fun i => if e i then 2 else 0) * X (fun i => if e i then 2 else 1)

/-- Equation (3.15) for every scaled decomposable tensor, including zero factors. -/
theorem cusp_factor {n : ℕ} (v : Fin n → Fin 3 → ℂ) (s : ℂ) :
    cuspQuad (fun a => s * ∏ i, v i (a i)) =
      s^2 * ∏ i, (v i 0 * v i 1 - v i 2 ^ 2) := by
  classical
  let f (i : Fin n) (e : Bool) : ℂ :=
    (if e then -1 else 1) * v i (if e then 2 else 0) * v i (if e then 2 else 1)
  calc
    _ = s^2 * ∑ e : Fin n → Bool, ∏ i, f i (e i) := by
      unfold cuspQuad
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      simp only [f, Finset.prod_mul_distrib]
      ring
    _ = _ := by
      rw [← Fintype.prod_sum]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp [f, Fintype.sum_bool]
      <;> ring

private theorem pivot_decomposition {n : ℕ} (X : Index n → ℂ) (hq : quadrics X)
    (p : Index n) (hp : X p ≠ 0) (a : Index n) :
    X a = X p * ∏ i, (X (Function.update p i (a i)) / X p) := by
  classical
  let idx (S : Finset (Fin n)) : Index n := fun i => if i ∈ S then a i else p i
  have step (S : Finset (Fin n)) :
      X (idx S) = X p * ∏ i ∈ S, (X (Function.update p i (a i)) / X p) := by
    induction S using Finset.induction_on with
    | empty => simp [idx]
    | @insert i S hi ih =>
      have h := hq (idx (insert i S)) p (idx S) (Function.update p i (a i)) (by
        intro j
        by_cases e : j = i
        · subst j
          simp [idx, hi, Nat.add_comm]
        · simp [idx, e, Function.update_of_ne e])
      rw [Finset.prod_insert hi]
      rw [ih] at h
      field_simp [hp] at h ⊢
      linear_combination h
  simpa [idx] using step Finset.univ

private theorem local_conic {n : ℕ} (X : Index n → ℂ) (hq : quadrics X) (p : Index n)
    (i : Fin n) : X (Function.update p i 0) * X (Function.update p i 2) =
      X (Function.update p i 1)^2 := by
  rw [pow_two]
  apply hq
  intro j
  by_cases h : j = i
  · subst j
    simp [Function.update]
  · simp [Function.update_of_ne h]

/-- Exact open affine chart for the printed quadratic equations in arbitrary dimension. -/
theorem segre_open_chart {n : ℕ} (X : Index n → ℂ) :
    (quadrics X ∧ cuspQuad X ≠ 0) ↔
      ∃ s : ℂ, s ≠ 0 ∧ ∃ t : Fin n → ℂ, (∀ i, t i ^ 3 ≠ 1) ∧
        ∀ a, X a = s * ∏ i, t i ^ (2 - (a i).val) := by
  classical
  constructor
  · rintro ⟨hq, hn⟩
    obtain ⟨p, hp⟩ : ∃ p, X p ≠ 0 := by
      by_contra! h
      simp [cuspQuad, h] at hn
    let v (i : Fin n) (j : Fin 3) := X (Function.update p i j) / X p
    have repr : X = fun a => X p * ∏ i, v i (a i) :=
      funext (pivot_decomposition X hq p hp)
    have he : cuspQuad X = (X p)^2 * ∏ i, (v i 0*v i 1 - v i 2^2) :=
      (congrArg cuspQuad repr).trans (cusp_factor v (X p))
    rw [he] at hn
    have nz := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).2)
    have con (i : Fin n) : v i 0 * v i 2 = v i 1 ^2 := by
      dsimp [v]
      field_simp [hp]
      linear_combination local_conic X hq p i
    have hv (i : Fin n) : v i 2 ≠ 0 := by
      intro h
      have e : v i 1 = 0 := by simpa [h] using (con i).symm
      exact nz i (Finset.mem_univ _) (by simp [h, e])
    let t (i : Fin n) := v i 1 / v i 2
    have form (i : Fin n) (j : Fin 3) : v i j = v i 2 * t i ^ (2-j.val) := by
      fin_cases j <;> norm_num [t] <;> field_simp [hv i] <;> first | exact con i | ring
    refine ⟨X p * ∏ i, v i 2, mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr (fun i _ => hv i)), t, ?_, ?_⟩
    · intro i e
      apply nz i (Finset.mem_univ _)
      rw [form i 0, form i 1]
      norm_num
      linear_combination (norm := ring) (v i 2)^2*e
    · intro a
      calc
        X a = X p * ∏ i, v i (a i) := congrFun repr a
        _ = _ := by simp_rw [form _ (a _)]; rw [Finset.prod_mul_distrib]; ring
  · rintro ⟨s, hs, t, ht, h⟩
    constructor
    · intro a b c d sums
      rw [h a, h b, h c, h d]
      suffices eq : (∏ i, t i^(2-(a i).val)) * (∏ i, t i^(2-(b i).val)) =
          (∏ i, t i^(2-(c i).val)) * (∏ i, t i^(2-(d i).val)) by linear_combination s^2 * eq
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← pow_add, ← pow_add]
      congr 1
      have := sums i
      have := (a i).isLt
      have := (b i).isLt
      have := (c i).isLt
      have := (d i).isLt
      omega
    · rw [funext h, cusp_factor (fun i j => t i ^ (2-j.val)) s]
      apply mul_ne_zero (pow_ne_zero _ hs)
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      norm_num
      exact sub_ne_zero.mpr (by convert ht i using 1 <;> ring)


end ModularZP

