/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import ModularZP.Graph
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
open scoped Matrix
namespace ModularZP

def adjModThree (p q r s : ZMod 3) : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  !![p*s+q*r,-p*r,q*s; -2*p*q,p^2,-q^2; 2*r*s,-r^2,s^2]

/-- The adjoint kernel in determinant one over the residue field consists of the two scalars. -/
theorem adjoint_kernel_three :
    ∀ p q r s : ZMod 3, p*s-q*r = 1 →
      (adjModThree p q r s = 1 ↔ (p = 1 ∧ q = 0 ∧ r = 0 ∧ s = 1) ∨
        (p = -1 ∧ q = 0 ∧ r = 0 ∧ s = -1)) := by
  decide

theorem integral_adjoint_level (p q r s : ℤ) (h : p*s-q*r = 1) :
    (adjNumerator p q r s).map (Int.cast : ℤ → ZMod 3) = 1 ↔
      ((p : ZMod 3) = 1 ∧ (q : ZMod 3) = 0 ∧ (r : ZMod 3) = 0 ∧ (s : ZMod 3) = 1) ∨
      ((p : ZMod 3) = -1 ∧ (q : ZMod 3) = 0 ∧ (r : ZMod 3) = 0 ∧ (s : ZMod 3) = -1) := by
  have castEq : (adjNumerator p q r s).map (Int.cast : ℤ → ZMod 3) = adjModThree p q r s := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjNumerator, adjModThree]
  rw [castEq]
  apply adjoint_kernel_three
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one] using congrArg (Int.cast : ℤ → ZMod 3) h

/-- Exactly twelve adjoint matrices occur among determinant-one tuples modulo three. -/
theorem adjoint_residue_count :
    (((Finset.univ : Finset ((ZMod 3) × (ZMod 3) × (ZMod 3) × (ZMod 3))).filter
      (fun ⟨p,q,r,s⟩ => p*s-q*r = 1)).image (fun ⟨p,q,r,s⟩ => adjModThree p q r s)).card = 12 := by
  set_option maxRecDepth 10000 in decide
end ModularZP
