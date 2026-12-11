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
#print axioms ModularZP.sheet_chart
#print axioms ModularZP.frame_identities
#print axioms ModularZP.cusp_factor
#print axioms ModularZP.segre_open_chart
#print axioms ModularZP.quotient_on_conic
#print axioms ModularZP.graph_complexity
#print axioms ModularZP.cm_period_line
#print axioms ModularZP.cusp_exponent
