import Cells
open MeasureTheory Real Set
namespace SplineGap
def peval : List ℚ → ℝ → ℝ
  | [],_ => 0
  | a::p,x => (a:ℝ)+x*peval p x
def psum : List ℚ → List ℚ → List ℚ
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::psum p q
private theorem psumSpec (p q : List ℚ) (x : ℝ) :
    peval (psum p q) x = peval p x + peval q x := by
  induction p generalizing q with
  | nil => simp [psum,peval]
  | cons a p ih =>
    cases q with
    | nil => simp [psum,peval]
    | cons b q => simp [psum,peval,ih]; ring

private theorem scaleSpec (p : List ℚ) (k : ℚ) (x : ℝ) :
    peval (p.map (k*·)) x = (k:ℝ)*peval p x := by
  induction p with
  | nil => simp [peval]
  | cons a p ih => simp [peval,ih]; ring

def affine (a b : ℚ) : List ℚ → List ℚ
  | [] => []
  | k::p =>
    let q := affine a b p
    psum [k] (psum (q.map (a*·)) (0::q.map (b*·)))
theorem affineSpec (p : List ℚ) (a b : ℚ) (x : ℝ) :
    peval (affine a b p) x = peval p (a+b*x) := by
  induction p with
  | nil => rfl
  | cons k p ih =>
    simp only [affine,psumSpec,peval,scaleSpec,ih,Rat.cast_zero]
    ring

def rangeBox : List ℚ → ℚ × ℚ
  | [] => (0,0)
  | a::p =>
    let r := rangeBox p
    (a+min 0 r.1,a+max 0 r.2)
theorem boxSound (p : List ℚ) {x : ℝ} (hx : 0≤x) (hx' : x≤1) :
    ((rangeBox p).1:ℝ) ≤ peval p x ∧ peval p x ≤ ((rangeBox p).2:ℝ) := by
  induction p with
  | nil => simp [rangeBox,peval]
  | cons a p ih =>
    simp only [rangeBox,peval,Rat.cast_add,Rat.cast_min,Rat.cast_max,Rat.cast_zero,add_le_add_iff_left]
    constructor
    · calc
        _ ≤ x*min 0 ((rangeBox p).1:ℝ) := by
          have h := mul_le_mul_of_nonpos_right hx' (min_le_left 0 ((rangeBox p).1:ℝ))
          simpa using h
        _ ≤ _ := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ih.1) hx
    · calc
        _ ≤ x*max 0 ((rangeBox p).2:ℝ) := mul_le_mul_of_nonneg_left (ih.2.trans (le_max_right _ _)) hx
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hx' (le_max_left 0 ((rangeBox p).2:ℝ))

def qArea : List ℚ → ℕ → ℚ
  | [],_ => 0
  | a::p,k => a/(k+1)+qArea p (k+1)
theorem pevalContinuous (p : List ℚ) : Continuous (peval p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)
theorem areaSound (p : List ℚ) (k : ℕ) :
    ∫ x in (0:ℝ)..1, x^k * peval p x = (qArea p k:ℝ) := by
  induction p generalizing k with
  | nil => simp [peval,qArea]
  | cons a p ih =>
    have he (x : ℝ) : x^k*peval (a::p) x = a*x^k+x^(k+1)*peval p x := by
      simp only [peval,pow_succ]; ring
    simp_rw [he]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,integral_pow,ih]
    · simp [qArea,div_eq_mul_inv]
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact ((continuous_id.pow _).mul (pevalContinuous p)).intervalIntegrable _ _

noncomputable def positiveArea (p : List ℚ) := ∫ x in (0:ℝ)..1, max (peval p x) 0
private theorem halfArea (p : List ℚ) :
    positiveArea p = (positiveArea (affine 0 (1/2) p) + positiveArea (affine (1/2) (1/2) p))/2 := by
  let f := fun x => max (peval p x) 0
  have hc : Continuous f := (pevalContinuous p).max continuous_const
  have hu (a : ℚ) : positiveArea (affine a (1/2) p) =
      2 * ∫ x in (a:ℝ)..a+1/2, f x := by
    unfold positiveArea
    simp_rw [affineSpec]
    change (∫ x in (0:ℝ)..1, f ((a:ℝ)+((1/2:ℚ):ℝ)*x)) = _
    simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    simp_rw [add_comm (a:ℝ)]
    rw [intervalIntegral.integral_comp_mul_add f (by norm_num : (1/2:ℝ)≠0)]
    norm_num
  rw [hu,hu]
  norm_num
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0:ℝ)) (b := 1/2) (c := 1)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  change (∫ x in (0:ℝ)..1, f x) = _
  linarith

def certifyArea (p : List ℚ) (d : ℕ) : ℚ :=
  let r := rangeBox p
  if 0 ≤ r.1 then qArea p 0 else if r.2 ≤ 0 then 0 else
    match d with
    | 0 => r.2
    | k+1 => (certifyArea (affine 0 (1/2) p) k + certifyArea (affine (1/2) (1/2) p) k)/2

theorem certifySound (d : ℕ) (p : List ℚ) : positiveArea p ≤ (certifyArea p d:ℝ) := by
  induction d generalizing p with
  | zero | succ _ _ =>
    rw [certifyArea]
    split_ifs with h₁ h₂
    · have h : positiveArea p = (qArea p 0:ℝ) := by
        unfold positiveArea
        rw [←areaSound]
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num)] at hx
        have hl : (0:ℝ) ≤ (rangeBox p).1 := by exact_mod_cast h₁
        simp [max_eq_left (hl.trans (boxSound p hx.1 hx.2).1)]
      exact h.le
    · simp only [Rat.cast_zero]
      apply le_of_eq
      unfold positiveArea
      calc
        _ = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le (by norm_num)] at hx
          have hh : ((rangeBox p).2:ℝ) ≤ 0 := by exact_mod_cast h₂
          exact max_eq_right ((boxSound p hx.1 hx.2).2.trans hh)
        _ = 0 := by simp
    · first
      | guard_target =ₛ positiveArea p ≤ ((rangeBox p).2:ℝ)
        unfold positiveArea
        calc
          _ ≤ ∫ _ in (0:ℝ)..1, ((rangeBox p).2:ℝ) := by
            apply intervalIntegral.integral_mono_on (by norm_num)
              (((pevalContinuous p).max continuous_const).intervalIntegrable _ _) intervalIntegrable_const
            intro x hx
            apply max_le (boxSound p hx.1 hx.2).2
            exact_mod_cast (le_of_lt (lt_of_not_ge h₂))
          _ = _ := by simp
      | rename_i k ih
        rw [halfArea]
        push_cast
        linarith [ih (affine 0 (1/2) p),ih (affine (1/2) (1/2) p)]
end SplineGap
