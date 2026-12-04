import DualGeometry
open Real Set MeasureTheory FourierTransform
noncomputable section
namespace CMQR
def cut (t x : ℝ) : ℝ := (Iic t).indicator weight x
def cutC (t x : ℝ) := (cut t x : ℂ)
theorem cutInt (t : ℝ) : Integrable (cut t) :=
  (integrableOn_exp_mul_Iic pi_pos t).integrable_indicator measurableSet_Iic
def dir (x : ℝ) : ℂ := 1-2*(x:ℂ)*Complex.I
theorem dirNe (x : ℝ) : dir x ≠ 0 := by
  intro e; have h := congrArg Complex.re e; simp [dir,Complex.mul_re] at h

theorem cutTransform (t x : ℝ) :
    𝓕 (cutC t) x = Complex.exp ((π:ℂ)*dir x*t) / ((π:ℂ)*dir x) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have eq (y : ℝ) : Complex.exp (↑(-2*π*y*x)*Complex.I) • cutC t y =
      (Iic t).indicator (fun u : ℝ => Complex.exp (((π:ℂ)*dir x)*u)) y := by
    by_cases h : y ∈ Iic t
    · rw [indicator_of_mem h]; unfold cutC cut
      rw [indicator_of_mem h]; simp only [smul_eq_mul,weight,Complex.ofReal_exp,←Complex.exp_add,dir]
      congr 1; push_cast; ring
    · simp [h,cutC,cut]
  simp_rw [eq]; rw [integral_indicator measurableSet_Iic,integral_exp_mul_complex_Iic]
  simp [dir,Complex.mul_re,pi_pos]

def stair (δ : ℝ) : List ℚ → ℚ → ℕ → ℝ → ℝ
  | [], b,n => fun x => (b:ℝ)*cut (n*δ) x
  | v::vs,b,n => fun x => ((b-v:ℚ):ℝ)*cut (n*δ) x + stair δ vs v (n+1) x

def jumps : List ℚ → ℚ → List ℚ
  | [], b => [b]
  | v::vs,b => (b-v)::jumps vs v

theorem stairInt (δ : ℝ) (vs : List ℚ) (b : ℚ) (n : ℕ) : Integrable (stair δ vs b n) := by
  induction vs generalizing b n with
  | nil => exact (cutInt _).const_mul _
  | cons v vs ih => exact ((cutInt _).const_mul _).add (ih v _)

private theorem stairBefore (δ : ℝ) (hd : 0≤δ) (vs : List ℚ) (b : ℚ) (n : ℕ) {t : ℝ}
    (ht : t ≤ n*δ) : stair δ vs b n t = (b:ℝ)*weight t := by
  induction vs generalizing b n with
  | nil => simp [stair,cut,ht]
  | cons v vs ih =>
    simp only [stair]
    rw [ih v (n+1) (by push_cast; nlinarith),cut,indicator_of_mem (show t ∈ Iic ((n:ℝ)*δ) from ht)]
    push_cast; ring

private theorem stairAfter (δ : ℝ) (hd : 0≤δ) (vs : List ℚ) (b k : ℚ) (n : ℕ) {t : ℝ}
    (hk : 0≤k) (hs : ∀ v∈vs, -k≤v ∧ v≤1) (ht : (n:ℝ)*δ < t) :
    -(k:ℝ)*weight t ≤ stair δ vs b n t ∧ stair δ vs b n t ≤ weight t := by
  have wp : 0 ≤ weight t := (exp_pos _).le
  induction vs generalizing b n with
  | nil =>
    simp only [stair, cut,indicator_of_notMem (show t ∉ Iic ((n:ℝ)*δ) from not_le.mpr ht),mul_zero]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg_nonpos.mpr hk) wp,wp⟩
  | cons v vs ih =>
    simp only [stair,cut,indicator_of_notMem (show t ∉ Iic ((n:ℝ)*δ) from not_le.mpr ht),mul_zero,zero_add]
    by_cases hn : t ≤ ((n+1:ℕ):ℝ)*δ
    · rw [stairBefore δ hd vs v _ hn]
      have bounds := hs v (by simp)
      exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast bounds.1) wp,
        (mul_le_mul_of_nonneg_right (by exact_mod_cast bounds.2 : (v:ℝ)≤1) wp).trans_eq (one_mul _)⟩
    · exact ih v _ (fun w hw => hs w (by simp [hw])) (lt_of_not_ge hn)

theorem stairBox (δ : ℝ) (hd : 0≤δ) (vs : List ℚ) (k : ℚ) (hk : 0≤k)
    (hs : ∀ v∈vs, -k≤v ∧ v≤1) (t : ℝ) :
    if t ≤ 0 then stair δ vs 1 0 t = weight t
    else -(k:ℝ)*weight t ≤ stair δ vs 1 0 t ∧ stair δ vs 1 0 t ≤ weight t := by
  split_ifs with ht
  · simpa using stairBefore δ hd vs 1 0 (by simpa using ht)
  · exact stairAfter δ hd vs 1 k 0 hk hs (by simpa using lt_of_not_ge ht)

def radial (δ x : ℝ) := Complex.exp ((π:ℂ)*dir x*δ)

theorem stairTransform (δ : ℝ) (vs : List ℚ) (b : ℚ) (n : ℕ) (x : ℝ) :
    𝓕 (fun t => (stair δ vs b n t:ℂ)) x =
      radial δ x^n * ev (jumps vs b) (radial δ x) / ((π:ℂ)*dir x) := by
  have cf (n : ℕ) : 𝓕 (cutC ((n:ℝ)*δ)) x = radial δ x^n / ((π:ℂ)*dir x) := by
    rw [cutTransform,radial,← Complex.exp_nat_mul]
    push_cast; congr 2; ring
  have add (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) :
      𝓕 (fun t => f t+g t) x = 𝓕 f x + 𝓕 g x := by
    exact congrFun (VectorFourier.fourierIntegral_add (L:=innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hf hg) x
  have scale (d : ℚ) (j : ℕ) :
      𝓕 (fun t => (d:ℂ)*cutC ((j:ℝ)*δ) t) x = (d:ℂ)*𝓕 (cutC ((j:ℝ)*δ)) x := by
    rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,←integral_const_mul]
    apply integral_congr_ae; filter_upwards with t; simp only [smul_eq_mul]; ring
  induction vs generalizing b n with
  | nil =>
    simp only [stair,Complex.ofReal_mul,Complex.ofReal_ratCast]
    change 𝓕 (fun t => (b:ℂ)*cutC ((n:ℝ)*δ) t) x = _
    rw [scale,cf]; simp [jumps,ev]; ring
  | cons v vs ih =>
    simp only [stair,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_ratCast]
    change 𝓕 (fun t => ((b-v:ℚ):ℂ)*cutC ((n:ℝ)*δ) t + (stair δ vs v (n+1) t:ℂ)) x = _
    rw [add (fun t => ((b-v:ℚ):ℂ)*cutC ((n:ℝ)*δ) t) (fun t => (stair δ vs v (n+1) t:ℂ)) ((cutInt _).ofReal.const_mul _) (stairInt _ _ _ _).ofReal,scale,cf,ih]
    change _ = radial δ x^n * (((b-v:ℚ):ℂ) + radial δ x*ev (jumps vs v) (radial δ x)) / _
    rw [pow_succ]; ring
end CMQR
