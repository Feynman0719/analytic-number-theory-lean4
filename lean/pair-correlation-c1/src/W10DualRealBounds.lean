module

public import W10DualFixedPoint
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Sound estimates for the same double-angle recurrence that computes the integer
certificate. `cosine_of_rounding_chain` takes checked rational *roundings*, not
assumptions that individual Fourier coefficients are positive. -/
namespace W10DualRealBounds

open Real

theorem square_difference {a b L : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ L) :
    |a^2-b^2| ≤ 2*L*|a-b| := by
  have hs : |a+b| ≤ 2*L := (abs_add_le a b).trans (by linarith)
  calc
    |a^2-b^2| = |a+b| * |a-b| := by rw [← abs_mul]; congr 1 ; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (abs_nonneg _)

theorem cos_step {x a b e q : ℝ}
    (ha : |a| ≤ 1) (hc : |Real.cos x-a| ≤ e)
    (hr : |(2*a^2-1)-b| ≤ q) :
    |Real.cos (2*x)-b| ≤ 4*e+q := by
  have hc1 : |Real.cos x| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
  have hsq := square_difference hc1 ha
  have H : |Real.cos (2*x) - (2*a^2-1)| ≤ 4*e := by
    rw [Real.cos_two_mul]
    have h : 2*(Real.cos x)^2 - 1 - (2*a^2-1) = 2*((Real.cos x)^2-a^2) := by ring
    rw [h,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  exact (abs_sub_le (Real.cos (2*x)) (2*a^2-1) b).trans (add_le_add H hr)

theorem initial_error {x y z K D S : ℝ}
    (hK : 0 < K) (_hS : 0 < S) (hD : 0 < D)
    (hx : |x| ≤ 4/K) (hy : |y| ≤ 4/K)
    (hx1 : |x| ≤ 1) (hxy : |x-y| ≤ 1/(D*K))
    (hr : |(1-y^2/2)-z| ≤ 1/S) :
    |Real.cos x-z| ≤ 5/96*(4/K)^4 + 4/(D*K^2) + 1/S := by
  have h := Real.cos_bound hx1
  have hsq := square_difference hx hy
  have hpow := pow_le_pow_left₀ (abs_nonneg x) hx 4
  have hsq' := mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ 2*(4/K))
  have hfactor : (2*(4/K)) * (1/(D*K)) = 8/(D*K^2) := by field_simp; ring
  rw [hfactor] at hsq'
  have hhalf : |(1-x^2/2)-(1-y^2/2)| ≤ 4/(D*K^2) := by
    have he : (1-x^2/2)-(1-y^2/2) = -(x^2-y^2)/2 := by ring
    rw [he, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith [show 8/(D*K^2)=2*(4/(D*K^2)) by ring]
  have H := abs_sub_le (Real.cos x) (1-x^2/2) (1-y^2/2)
  have HH := abs_sub_le (Real.cos x) (1-y^2/2) z
  linarith

theorem cosine_of_rounding_chain (n : ℕ) (x : ℝ) (a : ℕ → ℝ) (e q : ℝ)
    (h₀ : |Real.cos x - a 0| ≤ e)
    (ha : ∀ j < n, |a j| ≤ 1)
    (hr : ∀ j < n, |(2*(a j)^2-1)-a (j+1)| ≤ q) :
    |Real.cos (2^n*x)-a n| ≤ 4^n*e + (4^n-1)*q/3 := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    have hn := ih (fun j hj => ha j (Nat.lt_succ_of_lt hj)) (fun j hj => hr j (Nat.lt_succ_of_lt hj))
    have hh := cos_step (ha n (Nat.lt_succ_self n)) hn (hr n (Nat.lt_succ_self n))
    have he : (2:ℝ)^(n+1)*x=2*(2^n*x) := by ring
    rw [he,pow_succ]
    linarith

/-- If a real factor lies in [0,u], its product with any real Y is bounded below
by u*min(y,0) as soon as a lower bound y for Y is known. -/
theorem tent_lower (f u y Y : ℝ) (hf : 0 ≤ f) (hfu : f ≤ u) (hy : y ≤ Y) :
    u * min y 0 ≤ f * Y := by
  have h₁ : u * min y 0 ≤ f * min y 0 :=
    mul_le_mul_of_nonpos_right hfu (min_le_right _ _)
  exact h₁.trans (mul_le_mul_of_nonneg_left ((min_le_left y 0).trans hy) hf)

/-- Euclidean division with a positive denominator drops less than one unit. -/
theorem int_rounding (v b : ℤ) (hb : 0 < b) :
    0 ≤ (v : ℝ)/(b : ℝ) - (↑(v/b) : ℝ) ∧
    (v : ℝ)/(b : ℝ) - (↑(v/b) : ℝ) < 1 := by
  have hbf : (0:ℝ) < b := by exact_mod_cast hb
  have hm : (b:ℝ)*(↑(v/b) : ℝ) + (↑(v%b) : ℝ) = (v:ℝ) := by
    exact_mod_cast Int.mul_ediv_add_emod v b
  have hmn : (0:ℝ) ≤ (↑(v%b) : ℝ) := by
    exact_mod_cast Int.emod_nonneg v (ne_of_gt hb)
  have hml : (↑(v%b) : ℝ) < (b:ℝ) := by
    exact_mod_cast Int.emod_lt_of_pos v hb
  constructor
  · rw [sub_nonneg,le_div_iff₀ hbf]
    linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hbf]
    nlinarith only [hm,hml]

theorem atom_density_margin {a A v V f u b : ℝ}
    (aL : a ≤ A) (vL : v ≤ V) (hf : 0 ≤ f) (hu : f ≤ u)
    (certificate : b ≤ a+u*min v 0) : b ≤ A+f*V :=
  certificate.trans (add_le_add aL (tent_lower f u v V hf hu vL))

/-- The tent multiplier at a nonzero frequency is determined by the cosine at
twice that argument. In particular, the convention at zero is never divided by. -/
theorem sinc_square_double {x : ℝ} (hx : x ≠ 0) :
    Real.sinc x ^ 2 = 2*(1-Real.cos (2*x))/(2*x)^2 := by
  rw [Real.sinc_of_ne_zero hx, Real.cos_two_mul]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq x]

theorem tent_upper {θ lo d C : ℝ} (hd : 0 ≤ d) (hl : 0 < lo)
    (hx : lo ≤ θ) (hc : C ≤ Real.cos θ) :
    d*(Real.sinc (θ/2))^2 ≤ 2*d*(1-C)/lo^2 := by
  have ht : 0 < θ := lt_of_lt_of_le hl hx
  have hhalf : θ/2 ≠ 0 := by positivity
  have hsq := sinc_square_double hhalf
  have he : 2*(θ/2) = θ := by ring
  rw [he] at hsq
  rw [hsq]
  have hn : 0 ≤ 2*d*(1-C) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (hc.trans (Real.cos_le_one _)))
  calc
    d*(2*(1-Real.cos θ)/θ^2) = (2*d*(1-Real.cos θ))/θ^2 := by ring
    _ ≤ (2*d*(1-C))/θ^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hc 1) (by positivity)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left hn (by positivity)
      exact pow_le_pow_left₀ hl.le hx _

/-- Reflecting a half grid is a finite DFT with nonnegative (scaled) weights.
The statement works on every finite collection, including modes whose density
transform is negative and modes for which the density contribution is positive. -/
theorem weighted_mode_lower {ι : Type*} (idx : Finset ι) (a v c lo : ι → ℝ)
    (ha : ∀ i ∈ idx, 0 ≤ a i) (hv : ∀ i ∈ idx, 0 ≤ v i)
    (hc : ∀ i ∈ idx, lo i ≤ c i) {f u b : ℝ} (hf : 0 ≤ f) (hu : f ≤ u)
    (hcert : b ≤ (∑ i ∈ idx, a i * lo i) + u * min (∑ i ∈ idx, v i * lo i) 0) :
    b ≤ (∑ i ∈ idx, a i * c i) + f * (∑ i ∈ idx, v i * c i) := by
  apply atom_density_margin (a := ∑ i ∈ idx, a i * lo i) (v := ∑ i ∈ idx, v i * lo i)
  · exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hc i hi) (ha i hi)
  · exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hc i hi) (hv i hi)
  · exact hf
  · exact hu
  · exact hcert

end W10DualRealBounds
