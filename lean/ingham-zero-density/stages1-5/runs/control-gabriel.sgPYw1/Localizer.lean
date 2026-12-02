import Convexity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex MeasureTheory Set Ingham Fourth
namespace Gabriel
def localized (X : ℕ) (V : ℝ) (z : ℂ) :=
  ((riemannZeta₁ z*mollifier X z-(z-1))/z)*((V:ℂ)/(V+z))^6
theorem localized_diff (X : ℕ) {V : ℝ} (hV : 0<V) : DifferentiableOn ℂ (localized X V) half := by
  intro z hz
  have hz' : 0<z.re := hz
  have nz : z≠0 := by intro h; simp [h] at hz'
  have nv : (V:ℂ)+z≠0 := by intro h; have := congrArg re h; simp at this; linarith
  have m := (mollifier_analytic X z).differentiableAt
  have u := (((differentiable_riemannZeta₁ z).mul m).sub (differentiableAt_id.sub_const 1)).div differentiableAt_id nz
  have v : DifferentiableAt ℂ (fun s : ℂ => (V:ℂ)/(V+s)) z := by fun_prop (disch := assumption)
  exact (u.mul (v.pow 6)).differentiableWithinAt
theorem pole_contract {z : ℂ} (hz : 1/2≤z.re) : ‖z-1‖≤‖z‖ := by
  have h : ‖z-1‖^2≤‖z‖^2 := by simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,one_re,one_im,sub_zero];nlinarith
  nlinarith [norm_nonneg z]
theorem denom_bounds {z : ℂ} {V : ℝ} (hz : 0≤z.re) (hV : 0≤V) :
    V≤‖(V:ℂ)+z‖ ∧ ‖z‖≤‖(V:ℂ)+z‖ := by
  constructor
  · have h := re_le_norm ((V:ℂ)+z);simp at h;linarith
  · have h : ‖z‖^2≤‖(V:ℂ)+z‖^2 := by
      simp only [Complex.sq_norm,normSq_apply,add_re,add_im,ofReal_re,ofReal_im,zero_add]
      nlinarith [mul_nonneg hV hz,sq_nonneg V]
    nlinarith [norm_nonneg ((V:ℂ)+z)]
theorem localized_bound (X : ℕ) {B V : ℝ} (hV : 1≤V) :
    ∃ M : ℝ, ∀ z : ℂ, z.re∈Icc (1/2) B → ‖localized X V z‖≤M := by
  use (9*(1+(X:ℝ))+1)*V
  intro z hz
  have hz' : 0<‖z‖ := by linarith [re_le_norm z,hz.1]
  let D := ‖(V:ℂ)+z‖
  obtain ⟨hd,hs⟩ := denom_bounds (by linarith [hz.1] : 0≤z.re) (by linarith : 0≤V)
  have hd' : 0<D := by dsimp [D];linarith
  have a : ‖riemannZeta₁ z*mollifier X z-(z-1)‖/‖z‖≤(1+(‖z‖+1)*4)*(1+X)+1 := by
    apply (div_le_iff₀ hz').mpr
    apply (norm_sub_le ..).trans; rw [norm_mul]
    have h := mul_le_mul (quarter_growth z (by linarith [hz.1])) (mollifier_bound X (by linarith [hz.1]))
      (norm_nonneg _) (by positivity)
    linarith [pole_contract hz.1]
  have b : (1+(‖z‖+1)*4)*(1+X)+1 ≤ (9*(1+X)+1)*D := by
    have u : 1+(‖z‖+1)*4≤9*D := by dsimp [D];linarith
    nlinarith [mul_le_mul_of_nonneg_right u (show 0≤1+(X:ℝ) by positivity),show 1≤D from hV.trans hd]
  have hq : V/D≤1 := (div_le_one hd').mpr hd
  have hq' : 0≤V/D := div_nonneg (by linarith) hd'.le
  simp only [localized,norm_mul,norm_pow,norm_div,norm_real,Real.norm_of_nonneg (show 0≤V by linarith)]
  calc
    _ ≤ ((9*(1+(X:ℝ))+1)*D)*(V/D) := mul_le_mul (a.trans b)
      (by simpa using pow_le_pow_of_le_one hq' hq (show 1≤6 by decide)) (by positivity) (by positivity)
    _ = _ := by field_simp
theorem localized_eq (X : ℕ) (V : ℝ) {z : ℂ} (hz : z≠1) :
    localized X V z = remainderK X z*((z-1)/z)*((V:ℂ)/(V+z))^6 := by
  have h : riemannZeta₁ z=(z-1)*riemannZeta z := by rw [riemannZeta_eq_inv_sub_mul hz];field_simp
  unfold localized remainderK;rw [h];ring
theorem localized_le (X : ℕ) {V : ℝ} (hV : 0<V) {z : ℂ} (hx : 1/2≤z.re) (hz : z≠1) :
    ‖localized X V z‖≤‖remainderK X z‖*(V/‖(V:ℂ)+z‖)^6 := by
  rw [localized_eq X V hz,norm_mul,norm_mul,norm_pow,norm_div,norm_div,norm_real,Real.norm_of_nonneg hV.le]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (by linarith [re_le_norm z])).mpr (pole_contract hx))
end Gabriel
