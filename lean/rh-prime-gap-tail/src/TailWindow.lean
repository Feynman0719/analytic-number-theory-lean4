import TailGram
open MeasureTheory Set Real
noncomputable section
namespace PrimeTail
def stretch : ℝ := 1001/1000
def window (x u : ℝ) := witness ((u-(log x+stretch*halfWidth))/stretch)

theorem width_le : log 2.001 ≤ stretch*log 2 := by
  have hz : (2001:ℕ)^1000 ≤ 2^1001*1000^1000 := by decide +kernel
  have hr : (2001:ℝ)^1000 ≤ 2^1001*1000^1000 := by exact_mod_cast hz
  have h := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at h
  rw [show (2.001:ℝ) = 2001/1000 by norm_num, log_div (by norm_num) (by norm_num)]
  unfold stretch
  norm_num at h
  linarith

theorem witness_nonneg (u : ℝ) : 0≤witness u :=
  (Set.indicator_nonneg (fun _ _ => by norm_num) _).trans (witness_barrier u)

theorem window_one {x y : ℝ} (hx : 0<x) (hl : x≤y) (hu : y≤2.001*x) :
    1 ≤ window x (log y) := by
  have h0 := log_le_log hx hl
  have h1 := log_le_log (hx.trans_le hl) hu
  rw [log_mul (by norm_num) hx.ne'] at h1
  have hs : 0<stretch := by norm_num [stretch]
  have hm : (log y-(log x+stretch*halfWidth))/stretch ∈ Icc (-halfWidth) halfWidth := by
    constructor
    · apply (le_div_iff₀ hs).mpr
      linarith
    · apply (div_le_iff₀ hs).mpr
      unfold halfWidth
      linarith [width_le]
  simpa [window,Set.indicator_of_mem hm] using witness_barrier ((log y-(log x+stretch*halfWidth))/stretch)

theorem window_integrable (x : ℝ) : Integrable (window x) := by
  have h := witness_admissible.2.1.comp_mul_left' (by norm_num [stretch] : stretch⁻¹ ≠ 0)
  have h' : Integrable (fun u : ℝ => witness (u/stretch)) := by
    convert h using 1
    funext u
    rw [div_eq_inv_mul]
  exact h'.comp_sub_right (log x+stretch*halfWidth)

theorem angular_dilate (w : ℝ → ℝ) {s : ℝ} (hs : 0<s) (t : ℝ) :
    angular (fun x => w (x/s)) t = (s:ℂ)*angular w (s*t) := by
  let f := fun v : ℝ => phase (s*t) v*(w v : ℂ)
  have he (x : ℝ) : phase t x = phase (s*t) (x/s) := by
    unfold phase
    push_cast
    congr 1
    field_simp [show (s:ℂ)≠0 by exact_mod_cast hs.ne']
  change (∫ x, phase t x * (w (x/s):ℂ)) = _
  simp_rw [he]
  change (∫ x, f (x/s)) = _
  rw [Measure.integral_comp_div,abs_of_pos hs]
  rfl

theorem window_bound (x t : ℝ) : ‖angular (window x) t‖ ≤
    (stretch*7.44969616587)/(6+t^2) := by
  have hs : 0<stretch := by norm_num [stretch]
  change ‖angular (fun u => (fun v => witness (v/stretch)) (u-_)) t‖ ≤ _
  rw [angular_translate (fun u : ℝ => witness (u/stretch)) t (log x+stretch*halfWidth),angular_dilate _ hs,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  have hz (a b : ℝ) : ‖phase a b‖ = 1 := by simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [hz,one_mul]
  apply (le_div_iff₀ (by positivity)).mpr
  have h0 := witness_cost (stretch*t)
  have h1 : 6+t^2 ≤ 6+(stretch*t)^2 := by unfold stretch; nlinarith [sq_nonneg t]
  have hh := (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans h0
  nlinarith [mul_le_mul_of_nonneg_left hh hs.le]

theorem haar_weight {ι : Type*} (s : Finset ι) (c : ι → ℂ) (g : ι → ℝ) (x : ℝ) :
    IntegrableOn (fun y : ℝ => y⁻¹*(window x (log y)*‖zerosum s c g (log y)‖^2)) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), y⁻¹*(window x (log y)*‖zerosum s c g (log y)‖^2)) ≤
      (stretch*7.44969616587)*∑ i ∈ s, ∑ j ∈ s, ‖c i‖*‖c j‖/(6+(g i-g j)^2) := by
  let f := fun u => window x u*‖zerosum s c g u‖^2
  have hi := (integrableOn_comp_log_Ioi_zero f).2 (gram_integrable _ _ _ (window_integrable x))
  exact ⟨hi,(integral_comp_log_Ioi_zero f).trans_le
    (gram_bound s c g _ (window_integrable x) _ (window_bound x))⟩
end PrimeTail
