import Mathlib.Analysis.Complex.Hadamard

open Complex Complex.HadamardThreeLines Filter Set
open scoped Topology

namespace QuadTwistThreeLines

theorem norm_le_of_three_lines_half_two (F : ℂ → ℂ) {B₀ B₁ : ℝ} {ρ : ℂ}
    (hd : DiffContOnCl ℂ F (verticalStrip (1/2) 2))
    (hb : BddAbove ((norm ∘ F) '' verticalClosedStrip (1/2) 2))
    (hl : ∀ t : ℝ, ‖F ((1/2 : ℂ) + t * I)‖ ≤ B₀)
    (hr : ∀ t : ℝ, ‖F (2 + t * I)‖ ≤ B₁)
    (hρ : 1/2 ≤ ρ.re ∧ ρ.re ≤ 2) :
    let w := (ρ.re - 1/2) / (3/2)
    ‖F ρ‖ ≤ B₀ ^ (1-w) * B₁ ^ w := by
  dsimp only
  rw [show (3/2 : ℝ) = 2 - 1/2 by norm_num]
  apply norm_le_interp_of_mem_verticalClosedStrip' (by norm_num) hρ hd hb
  · intro z hz
    change z.re = 1/2 at hz
    have e : (1/2 : ℂ) + z.im * I = z := by
      rw [← Complex.re_add_im z]; simp [hz]
    simpa only [e] using hl z.im
  · intro z hz
    change z.re = 2 at hz
    have e : (2 : ℂ) + z.im * I = z := by
      rw [← Complex.re_add_im z]; simp [hz]
    simpa only [e] using hr z.im

theorem card_bad_le_of_three_lines_and_l2 {ι : Type*} {h η m C₀ C₂ : ℝ}
    (hh : 0 < h) (hh' : h < 1/2) (_hη : 0 < η) (hm : 0 < m)
    (hc : 0 < C₀) (hc₂ : 0 ≤ C₂) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ᶠ T : ℝ in atTop, ∀ (B S : Finset ι) (J : ι → ℝ),
      B ⊆ S → (∀ v ∈ S, 0 ≤ J v) →
      (∀ v ∈ B, ∃ σ ∈ Icc (1/2+h) 2,
        let w := (σ-1/2)/(3/2)
        m^2 ≤ (C₀ * (1+J v)^2)^(1-w) * (9/T)^w) →
      (∑ v ∈ S, J v ^ 2) ≤ C₂ * T^(2+2*η) →
      (B.card : ℝ) ≤ C₃ * T^(2-2*h/(3-2*h)+2*η) := by
  let a := 2*h/3
  let p := 2*(1-a)
  let r := h/(3-2*h)
  let K := max C₀ 9
  let k := (m^2/K)^(p⁻¹)
  have ha : 0 < a := by dsimp [a]; positivity
  have hp : 0 < p := by dsimp [p,a]; linarith
  have hr : 0 < r := div_pos hh (by linarith)
  have hK : 0 < K := lt_of_lt_of_le hc (le_max_left ..)
  have hk : 0 < k := by dsimp [k]; positivity
  have hrp : r*p = a := by
    have e : p = (3-2*h)*(2/3) := by dsimp [p,a]; ring
    rw [e, ← mul_assoc]
    dsimp [r,a]
    rw [div_mul_cancel₀ _ (by linarith : 3-2*h ≠ 0)]
    ring
  have hkp : k^p = m^2/K := by
    rw [show k = _ from rfl, ← Real.rpow_mul (by positivity : 0 ≤ m^2/K),
      inv_mul_cancel₀ hp.ne', Real.rpow_one]
  refine ⟨C₂ / (k/2)^2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hr).eventually_ge_atTop (2/k)] with T hT hbig
  intro B S J hBS hJ hbad hL
  have hTpos : 0 < T := by linarith
  have lower (v) (hv : v ∈ B) : k/2 * T^r ≤ J v := by
    obtain ⟨σ, hσ, he⟩ := hbad v hv
    let w := (σ-1/2)/(3/2)
    have hw : a ≤ w := by dsimp [w,a]; linarith [hσ.1]
    have hw' : w ≤ 1 := by dsimp [w]; linarith [hσ.2]
    have hw₀ := ha.le.trans hw
    let x := 1+J v
    have hx : 1 ≤ x := by dsimp [x]; linarith [hJ v (hBS hv)]
    have hx₀ : 0 ≤ x := by linarith
    have hbound : m^2 ≤ K * x^p / T^a := calc
      _ ≤ (K*x^2)^(1-w) * (K/T)^w := by
        apply he.trans
        change (C₀*x^2)^(1-w) * (9/T)^w ≤ _
        gcongr
        · exact le_max_left .. 
        · exact le_max_right ..
      _ = K * x^(2*(1-w)) / T^w := by
        rw [Real.mul_rpow hK.le (sq_nonneg x), Real.div_rpow hK.le hTpos.le,
          ← Real.rpow_natCast_mul hx₀]
        rw [show K ^ (1-w) * x ^ ((2:ℕ) * (1-w)) * (K^w/T^w) =
          (K^(1-w)*K^w)*x^(2*(1-w))/T^w by norm_num; ring,
          ← Real.rpow_add hK]; simp
      _ ≤ _ := by
        apply div_le_div₀ (by positivity) _ (by positivity) (Real.rpow_le_rpow_of_exponent_le hT hw)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by dsimp [p]; linarith)) hK.le
    have hroot : k*T^r ≤ x := by
      apply (Real.rpow_le_rpow_iff (by positivity) hx₀ hp).mp
      rw [Real.mul_rpow hk.le (by positivity), hkp, ← Real.rpow_mul hTpos.le, hrp]
      have H := (le_div_iff₀ (Real.rpow_pos_of_pos hTpos a)).mp hbound
      field_simp [hK.ne']; nlinarith
    have H := (div_le_iff₀ hk).mp hbig
    dsimp [x] at hroot
    linarith
  have hcount : (B.card : ℝ) * (k/2*T^r)^2 ≤ C₂*T^(2+2*η) := calc
    _ = ∑ _v ∈ B, (k/2*T^r)^2 := by simp
    _ ≤ ∑ v ∈ B, J v ^ 2 := Finset.sum_le_sum fun v hv ↦ by
      exact pow_le_pow_left₀ (by positivity) (lower v hv) 2
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hBS fun _ _ _ ↦ sq_nonneg _).trans hL
  apply le_of_mul_le_mul_right _ (show 0 < (k/2*T^r)^2 by positivity)
  apply hcount.trans_eq
  have e : 2+2*η = (2-2*h/(3-2*h)+2*η) + r*(2:ℕ) := by dsimp [r]; ring
  rw [e, Real.rpow_add hTpos, Real.rpow_mul_natCast hTpos.le, mul_pow]
  field_simp

/-- Convert the counting bound at the conductor scale into its X-aspect form. -/
theorem card_bad_le_sqrt {ι : Type*} (B : Finset ι) {N X A h η : ℝ}
    (hn : 0 ≤ N) (hx : 0 ≤ X)
    (H : (B.card : ℝ) ≤ A * (Real.sqrt (N*X))^(2-2*h/(3-2*h)+2*η)) :
    (B.card : ℝ) ≤ (A*N^(1-h/(3-2*h)+η))*X^(1-h/(3-2*h)+η) := by
  apply H.trans_eq
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hn hx),
    show (1/2:ℝ)*(2-2*h/(3-2*h)+2*η)=1-h/(3-2*h)+η by ring,
    Real.mul_rpow hn hx, mul_assoc]

end QuadTwistThreeLines
#print axioms QuadTwistThreeLines.norm_le_of_three_lines_half_two
#print axioms QuadTwistThreeLines.card_bad_le_of_three_lines_and_l2
#print axioms QuadTwistThreeLines.card_bad_le_sqrt
