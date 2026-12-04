import MR3Distance

noncomputable section
set_option autoImplicit false
open Set Filter
namespace MR2016

def halaszFactor (L M T : ℝ) : ℝ := (1+M)*Real.exp (-M) + 1/T + Real.log L/L

private lemma decay_from_distance {K L M : ℝ} (hL : 1≤L)
    (hm : (285/4096:ℝ)*Real.log L-K≤M) :
    (1+M)*Real.exp (-M) ≤ 32*Real.exp (31*K/32)*L^(-(1/16):ℝ) := by
  have hl := Real.log_nonneg hL
  have hp : 0<L := by linarith
  have e : 1+M≤32*Real.exp (M/32) := by linarith [Real.add_one_le_exp (M/32)]
  calc
    _ ≤ 32*Real.exp (M/32)*Real.exp (-M) := mul_le_mul_of_nonneg_right e (Real.exp_pos _).le
    _ = 32*Real.exp (M/32-M) := by rw [mul_assoc,←Real.exp_add]; rfl
    _ ≤ 32*Real.exp (31*K/32+Real.log L*(-(1/16))) := by
      gcongr
      linarith
    _ = _ := by rw [Real.exp_add,Real.rpow_def_of_pos hp]; ring

private lemma log_error {L : ℝ} (hL : 1≤L) : Real.log L/L ≤ 2*L^(-(1/16):ℝ) := by
  have hp : 0<L := by linarith
  have hn := Real.log_nonneg hL
  rw [div_le_iff₀ hp,Real.rpow_def_of_pos hp,←Real.exp_log hp,mul_assoc,←Real.exp_add]
  rw [Real.log_exp]
  have e : Real.exp (Real.log L/2) ≤ Real.exp (Real.log L*(-(1/16))+Real.log L) := by
    apply Real.exp_le_exp.mpr; linarith
  linarith [Real.add_one_le_exp (Real.log L/2)]

/-- The corrected Halász expression throughout the frequency window of §3 Lemma 3. -/
theorem halasz_factor_saving : ∃ C : ℝ, 0<C ∧ ∀ A : ℝ, 0≤A → ∀ᶠ X : ℝ in atTop,
    ∀ t : ℝ, (Real.log X)^((1:ℝ)/16)≤t → t≤X^A → ∀ f : ℕ → ℝ, (∀ p, p.Prime → |f p|≤1) →
      let L := Real.log X
      let T := L^((1:ℝ)/16)/2
      halaszFactor L (minDistance X f t T) T ≤ C*L^(-(1/16):ℝ) := by
  obtain ⟨K,hK,H⟩ := full_distance_bound
  refine ⟨32*Real.exp (31*K/32)+4,by positivity,?_⟩
  intro A hA
  have tp := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp Real.tendsto_log_atTop
  filter_upwards [H (A+1) (by linarith),tp.eventually_ge_atTop 2,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℝ)] with X hx h2 hL hX
  intro t ht hu f hf
  dsimp only [Function.comp_apply] at h2
  let L := Real.log X
  let T := L^((1:ℝ)/16)/2
  have hT : 1≤T := by dsimp [T,L]; linarith
  obtain ⟨v,hv,hm⟩ := minDistance_attained X f t T (by linarith)
  have tv : 1≤t+v := by dsimp only [T,L] at hv; linarith [hv.1]
  have hi : t+v ≤ X^(A+1) := by
    have htp : T≤t := by dsimp [T,L]; linarith
    rw [Real.rpow_add_one (by linarith : X≠0)]
    calc
      _ ≤ 2*X^A := by linarith [hv.2]
      _ ≤ _ := by rw [mul_comm]; gcongr
  have b := hx (t+v) (by rwa [abs_of_nonneg (by linarith)]) (by rwa [abs_of_nonneg (by linarith)]) f hf
  have hr : 1≤L^((49:ℝ)/64) := Real.one_le_rpow hL (by norm_num)
  have k : K/L^((49:ℝ)/64)≤K := div_le_self hK hr
  change (285/4096:ℝ)*Real.log L-K/L^((49:ℝ)/64)≤_ at b
  have dm : (285/4096:ℝ)*Real.log L-K ≤ minDistance X f t T := by rw [hm]; linarith
  have ti : 1/T = 2*L^(-(1/16):ℝ) := by
    rw [Real.rpow_neg (by linarith : 0≤L)]; dsimp [T]; ring
  change halaszFactor L (minDistance X f t T) T ≤ _
  rw [halaszFactor,ti]
  linarith [decay_from_distance hL dm,log_error hL]

end MR2016
