import SmoothBlock

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Levinson.Young

theorem blockCut_compare {a b D : ℝ} (dp : 0<D) (gap : a+D≤b) {f : ℝ → ℝ}
    (cf : Continuous f) (nn : ∀ t, 0≤f t) :
    (∫ t : ℝ in a+D..b, f t) ≤ ∫ t : ℝ, blockCut a b D t*f t ∧
    (∫ t : ℝ, blockCut a b D t*f t) ≤ ∫ t : ℝ in a..b+D, f t := by
  let g := fun t ↦ blockCut a b D t*f t
  have ab : a≤b := by linarith
  have cg : Continuous g := (blockCut_cont ..).mul cf
  have supp : Function.support g ⊆ Ioc a (b+D) := fun t ht ↦
    blockCut_support ab dp (fun z ↦ ht (by simp [g,z]))
  have whole := intervalIntegral.integral_eq_integral_of_support_subset (μ:=volume) supp
  change _ ≤ ∫ t,g t ∧ (∫ t,g t) ≤ _
  rw [←whole]
  constructor
  · have plateau : (∫ t : ℝ in a+D..b, f t) = ∫ t : ℝ in a+D..b, g t := by
      apply intervalIntegral.integral_congr; intro t ht; rw [uIcc_of_le gap] at ht
      simp [g,blockCut_plateau dp ht.1 ht.2]
    rw [plateau]
    exact intervalIntegral.integral_mono_interval (by linarith) gap (by linarith)
      (ae_of_all _ fun x ↦ mul_nonneg (blockCut_range ab dp x).1 (nn x)) (cg.intervalIntegrable ..)
  · apply intervalIntegral.integral_mono_on (by linarith) (cg.intervalIntegrable ..) (cf.intervalIntegrable ..)
    intro t _; exact mul_le_of_le_one_left (nn t) (blockCut_range ab dp t).2

def width (X : ℝ) := X/Real.log X
def startCut (upper : Bool) (X : ℝ) := if upper then X-width X else X
def endCut (upper : Bool) (X : ℝ) := if upper then 2*X else 2*X-width X
def dyadicCut (upper : Bool) (X : ℝ) := blockCut (startCut upper X) (endCut upper X) (width X)

private theorem width_facts {X : ℝ} (hp : 0<X) (lp : 4≤Real.log X) :
    0<width X ∧ width X≤X/4 ∧ 0<(2*X)/Real.log (2*X) ∧ (2*X)/Real.log (2*X)≤2*width X := by
  have xl : 0<Real.log X := by linarith
  have lg : Real.log X≤Real.log (2*X) := Real.log_le_log hp (by linarith)
  have ls : 0<Real.log (2*X) := xl.trans_le lg
  unfold width
  refine ⟨div_pos hp xl,div_le_div_of_nonneg_left hp.le (by norm_num) lp,by positivity,?_⟩
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) xl lg

theorem dyadic_windows (J : ℕ) : ∃ W : ℝ, 0≤W ∧ ∀ {X : ℝ}, 0<X → 4≤Real.log X → ∀ b : Bool,
    Window (2*X) W J (fun t ↦ (dyadicCut b X t:ℂ)) ∧ ∀ t, ‖(dyadicCut b X t:ℂ)‖≤1 := by
  obtain ⟨W,wp,win⟩ := blockCut_windows J
  refine ⟨W,wp,?_⟩; intro X xp h b
  obtain ⟨dp,dl,ys,scale⟩ := width_facts xp h
  have ab : startCut b X≤endCut b X := by cases b <;> simp [startCut,endCut] <;> linarith
  constructor
  · apply win dp ys scale ab
    · cases b <;> simp [startCut] <;> linarith
    · cases b <;> simp [endCut] <;> linarith
  · intro t
    obtain ⟨n,l⟩ := blockCut_range ab dp t
    simpa only [Complex.norm_real,Real.norm_eq_abs,dyadicCut,abs_of_nonneg n] using
      (show |blockCut (startCut b X) (endCut b X) (width X) t|≤1 by rwa [abs_of_nonneg n])

theorem sharp_sandwich {X : ℝ} (xp : 0<X) (lg : 4≤Real.log X) {f : ℝ → ℝ}
    (cf : Continuous f) (nn : ∀ t, 0≤f t) :
    (∫ t, dyadicCut false X t*f t) ≤ (∫ t : ℝ in X..2*X, f t) ∧
    (∫ t : ℝ in X..2*X, f t) ≤ ∫ t, dyadicCut true X t*f t := by
  obtain ⟨dp,dl,_,_⟩ := width_facts xp lg
  have lo := (blockCut_compare (a:=X) (b:=2*X-width X) dp (by linarith) cf nn).2
  have hi := (blockCut_compare (a:=X-width X) (b:=2*X) dp (by linarith) cf nn).1
  simpa [dyadicCut,startCut,endCut] using And.intro lo hi

theorem cut_mass_tendsto (b : Bool) :
    Tendsto (fun X : ℝ ↦ (∫ t,dyadicCut b X t)/X) atTop (𝓝 1) := by
  have inv : Tendsto (fun X : ℝ ↦ 2/Real.log X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have lo : Tendsto (fun X : ℝ ↦ 1-2/Real.log X) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub inv
  have hi : Tendsto (fun X : ℝ ↦ 1+2/Real.log X) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add inv
  have both : ∀ᶠ X : ℝ in atTop, 1-2/Real.log X ≤ (∫ t,dyadicCut b X t)/X ∧
      (∫ t,dyadicCut b X t)/X ≤ 1+2/Real.log X := by
    filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 4] with X xp lg
    obtain ⟨dp,dl,_,_⟩ := width_facts xp lg
    have gap : startCut b X+width X≤endCut b X := by cases b <;> simp [startCut,endCut] <;> linarith
    have H := blockCut_compare dp gap (continuous_const (y:=(1:ℝ))) (fun _ ↦ zero_le_one)
    simp only [mul_one,intervalIntegral.integral_const,smul_eq_mul] at H
    rw [le_div_iff₀ xp,div_le_iff₀ xp]
    have e : 2/Real.log X*X=2*width X := by unfold width; ring
    rcases H with ⟨l,r⟩
    cases b <;> simp only [dyadicCut,startCut,endCut,Bool.false_eq_true,ite_false,ite_true] at l r ⊢ <;> constructor <;> nlinarith only [l,r,e,dp]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi (both.mono fun _ h ↦ h.1) (both.mono fun _ h ↦ h.2)

end Levinson.Young
