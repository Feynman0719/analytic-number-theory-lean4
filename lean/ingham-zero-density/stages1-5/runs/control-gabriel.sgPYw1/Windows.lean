import Localizer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Filter MeasureTheory Set Ingham Fourth
open scoped ComplexConjugate
namespace Gabriel
def leftBudget (A B K V : ℝ) :=
  4*((A*V*(1+Real.log V)^4)^(1/3:ℝ)*(B*(V+K)*Real.log K)^(2/3:ℝ)+V)
theorem scale_budget {A B K V r : ℝ} (hA : 0<A) (hB : 0<B) (hK : 1≤K) (hV : 1≤V) (hr : 1≤r) :
    4*((A*(r*V)*Real.log (r*V)^4)^(1/3:ℝ)*(B*(r*V+K)*Real.log K)^(2/3:ℝ)+r*V)
      ≤ r^8*leftBudget A B K V := by
  have hp : 0<r := by linarith
  have hV' : 0<V := by linarith
  have hl := Real.log_nonneg hV
  have hk := Real.log_nonneg hK
  have hrv := one_le_mul_of_one_le_of_one_le hr hV
  have logbd : Real.log (r*V) ≤ r*(1+Real.log V) := by
    rw [Real.log_mul hp.ne' hV'.ne']; nlinarith [Real.log_le_sub_one_of_pos hp,mul_nonneg (sub_nonneg.mpr hr) hl]
  have hr₅ : r^5≤r^8 := pow_le_pow_right₀ hr (by decide)
  have hr₈ : r≤r^8 := by simpa using pow_le_pow_right₀ hr (show 1≤8 by decide)
  let a := A*V*(1+Real.log V)^4
  let b := B*(V+K)*Real.log K
  have ha : 0≤a := by dsimp [a];positivity
  have hb : 0≤b := by dsimp [b];positivity
  have aa : A*(r*V)*Real.log (r*V)^4 ≤ r^8*a := calc
    _ ≤ A*(r*V)*(r*(1+Real.log V))^4 := by
      gcongr
      exact Real.log_nonneg hrv
    _ = r^5*a := by dsimp [a];ring
    _ ≤ _ := by gcongr
  have bb : B*(r*V+K)*Real.log K ≤ r^8*b := calc
    _ ≤ B*(r*(V+K))*Real.log K := by gcongr; nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0≤K by linarith)]
    _ = r*b := by dsimp [b];ring
    _ ≤ _ := by gcongr
  have common : (r^8)^(1/3:ℝ)*(r^8)^(2/3:ℝ)=r^8 := by rw [← Real.rpow_add (by positivity : 0<r^8)];norm_num
  have m := mul_le_mul (Real.rpow_le_rpow (by positivity) aa (by norm_num : (0:ℝ)≤1/3))
    (Real.rpow_le_rpow (by positivity) bb (by norm_num : (0:ℝ)≤2/3))
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (mul_nonneg (by positivity) ha) _)
  rw [Real.mul_rpow (by positivity) ha,Real.mul_rpow (by positivity) hb] at m
  dsimp only [leftBudget]
  nlinarith [mul_le_mul_of_nonneg_right hr₈ hV'.le,
    show (r^8)^(1/3:ℝ)*a^(1/3:ℝ)*((r^8)^(2/3:ℝ)*b^(2/3:ℝ))=r^8*(a^(1/3:ℝ)*b^(2/3:ℝ)) by linear_combination a^(1/3:ℝ)*b^(2/3:ℝ)*common]
theorem compare_moment {f g : ℝ → ℝ} {H V q : ℝ} (hv : H≤V)
    (hf : ∀ t, 0≤f t) (hg : IntervalIntegrable g volume H V)
    (bound : ∀ t∈Icc H V, f t≤q*g t) :
    (∫ t in H..V,f t) ≤ q*(∫ t in H..V,g t) := by
  rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hv,intervalIntegral.integral_of_le hv]
  apply integral_mono_of_nonneg (.of_forall hf) ((hg.const_mul q).1)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  exact bound t ⟨ht.1.le,ht.2⟩
theorem line_cont (X : ℕ) {x : ℝ} (hx : x≠1) : Continuous (fun t => remainderK X (line x t)) := by
  apply continuous_iff_continuousAt.mpr; intro t
  have nz : line x t ≠ 1 := fun h => hx (congrArg re h)
  have m := ((differentiableAt_riemannZeta nz).mul (mollifier_analytic X (line x t)).differentiableAt).sub_const 1
  exact m.continuousAt.comp (by simp only [funext (line_eq x)];fun_prop)
theorem sym_window {g : ℝ → ℝ} (cg : Continuous g) (pos : ∀ t,0≤g t) (sym : ∀ t,g (-t)=g t)
    {u v S : ℝ} (hu : -S≤u) (huv : u≤v) (hv : v≤S) :
    (∫ t in u..v,g t)≤2*(∫ t in 0..S,g t) := by
  apply (intervalIntegral.integral_mono_interval hu huv hv (.of_forall pos) (cg.intervalIntegrable _ _)).trans_eq
  have h := intervalIntegral.integral_comp_neg (a:=0) (b:=S) g
  simp only [sym,neg_zero] at h
  have m := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cg.intervalIntegrable (-S) 0) (cg.intervalIntegrable 0 S)
  linarith
theorem even_left (X : ℕ) (t p : ℝ) :
    ‖remainderK X (line (1/2) (-t))‖^p=‖remainderK X (line (1/2) t)‖^p := by
  have eq : line (1/2) (-t) = conj (line (1/2) t) := rfl
  have conjEq : remainderK X (conj (line (1/2) t)) = conj (remainderK X (line (1/2) t)) := by
    simp [remainderK,riemannZeta_conj,mollifier_conj]
  rw [eq,conjEq,norm_conj]
end Gabriel
