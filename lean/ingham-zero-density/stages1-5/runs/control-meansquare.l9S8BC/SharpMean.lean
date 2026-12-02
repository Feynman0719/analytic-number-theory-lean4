import Weighted
import Coefficients
noncomputable section
set_option autoImplicit false
open Complex Filter MeasureTheory
open scoped Topology
namespace Ingham

/-- Mean square of the actual remainder, on an arbitrary interval in Re s > 1. -/
theorem remainder_mean_sharp : ∃ C : ℝ, 0<C ∧ ∀ (X : ℕ) (η H V : ℝ), 0<η → H≤V →
    (∫ t in H..V, ‖remainderK X ((1+η:ℝ)+t*I)‖^2) ≤
    C*(1+(V-H)/(X+1))*(1+1/(2*η))*(1+Real.log (X+1)) := by
  obtain ⟨C,hC,mean⟩ := weighted_mean
  refine ⟨4*C,by positivity,?_⟩
  intro X η H V he hv
  let K := X+1
  let σ := 1+η
  let u := 1+2*η
  let A := 1+(V-H)/(K:ℝ)
  let s := fun t : ℝ => (σ:ℂ)+t*I
  let b := fun n : ℕ => (lambdaK K n : ℂ)
  let a := fun n : ℕ => b n * wave n σ
  have hk : 0<(K:ℝ) := by exact_mod_cast Nat.succ_pos X
  have hA : 0≤A := by dsimp [A]; positivity [sub_nonneg.mpr hv]
  have hu : 1<u := by dsimp [u]; linarith
  have re (t : ℝ) : (s t).re=σ := by simp [s]
  have hs (t : ℝ) : 1<(s t).re := by rw [re]; dsimp [σ]; linarith
  have term (n : ℕ) (hn : 0<n) : (V-H+n)*‖a n‖^2 ≤ A*((lambdaK K n)^2*(n:ℝ)^(-u)) := by
    by_cases h : K<n
    · have hn' : 0<(n:ℝ) := by exact_mod_cast hn
      have hratio := div_le_div_of_nonneg_left (sub_nonneg.mpr hv) hk (show (K:ℝ)≤n by exact_mod_cast h.le)
      have hp : (-σ)*((2:ℕ):ℝ) = -u + (-1) := by dsimp [σ,u]; ring
      rw [show ‖a n‖ = ‖(lambdaK K n : ℂ)‖*‖wave n σ‖ by rw [← norm_mul],
        mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,wave_norm hn,Complex.ofReal_re,
        ← Real.rpow_mul_natCast hn'.le,hp,Real.rpow_add hn',Real.rpow_neg_one]
      calc
        _ = (1+(V-H)/(n:ℝ))*((lambdaK K n)^2*(n:ℝ)^(-u)) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_right hratio 1) (by positivity)
    · simp [a,b,lambdaK,h]
  have finite (N : ℕ) : (∫ t in H..V, ‖polynomial N a t‖^2) ≤
      (4*C)*A*(1+1/(2*η))*(1+Real.log K) := by
    apply (mean N a H V hv).trans
    have mass := coefficient_mass K hu (Finset.Icc 1 N)
    rw [show u-1=2*η by dsimp [u];ring] at mass
    calc
      _ ≤ C*∑ n ∈ Finset.Icc 1 N, A*((lambdaK K n)^2*(n:ℝ)^(-u)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => term n (Finset.mem_Icc.mp hn).1) hC.le
      _ ≤ C*(A*(4*(1+1/(2*η))*(1+Real.log K))) := by
        rw [← Finset.mul_sum]; gcongr
      _ = _ := by ring
  have eq (N : ℕ) (t : ℝ) : polynomial N a t = ∑ n ∈ Finset.range (N+1), LSeries.term b (s t) n := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0<N+1)]
    simp only [LSeries.term_zero,zero_add,Finset.Ico_add_one_right_eq_Icc]
    apply Finset.sum_congr rfl
    intro n hn
    have hp := (Finset.mem_Icc.mp hn).1
    have hn' : (n:ℂ)≠0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [LSeries.term_of_ne_zero (by omega),Complex.cpow_def_of_ne_zero hn',← Complex.natCast_log]
    simp [a,s,wave,mul_add,Complex.exp_add,Complex.exp_neg,div_eq_mul_inv,mul_assoc,mul_comm]
    ring
  have series (t : ℝ) : HasSum (LSeries.term b (s t)) (remainderK X (s t)) := remainder_series X (hs t)
  have conv (t : ℝ) : Tendsto (fun N => polynomial N a t) atTop (𝓝 (remainderK X (s t))) := by
    simp_rw [eq]
    exact (series t).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  let G := fun n => ‖LSeries.term b (s 0) n‖
  have Gsum : Summable G := (series 0).summable.norm
  have major (N : ℕ) (t : ℝ) : ‖polynomial N a t‖ ≤ ∑' n, G n := by
    rw [eq]
    apply (norm_sum_le _ _).trans
    have same (n : ℕ) : ‖LSeries.term b (s t) n‖ = G n := by simp only [G,LSeries.norm_term_eq,re]
    simp_rw [same]
    exact Gsum.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  have cont (N : ℕ) : Continuous (polynomial N a) := by unfold polynomial wave; fun_prop
  have limit : Tendsto (fun N => ∫ t in H..V, ‖polynomial N a t‖^2) atTop
      (𝓝 (∫ t in H..V, ‖remainderK X (s t)‖^2)) := by
    simp only [intervalIntegral.integral_of_le hv]
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall fun N => ((cont N).norm.pow 2).aestronglyMeasurable
    · refine ⟨(∑' n,G n)^2,Eventually.of_forall fun N => Eventually.of_forall fun t => ?_⟩
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (major N t) 2
    · exact Eventually.of_forall fun t => (conv t).norm.pow 2
  simpa only [K,A,Nat.cast_add_one] using le_of_tendsto_of_tendsto' limit tendsto_const_nhds finite

/-- The detector of stage ② uses exactly the same cutoff. -/
theorem detector_eq_one_sub_sq (X : ℕ) (s : ℂ) :
    detector (mollifier X) s = 1 - (remainderK X s)^2 := by
  unfold detector remainderK
  ring

/-- Both endpoint estimates on the displaced height interval of the rectangle. -/
theorem rectangle_means (δ : ℝ) (hδ : 0<δ) : ∃ C₁ C₂ : ℝ, 0<C₁ ∧ 0<C₂ ∧
    ∀ (X : ℕ), 2≤X+1 → ∀ (T e : ℝ), 0≤T →
    (∫ t in e..T+e, ‖mollifier X ((1/2:ℝ)+t*I)‖^2) ≤
      C₁*(T+(X+1))*Real.log (X+1) ∧
    (∫ t in e..T+e, ‖remainderK X ((1+δ/Real.log (X+1):ℝ)+t*I)‖^2) ≤
      C₂*(1+T/(X+1))*(Real.log (X+1))^2 := by
  obtain ⟨B,hB,hM⟩ := mollifier_mean
  obtain ⟨D,hD,hf⟩ := remainder_mean_sharp
  let L := Real.log 2
  have hL : 0<L := Real.log_pos (by norm_num)
  refine ⟨(1+B)*(1/L+1),D*(1/L+1/(2*δ))*(1/L+1),by positivity,by positivity,?_⟩
  intro X hx T e hT
  let K := (X:ℝ)+1
  let l := Real.log K
  have hK : (2:ℝ)≤K := by dsimp [K]; exact_mod_cast hx
  have hLl : L≤l := Real.log_le_log (by norm_num) hK
  have hl := hL.trans_le hLl
  have h1 : 1≤l/L := (one_le_div hL).mpr hLl
  have hlog : 1+l ≤ (1/L+1)*l := by rw [add_mul,one_mul,one_div,← div_eq_inv_mul]; linarith
  have hlog' : 1+1/(2*(δ/l)) ≤ (1/L+1/(2*δ))*l := by
    rw [show 1/(2*(δ/l)) = l/(2*δ) by field_simp,add_mul,one_div,← div_eq_inv_mul]
    linarith [show 1/(2*δ)*l = l/(2*δ) by ring]
  have hM' := hM X e (T+e) (by linarith)
  have hf' := hf X (δ/l) e (T+e) (div_pos hδ hl) (by linarith)
  rw [add_sub_cancel_right] at hM' hf'
  constructor
  · apply hM'.trans
    change (T+B*K)*(1+l) ≤ (1+B)*(1/L+1)*(T+K)*l
    calc
      _ ≤ ((1+B)*(T+K))*((1/L+1)*l) := by
        apply mul_le_mul _ hlog (by positivity) (by positivity)
        nlinarith [mul_nonneg hB.le hT]
      _ = _ := by ring
  · apply hf'.trans
    change D*(1+T/K)*(1+1/(2*(δ/l)))*(1+l) ≤ _
    calc
      _ ≤ D*(1+T/K)*((1/L+1/(2*δ))*l)*((1/L+1)*l) := by gcongr
      _ = _ := by dsimp [K,l]; ring
end Ingham
