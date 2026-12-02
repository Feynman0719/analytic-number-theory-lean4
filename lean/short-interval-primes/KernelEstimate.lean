import EndpointWindow
open Real Salt.MR ArithmeticFunction
noncomputable section
namespace ShortPrimes

def endpointNorm (u c U : ℝ) (n : ℕ) : ℝ :=
  ‖scale*cutoffTerm u n - (vonMangoldt n:ℂ)*perronContour (u/n) c U‖

theorem endpoint_kernel {u c U : ℝ} (hu : 0<u) (hc : 0<c) (hU : 0<U)
    {n : ℕ} (hn : 0<n) (gap : 1≤|(n:ℝ)-u|) :
    endpointNorm u c U n ≤ vonMangoldt n * (2*((u/n)^c/(U*|log (u/n)|))) := by
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have ne : (n:ℝ)≠u := by intro e; rw [e,sub_self,abs_zero] at gap; linarith
  have ne' : u/n≠1 := by intro e; exact ne (by have := (div_eq_iff np.ne').mp e; linarith)
  have eq : n ∈ Finset.Ioc 0 ⌊u⌋₊ ↔ 1<u/n := by
    rw [Finset.mem_Ioc,Nat.le_floor_iff hu.le,lt_div_iff₀ np,one_mul]
    exact ⟨fun h => lt_of_le_of_ne h.2 ne,fun h => ⟨hn,h.le⟩⟩
  have H := perron_trunc (div_pos hu np) ne' hc hU
  unfold endpointNorm cutoffTerm
  simp only [eq]
  rw [norm_sub_rev]
  by_cases h : 1<u/n
  · simp only [h,ite_true,mul_one] at H ⊢
    rw [mul_comm scale,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_mul_of_nonneg_left H vonMangoldt_nonneg
  · simp only [h,ite_false,mul_zero,sub_zero] at H ⊢
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_mul_of_nonneg_left H vonMangoldt_nonneg

theorem log_distance {u v : ℝ} (hu : 0<u) (hv : 0<v) (hv' : v≤2*u) :
    |v-u| ≤ (2*u)*|log (u/v)| := by
  have up {a b : ℝ} (ha : 0<a) (hb : 0<b) : b-a≤b*(log b-log a) := by
    have H := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at H
    have := (le_div_iff₀ hb).mp (show log a-log b+1≤a/b by linarith)
    linarith
  rw [log_div hu.ne' hv.ne']
  by_cases h : v≤u
  · rw [abs_of_nonpos (by linarith),abs_of_nonneg (sub_nonneg.mpr (log_le_log hv h))]
    nlinarith [up hv hu,mul_nonneg hu.le (sub_nonneg.mpr (log_le_log hv h))]
  · have H := log_le_log hu (le_of_not_ge h)
    rw [abs_of_nonneg (by linarith),abs_of_nonpos (by linarith)]
    nlinarith [up hu hv,mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr H)]

theorem outside_log {u v : ℝ} (hu : 0<u) (hv : 0<v) (h : ¬(u/2≤v ∧ v≤2*u)) :
    Real.log 2 ≤ |log (u/v)| := by
  by_cases a : u/2≤v
  · have b : 2*u<v := lt_of_not_ge (fun H => h ⟨a,H⟩)
    have H := log_le_log (by norm_num : (0:ℝ)<2) ((le_div_iff₀ hu).mpr b.le)
    rw [log_div hv.ne' hu.ne'] at H
    rw [log_div hu.ne' hv.ne']
    exact H.trans (by linarith [neg_le_abs (log u-log v)])
  · exact (log_le_log (by norm_num : (0:ℝ)<2) ((le_div_iff₀ hv).mpr (by linarith))).trans (le_abs_self _)

theorem upper_power {x u : ℝ} (hx : 2≤x) (hu : x≤u) (ub : u≤2*x) :
    u^(1+1/log x) ≤ (2*exp 2)*x := by
  have xp : 0<x := by linarith
  have up : 0<u := by linarith
  have lp := log_pos (by linarith : 1<x)
  have H := log_le_log up ub
  rw [log_mul (by norm_num) xp.ne'] at H
  have L := log_le_log (by norm_num : (0:ℝ)<2) hx
  rw [Real.rpow_add up,Real.rpow_one,Real.rpow_def_of_pos up]
  have b : log u*(1/log x)≤2 := by field_simp [lp]; linarith
  calc _ ≤ (2*x)*exp 2 := mul_le_mul ub (exp_le_exp.mpr b) (exp_pos _).le (by positivity)
       _ = _ := by ring

end ShortPrimes
