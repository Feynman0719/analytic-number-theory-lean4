import LerchBounds

open Complex HurwitzZeta Filter Set Topology
namespace ChowlaSelberg
noncomputable section

private theorem powD {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (x:ℂ)^(-z)) (-((x:ℂ)^(-s))*Real.log x) s := by
  apply ((hasDerivAt_id s).neg.const_cpow (c := (x:ℂ)) (.inl (by exact_mod_cast hx.ne'))).congr_deriv
  rw [Complex.ofReal_log hx.le]; simp

def logTerm (a : ℝ) (k : ℕ) :=
  -Real.log ((k:ℝ)+1+a) + Real.log ((k:ℝ)+1) +
    a*(Real.log (((k:ℝ)+1)+1)-Real.log ((k:ℝ)+1))

private theorem termD {a : ℝ} (ha : 0 < a) (k : ℕ) (s : ℂ) :
    DifferentiableAt ℂ (term a k) s :=
  ((powD (x := (k:ℝ)+1+a) (by positivity) s).differentiableAt.sub
    (powD (x := (k:ℝ)+1) (by positivity) s).differentiableAt).sub
    (((powD (x := (k:ℝ)+1+1) (by positivity) s).differentiableAt.sub
      (powD (x := (k:ℝ)+1) (by positivity) s).differentiableAt).const_mul (a:ℂ))

private theorem term_deriv_zero {a : ℝ} (ha : 0 < a) (k : ℕ) :
    deriv (term a k) 0 = (logTerm a k:ℂ) := by
  have h := ((powD (x := (k:ℝ)+1+a) (by positivity) 0).sub
    (powD (x := (k:ℝ)+1) (by positivity) 0)).sub
    (((powD (x := (k:ℝ)+1+1) (by positivity) 0).sub
      (powD (x := (k:ℝ)+1) (by positivity) 0)).const_mul (a:ℂ))
  calc
    _ = _ := h.deriv
    _ = _ := by simp [logTerm]; ring

private theorem partial_sum (a : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, logTerm a k =
      Real.BohrMollerup.logGammaSeq a n + Real.log a +
      a*(Real.log ((n:ℝ)+1)-Real.log n) := by
  induction n with
  | zero => simp [Real.BohrMollerup.logGammaSeq]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [Real.BohrMollerup.logGammaSeq, Finset.sum_range_succ (n := n+1),
      Nat.factorial_succ, Nat.cast_mul,Nat.cast_succ,logTerm]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [add_comm a ((n:ℝ)+1)]; ring

private theorem on_right {a : ℝ} (ha : a ∈ Ioc 0 1) {s : ℂ} (hs : 1 < s.re) :
    hurwitzZeta a s - hurwitzZeta 0 s = (a:ℂ)^(-s) - a + ∑' k, term a k s := by
  have H (b : ℝ) (hb : b ∈ Icc 0 1) : HasSum (fun n : ℕ ↦ ((n:ℂ)+b)^(-s))
      (hurwitzZeta b s) := by
    simpa only [cpow_neg,one_div] using hasSum_hurwitzZeta_of_one_lt_re hb hs
  have hA := (hasSum_nat_add_iff' 1).mpr (H a ⟨ha.1.le,ha.2⟩)
  have hB := H 1 ⟨zero_le_one,le_rfl⟩
  have hC := (hasSum_nat_add_iff' 1).mpr hB
  have h := (hA.sub hB).sub ((hC.sub hB).mul_left (a:ℂ))
  have hv : (↑(1:ℝ) : UnitAddCircle) = 0 := by exact AddCircle.coe_period (1:ℝ)
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_add,ofReal_one,one_cpow,hv] at h
  have he : HasSum (fun k ↦ term a k s) _ := h.congr_fun (by intro k; simp [term])
  rw [he.tsum_eq]; ring

theorem lerch_formula {a : ℝ} (ha : a ∈ Ioc 0 1) :
    deriv (hurwitzZeta a) 0 = (Real.log (Real.Gamma a) - Real.log (2*Real.pi)/2 : ℝ) := by
  let S (s : ℂ) := ∑' k, term a k s
  have hdiff (k : ℕ) : DifferentiableOn ℂ (term a k) window :=
    fun s _ ↦ (termD ha.1 k s).differentiableWithinAt
  have hb := fun k (s : ℂ) (hs : s ∈ window) ↦ term_bound ⟨ha.1.le,ha.2⟩ k hs
  have hS : DifferentiableOn ℂ S window :=
    Complex.differentiableOn_tsum_of_summable_norm bound_summable hdiff Metric.isOpen_ball hb
  have hz : (0:ℂ) ∈ window := by norm_num [window,Metric.mem_ball,dist_eq_norm]
  have h₂ : (2:ℂ) ∈ window := by norm_num [window,Metric.mem_ball,dist_eq_norm]
  have eq : EqOn (fun s ↦ hurwitzZeta a s - hurwitzZeta 0 s)
      (fun s ↦ (a:ℂ)^(-s) - a + S s) window := by
    have hright : DifferentiableOn ℂ (fun s ↦ (a:ℂ)^(-s) - a + S s) window :=
      fun x hx ↦ (((powD ha.1 x).sub_const (a:ℂ)).differentiableAt.differentiableWithinAt.add (hS x hx))
    refine ((differentiable_hurwitzZeta_sub_hurwitzZeta a 0).differentiableOn.analyticOnNhd
      Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq (hright.analyticOnNhd Metric.isOpen_ball) (convex_ball ..).isPreconnected h₂ ?_
    · filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) Complex.continuous_re).mem_nhds
        (by norm_num : 1 < (2:ℂ).re)] with s hs
      exact on_right ha hs
  have hd := (Complex.hasSum_deriv_of_summable_norm bound_summable hdiff Metric.isOpen_ball hb hz).tendsto_sum_nat
  simp_rw [term_deriv_zero ha.1,← Complex.ofReal_sum,partial_sum] at hd
  have hlim := ((Real.BohrMollerup.tendsto_log_gamma ha.1).add_const (Real.log a)).add
    (Real.tendsto_log_nat_add_one_sub_log.const_mul a)
  have hder : deriv S 0 = ((Real.log (Real.Gamma a)+Real.log a:ℝ):ℂ) :=
    tendsto_nhds_unique hd (by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hlim)
  have h := Filter.EventuallyEq.deriv_eq (eq.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz))
  have hR : deriv (fun s : ℂ ↦ (a:ℂ)^(-s)-a+S s) 0 = _ := (((powD ha.1 0).sub_const (a:ℂ)).add (hS.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
  rw [deriv_fun_sub (differentiableAt_hurwitzZeta _ (by norm_num))
      (differentiableAt_hurwitzZeta _ (by norm_num)),hurwitzZeta_zero,deriv_riemannZeta_zero,
      hR,
      hder] at h
  push_cast
  simp only [neg_zero,cpow_zero,neg_one_mul,ofReal_add] at h
  have hl := Complex.ofReal_log (by positivity : 0 ≤ 2*Real.pi)
  push_cast at hl
  rw [← hl] at h
  linear_combination h
end
end ChowlaSelberg
