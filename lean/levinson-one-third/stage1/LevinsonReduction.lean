import AuxiliaryCount
import BoundaryLogs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
noncomputable section
open Complex Filter MeasureTheory
open scoped Topology
namespace Levinson

def sigma (X R : ℝ) := 1/2 - R/Real.log X
def mollifier (X R θ : ℝ) (P : Polynomial ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X^θ⌋₊, (ArithmeticFunction.moebius n : ℂ) *
    ((P.eval (Real.log (X^θ/n) / Real.log (X^θ)) : ℝ) : ℂ) /
      (n : ℂ)^(s+1/2-(sigma X R : ℂ))

def blockMean (f : ℝ → ℂ → ℂ) (X R θ : ℝ) (P : Polynomial ℝ) : ℝ :=
  (∫ t in X..2*X, ‖f (Real.log X) (sigma X R + t*I) *
    mollifier X R θ P (sigma X R + t*I)‖^2) / X

structure BlockMoments (R θ : ℝ) (P : Polynomial ℝ) (c : ℝ) : Prop where
  main : Tendsto (fun X ↦ blockMean V X R θ P) atTop (𝓝 c)
  bounded : ∃ B : ℝ, ∀ᶠ X in atTop,
    blockMean (fun _ ↦ riemannZeta) X R θ P ≤ B

/-- Telescoping from each real endpoint, keeping the bounded initial interval explicit. -/
theorem telescope_blocks {k A : ℝ} (hk : 0 ≤ k) (hA : 0 < A)
    (h : ∀ X ≥ A, k*((N (2*X):ℝ)-N X) ≤ (N₀ (2*X):ℝ)-N₀ X)
    {T : ℝ} (hT : A ≤ T) :
    k * (N T : ℝ) - k * N (2*A) ≤ N₀ T := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div hA).mpr hT) (by norm_num : (1:ℝ)<2)
  let Y := T / 2^n
  have hnpos : (0:ℝ) < 2^n := by positivity
  have hY : A ≤ Y := (le_div_iff₀ hnpos).mpr (by
    have h' := (le_div_iff₀ hA).mp hn
    linarith)
  have hu : Y ≤ 2*A := (div_le_iff₀ hnpos).mpr (by
    have h' := (div_lt_iff₀ hA).mp hn'
    rw [pow_succ] at h'
    linarith)
  have step (j : ℕ) : k*(N (2^j*Y):ℝ)- k*N (2*A) ≤ N₀ (2^j*Y) := by
    induction j with
    | zero =>
      simp only [pow_zero,one_mul]
      have bound := mul_le_mul_of_nonneg_left (show (N Y : ℝ) ≤ N (2*A) by exact_mod_cast N_mono hu) hk
      linarith [Nat.cast_nonneg (α := ℝ) (N₀ Y)]
    | succ j ih =>
      have jy : A ≤ 2^j*Y := hY.trans (le_mul_of_one_le_left (hA.le.trans hY)
        (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 2^j))
      have add := h _ jy
      rw [pow_succ', mul_assoc]
      linarith
  have eqY : 2^n*Y = T := by dsimp [Y]; field_simp
  simpa only [eqY] using step n

/-- Every strict lower bound for the eventual block proportions passes to the cumulative liminf. -/
theorem liminf_from_blocks {k : ℝ}
    (hblock : ∀ a : ℝ, 0 < a → a < k → ∀ᶠ X : ℝ in atTop,
       a*((N (2*X):ℝ)-N X) ≤ (N₀ (2*X):ℝ)-N₀ X) :
    k ≤ liminf (fun T : ℝ ↦ (N₀ T:ℝ)/N T) atTop := by
  have upper : IsBoundedUnder (· ≤ ·) atTop (fun T : ℝ ↦ (N₀ T:ℝ)/N T) := by
    refine ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun T ↦ ?_)⟩
    change (N₀ T:ℝ)/N T ≤ 1
    by_cases hn : N T = 0
    · simp [hn]
    · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr (by exact_mod_cast N₀_le T)
  apply le_of_forall_lt_imp_le_of_dense
  intro a hak
  by_cases ha : 0 < a
  · obtain ⟨b,hab,hbk⟩ := exists_between hak
    obtain ⟨A,hA⟩ := eventually_atTop.1 (hblock b (ha.trans hab) hbk)
    let B := max A 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right ..)
    apply le_liminf_of_le upper.isCoboundedUnder_ge
    filter_upwards [eventually_ge_atTop B, N_atTop.eventually_gt_atTop (b*N (2*B)/(b-a)),
      N_atTop.eventually_gt_atTop 0] with T hT hm hp
    apply (le_div_iff₀ hp).mpr
    have hn := (div_lt_iff₀ (sub_pos.mpr hab)).mp hm
    have bound := telescope_blocks (ha.trans hab).le hB (fun X hX ↦ hA X ((le_max_left ..).trans hX)) hT
    linarith [bound]
  · apply le_liminf_of_le upper.isCoboundedUnder_ge
    exact Eventually.of_forall fun T ↦ (le_of_not_gt ha).trans (by positivity)

theorem mollifier_analytic (X R θ : ℝ) (P : Polynomial ℝ) (s : ℂ) :
    AnalyticAt ℂ (mollifier X R θ P) s := by
  unfold mollifier
  apply Finset.analyticAt_fun_sum
  intro n hn
  have h : (n:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp hn).1; omega)).ne'
  have den : Differentiable ℂ (fun z : ℂ ↦ (n:ℂ)^(z+1/2-(sigma X R:ℂ))) :=
    (by fun_prop : Differentiable ℂ (fun z : ℂ ↦ z+1/2-(sigma X R:ℂ))).const_cpow (Or.inl h)
  exact analyticAt_const.div (den.analyticAt s) (by simp [cpow_eq_zero_iff,h])

private theorem block_analytic {s : ℂ} (hs : 0 < s.re) (h₁ : s ≠ 1) {L : ℝ} (hL : L ≠ 0) :
    AnalyticAt ℂ (G L) s ∧ AnalyticAt ℂ (V L) s := by
  have hζ := analyticOn_riemannZeta s h₁
  have Hreg : AnalyticAt ℂ H s := by
    have hγ : AnalyticAt ℂ Gammaℝ s := by
      have z := differentiable_Gammaℝ_inv.analyticAt s
      simpa only [Pi.inv_def,inv_inv] using z.inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
    exact (((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hγ).div
      analyticAt_const (by norm_num : (2:ℂ)≠0))
  have h0 : s ≠ 0 := by intro e; simp [e] at hs
  have hn : H s ≠ 0 := by unfold H; exact div_ne_zero (mul_ne_zero
    (mul_ne_zero h0 (sub_ne_zero.mpr h₁)) (Gammaℝ_ne_zero_of_re_pos hs)) (by norm_num)
  have hl := Complex.ofReal_ne_zero.mpr hL
  exact ⟨(hζ.div analyticAt_const (by norm_num : (2:ℂ) ≠ 0)).add
    ((xi_smooth.analyticAt s).deriv.div (analyticAt_const.mul Hreg) (mul_ne_zero hl hn)),
    hζ.add (hζ.deriv.div analyticAt_const hl)⟩

private theorem square_error {g v z : ℂ} {d : ℝ} (hd : 0 ≤ d) (he : ‖g-v‖ ≤ d*‖z‖) :
    |‖g‖^2-‖v‖^2| ≤ d*(‖v‖^2+(1+d)*‖z‖^2) := by
  have hdiff := (abs_norm_sub_norm_le g v).trans he
  have hplus := (abs_le.mp hdiff).2
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg g) (norm_nonneg v))]
  rw [mul_comm (‖g‖+‖v‖)]
  calc
    _ ≤ d*‖z‖*(2*‖v‖ + d*‖z‖) := mul_le_mul hdiff (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg hd (sq_nonneg (‖v‖-‖z‖))]

/-- Difference of the two normalized moments, with an explicit uniform
coefficient multiplying the bounded auxiliary zeta moment. -/
theorem blockMean_error (R θ : ℝ) (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |blockMean G X R θ P - blockMean V X R θ P| ≤
        (C/Real.log X)*(blockMean V X R θ P +
          (1+C/Real.log X)*blockMean (fun _ ↦ riemannZeta) X R θ P) := by
  obtain ⟨C,hC,hbound⟩ := H_block (b := 1) le_rfl
  refine ⟨C,hC,?_⟩
  have hs : Tendsto (fun X ↦ sigma X R) atTop (𝓝 (1/2 : ℝ)) := by
    simpa [sigma] using (tendsto_const_nhds (x := (1/2:ℝ))).sub
      ((tendsto_const_nhds (x := R)).div_atTop Real.tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop (2:ℝ), hs.eventually (Ioo_mem_nhds
    (by norm_num : (1/4:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1))] with X hX hσ
  let L := Real.log X
  have hL : 0 < L := Real.log_pos (by linarith)
  let d := C/L
  have hd : 0 ≤ d := (div_pos hC hL).le
  let s := fun t : ℝ ↦ (sigma X R:ℂ) + t*I
  let ψ := mollifier X R θ P
  let val := fun (f : ℂ → ℂ) t ↦ ‖f (s t) * ψ (s t)‖^2
  have reg {t : ℝ} (ht : t ∈ Set.Icc X (2*X)) : 0 < (s t).re ∧ s t ≠ 1 := by
    simp only [s,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,
      Complex.ofReal_im,zero_mul,sub_self,add_zero]
    refine ⟨lt_trans (by norm_num : (0:ℝ)<1/4) hσ.1,fun e ↦ ?_⟩
    have eq := congrArg Complex.im e
    simp at eq
    linarith [ht.1]
  have cont {f : ℂ → ℂ} (hf : ∀ t ∈ Set.Icc X (2*X), AnalyticAt ℂ f (s t)) :
      IntervalIntegrable (val f) volume X (2*X) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by linarith : X ≤ 2*X)
    intro t ht
    apply ContinuousAt.continuousWithinAt
    exact (((hf _ ht).mul (mollifier_analytic X R θ P _)).continuousAt.comp
      (by dsimp only [s]; fun_prop : ContinuousAt s t)).norm.pow 2
  have ig := cont (f := G L) (fun _ ht ↦ (block_analytic (reg ht).1 (reg ht).2 hL.ne').1)
  have iv := cont (f := V L) (fun _ ht ↦ (block_analytic (reg ht).1 (reg ht).2 hL.ne').2)
  have iz := cont (f := riemannZeta) (fun _ ht ↦ analyticOn_riemannZeta _ (reg ht).2)
  have pt (t : ℝ) (ht : t ∈ Set.Icc X (2*X)) :
      |val (G L) t - val (V L) t| ≤ d*(val (V L) t+(1+d)*val riemannZeta t) := by
    apply square_error hd
    rw [← sub_mul, G_sub_V (reg ht).1 (reg ht).2 hL.ne']
    have bd := hbound hX (s := s t) (by simpa [s] using hσ.1.le)
      (by simpa [s] using hσ.2.le) (by simpa [s] using ht.1) (by simpa [s] using ht.2)
    simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,d]
    calc
      _ ≤ (C*‖riemannZeta (s t)‖/L)*‖ψ (s t)‖ := by gcongr
      _ = _ := by ring
  have le := intervalIntegral.integral_mono_on (by linarith : X ≤ 2*X) (ig.sub iv).abs
    ((iv.add (iz.const_mul (1+d))).const_mul d) pt
  have total := (intervalIntegral.abs_integral_le_integral_abs (f := fun t ↦ val (G L) t-val (V L) t)
    (by linarith : X ≤ 2*X)).trans le
  rw [intervalIntegral.integral_sub ig iv, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add iv (iz.const_mul _), intervalIntegral.integral_const_mul] at total
  change |(∫ t in X..2*X, val (G L) t)/X - (∫ t in X..2*X, val (V L) t)/X| ≤
    d*((∫ t in X..2*X, val (V L) t)/X+(1+d)*((∫ t in X..2*X, val riemannZeta t)/X))
  rw [← sub_div,abs_div,abs_of_pos (by linarith : 0<X)]
  convert div_le_div_of_nonneg_right total (by linarith : 0≤X) using 1
  ring

theorem BlockMoments.auxiliary {R θ c : ℝ} {P : Polynomial ℝ} (h : BlockMoments R θ P c) :
    Tendsto (fun X ↦ blockMean G X R θ P) atTop (𝓝 c) := by
  obtain ⟨C,hC,herr⟩ := blockMean_error R θ P
  obtain ⟨B,hB⟩ := h.bounded
  let d := fun X ↦ C/Real.log X
  have hd : Tendsto d atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlim : Tendsto (fun X ↦ d X * (blockMean V X R θ P + (1+d X)*B)) atTop (𝓝 0) := by
    simpa using hd.mul (h.main.add ((tendsto_const_nhds.add hd).mul_const B))
  have small : Tendsto (fun X ↦ blockMean G X R θ P - blockMean V X R θ P) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [hB,herr,eventually_gt_atTop (1:ℝ)] with X hb he hx
    have pos : 0 ≤ d X := (div_pos hC (Real.log_pos hx)).le
    exact he.trans (by dsimp only [d] at *; gcongr)
  simpa using small.add h.main
private def weight (X R θ : ℝ) (n : ℕ) : ℂ :=
  if n ∈ Finset.Icc 1 ⌊X^θ⌋₊ then (Real.log (X^θ/n) / Real.log (X^θ) : ℝ) /
    (n:ℂ)^((R/Real.log X:ℝ):ℂ) else 0

private theorem weight_norm {X R θ : ℝ} (hX : 1 < X) (hR : 0 ≤ R) (hθ : 0 < θ)
    (n : ℕ) : ‖weight X R θ n‖ ≤ 1 := by
  unfold weight
  split_ifs with hn
  · obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
    have positive : 0 < X^θ := Real.rpow_pos_of_pos (by linarith) θ
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn₁
    have npos : 0 < (n:ℝ) := by linarith
    have upper : (n:ℝ) ≤ X^θ := (Nat.le_floor_iff positive.le).mp hn₂
    have hm : 1 < X^θ := Real.one_lt_rpow hX hθ
    have l₁ : 0 ≤ Real.log (X^θ/n) := Real.log_nonneg ((one_le_div npos).mpr upper)
    have l₂ : Real.log (X^θ/n) ≤ Real.log (X^θ) := Real.log_le_log (div_pos positive npos)
      (div_le_self positive.le hn')
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg l₁ (Real.log_pos hm).le),
      Complex.norm_natCast_cpow_of_pos (by omega : 0<n), Complex.ofReal_re]
    have den := Real.one_le_rpow hn' (div_nonneg hR (Real.log_pos hX).le)
    exact (div_le_self (div_nonneg l₁ (Real.log_pos hm).le) den).trans ((div_le_one (Real.log_pos hm)).mpr l₂)
  · simp

set_option maxHeartbeats 450000 in
private theorem weight_limit {R θ : ℝ} (hθ : 0 < θ) {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun X ↦ weight X R θ n) atTop (𝓝 1) := by
  have npos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have nC : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have M := tendsto_rpow_atTop hθ
  have hdiv := (tendsto_const_nhds (x := Real.log n)).div_atTop (Real.tendsto_log_atTop.comp M)
  have term : Tendsto (fun X : ℝ ↦ (Real.log (X^θ/n)/Real.log (X^θ):ℝ)) atTop (𝓝 1) := by
    apply (show Tendsto (fun X : ℝ ↦ 1-Real.log n / Real.log (X^θ)) atTop (𝓝 1) by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hdiv).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
    have hm := Real.one_lt_rpow hX hθ
    rw [Real.log_div (by linarith) npos.ne',sub_div,div_self (Real.log_pos hm).ne']
  have rlim : Tendsto (fun X : ℝ ↦ R/Real.log X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have clim : Tendsto (fun X : ℝ ↦ ((R/Real.log X:ℝ):ℂ)) atTop (𝓝 0) :=
    Complex.ofReal_zero ▸ Complex.continuous_ofReal.continuousAt.tendsto.comp rlim
  have powlim' : Tendsto (fun X : ℝ ↦ (n:ℂ)^((R/Real.log X:ℝ):ℂ)) atTop (𝓝 1) := by
    have h := (continuousAt_const_cpow (b := (0:ℂ)) nC).tendsto.comp clim
    simpa only [Complex.cpow_zero,Function.comp_def] using h
  have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp term).div powlim' one_ne_zero
  apply (show Tendsto (fun X : ℝ ↦ ((Real.log (X^θ/n)/Real.log (X^θ):ℝ):ℂ) /
    (n:ℂ)^((R/Real.log X:ℝ):ℂ)) atTop (𝓝 1) by simpa only [Function.comp_def, Pi.div_def,Complex.ofReal_one,div_one] using hh).congr'
  filter_upwards [M.eventually_ge_atTop (n:ℝ),eventually_gt_atTop (1:ℝ)] with X hm hX
  have hin : n ∈ Finset.Icc 1 ⌊X^θ⌋₊ := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn,
    (Nat.le_floor_iff (Real.rpow_nonneg (by linarith : 0 ≤ X) θ)).mpr hm⟩
  simp only [weight,hin,↓reduceIte]

private def muTerm (s : ℂ) (n : ℕ) := LSeries.term (fun k ↦ (ArithmeticFunction.moebius k:ℂ)) s n

private theorem mollifier_weight (X R θ : ℝ) (s : ℂ) :
    mollifier X R θ Polynomial.X s = ∑' n : ℕ, weight X R θ n * muTerm s n := by
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊X^θ⌋₊) (fun n hn ↦ by simp [weight,hn])]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  have ne : (n:ℂ) ≠ 0 := by exact_mod_cast hn'
  have he : s+1/2-(sigma X R:ℂ) = s+((R/Real.log X:ℝ):ℂ) := by
    unfold sigma; push_cast; ring
  simp only [weight,hn,↓reduceIte,muTerm,LSeries.term_of_ne_zero hn',Polynomial.eval_X,he,Complex.cpow_add _ _ ne]
  ring

/-- Absolute convergence at a fixed right edge gives a uniform majorant,
independent of the ordinate, tending to zero for the approved P(x)=x. -/
theorem mollifier_right {b R θ : ℝ} (hb : 1 < b) (hR : 0 ≤ R) (hθ : 0 < θ) :
    ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ X : ℝ in atTop, ∀ s : ℂ, s.re=b →
      ‖mollifier X R θ Polynomial.X s - LSeries (fun n ↦ (ArithmeticFunction.moebius n:ℂ)) s‖ ≤ E X := by
  let u := fun n ↦ ‖muTerm (b:ℂ) n‖
  let E := fun X ↦ ∑' n, ‖weight X R θ n-1‖ * u n
  have sum (s : ℂ) (hs : 1 < s.re) : Summable (muTerm s) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have su : Summable u := (sum _ (by simpa using hb)).norm
  have zero : Tendsto E atTop (𝓝 0) := by
    have HH := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun _ : ℕ ↦ (0:ℝ)) (su.mul_left 2)
      (f := fun X n ↦ ‖weight X R θ n-1‖*u n) (fun n ↦ ?_) ?_
    · simpa [E] using HH
    · by_cases hn : n = 0
      · subst n; simp [u,muTerm]
      · simpa using (((weight_limit (R := R) hθ hn).sub_const 1).norm.mul_const (u n))
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx n
      have hh : ‖weight X R θ n-1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [weight_norm hx hR hθ n])
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), u] using
        mul_le_mul_of_nonneg_right hh (norm_nonneg (muTerm (b:ℂ) n))
  refine ⟨E,zero,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx s hs
  have normEq (n : ℕ) : ‖muTerm s n‖ = u n := by simp [u,muTerm,LSeries.norm_term_eq,hs]
  have sm := sum s (hs ▸ hb)
  have weighted : Summable (fun n ↦ weight X R θ n * muTerm s n) :=
    sm.norm.of_norm_bounded fun n ↦ by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (weight_norm hx hR hθ n)
  change ‖mollifier X R θ Polynomial.X s - ∑' n, muTerm s n‖ ≤ _
  rw [mollifier_weight,← Summable.tsum_sub weighted sm]
  exact (norm_tsum_le_tsum_norm (weighted.sub sm).norm).trans_eq (tsum_congr fun n ↦ by
    change ‖weight X R θ n * muTerm s n - muTerm s n‖ = _
    rw [← sub_one_mul, norm_mul,normEq])
/-- On the fixed right edge b=3/2 the actual mollified auxiliary tends
uniformly to one throughout the dyadic block. -/
theorem right_edge {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ) :
    ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ X : ℝ in atTop, ∀ s : ℂ,
      s.re = 3/2 → X ≤ s.im → s.im ≤ 2*X →
      ‖G (Real.log X) s * mollifier X R θ Polynomial.X s - 1‖ ≤ E X := by
  obtain ⟨D,hD,herr⟩ := mollifier_right (b := 3/2) (by norm_num) hR hθ
  obtain ⟨A,hA,bnd⟩ := H_block (b := 3/2) (by norm_num)
  obtain ⟨B,hB,hζ⟩ := ShortPrimes.right_log_bound
  let b : ℂ := 3/2
  let J := ∑' n, ‖LSeries.term (1:ℕ → ℂ) b n‖
  have hJ : 0 ≤ J := tsum_nonneg fun _ ↦ norm_nonneg _
  let E := fun X ↦ J*D X + ((A+B)/Real.log X)*(1+J*D X)
  refine ⟨E,?_,?_⟩
  · have hd := hD.const_mul J
    have hl : Tendsto (fun X : ℝ ↦ (A+B)/Real.log X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa [E] using hd.add (hl.mul (tendsto_const_nhds.add hd))
  filter_upwards [herr,eventually_ge_atTop (2:ℝ)] with X he hX
  intro s hr ht hv
  have hs : 1 < s.re := by rw [hr]; norm_num
  have hn := riemannZeta_ne_zero_of_one_le_re hs.le
  have hs' : s ≠ 1 := fun e ↦ by simp [e] at hs
  let L := Real.log X
  let ψ := mollifier X R θ Polynomial.X s
  have hL : 0 < L := Real.log_pos (by linarith)
  have zbound : ‖riemannZeta s‖ ≤ J := by
    rw [← LSeries_one_eq_riemannZeta hs]
    have sm : Summable (LSeries.term 1 s) := LSeriesSummable_one_iff.mpr hs
    exact (norm_tsum_le_tsum_norm sm.norm).trans_eq
      (tsum_congr fun n ↦ by simp [LSeries.norm_term_eq,b,hr])
  have inv := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at inv
  have prod : ‖riemannZeta s*ψ-1‖ ≤ J*D X := by
    rw [← inv,← mul_sub,norm_mul]
    exact mul_le_mul zbound (he s hr) (by positivity) hJ
  have zn : ‖riemannZeta s*ψ‖ ≤ 1+J*D X := by
    have h := norm_add_le (riemannZeta s*ψ-1) 1
    rw [sub_add_cancel,norm_one] at h
    linarith
  let w := (deriv H s/H s - (L:ℂ)/2 + logDeriv riemannZeta s)/(L:ℂ)
  have wbound : ‖w‖ ≤ (A+B)/L := by
    rw [show ‖w‖ = ‖deriv H s/H s - (L:ℂ)/2 + logDeriv riemannZeta s‖ / L by
      simp only [w,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]]
    apply div_le_div_of_nonneg_right _ hL.le
    exact (norm_add_le ..).trans (add_le_add (bnd hX (by rw [hr]; norm_num) hr.le ht hv) (hζ _ hr))
  have difference := G_sub_V (s := s) (by linarith) hs' hL.ne'
  have id : G L s * ψ - 1 = (riemannZeta s*ψ-1)+w*(riemannZeta s*ψ) := by
    rw [sub_eq_iff_eq_add.mp difference]
    dsimp only [w,V,logDeriv_apply]
    field_simp [hn,Complex.ofReal_ne_zero.mpr hL.ne']
    ring
  change ‖G L s*ψ-1‖ ≤ _
  rw [id]
  exact (norm_add_le ..).trans (add_le_add prod (by
    rw [norm_mul]
    exact mul_le_mul wbound zn (norm_nonneg _) (div_nonneg (by linarith) hL.le)))
/-- Uniform primitive bound for the right logarithmic edge, on every subinterval
of the same fixed dyadic block, including intervals with perturbed endpoints. -/
theorem right_log_integral {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ u v : ℝ, X ≤ u → u ≤ v → v ≤ 2*X →
      |∫ t in u..v, Real.log ‖G (Real.log X) ((3/2:ℂ)+t*I) *
        mollifier X R θ Polynomial.X ((3/2:ℂ)+t*I)‖| ≤ ε*(v-u) := by
  intro ε hε
  obtain ⟨E,hE,bd⟩ := right_edge hR hθ
  have logCont := Metric.continuousAt_iff.mp (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)) ε hε
  obtain ⟨δ,hδ,cl⟩ := logCont
  filter_upwards [bd,hE.eventually_lt_const hδ] with X hx he
  intro u v hu huv hv
  rw [← abs_of_nonneg (sub_nonneg.mpr huv), ← Real.norm_eq_abs (∫ t in u..v, _)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Set.uIoc_of_le huv] at ht
  let s := (3/2:ℂ)+t*I
  let y := G (Real.log X) s*mollifier X R θ Polynomial.X s
  have hh : ‖y-1‖ ≤ E X := hx s (by norm_num [s]) (by simp [s]; linarith [ht.1]) (by simp [s]; linarith [ht.2])
  have dis : dist ‖y‖ 1 < δ := by
    simpa only [Real.dist_eq, norm_one] using (abs_norm_sub_norm_le y 1).trans_lt (hh.trans_lt he)
  simpa only [Real.dist_eq,Real.log_one,sub_zero,Real.norm_eq_abs] using (cl dis).le
private theorem zeta_upper {s : ℂ} (hr : 1/40 ≤ s.re) (hi : 1 ≤ s.im) :
    ‖riemannZeta s‖ ≤ 42*(1+‖s‖)^2 := by
  have den : 1 ≤ ‖s-1‖ := hi.trans (by simpa using im_le_norm (s-1))
  have hn : s ≠ 1 := fun e ↦ by norm_num [e] at hi
  rw [riemannZeta_eq_inv_sub_mul hn,norm_mul,norm_inv]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ den)).trans (ShortPrimes.disc_zeta_growth hr)

private theorem zeta_deriv_upper {s : ℂ} (hr : 1/4 ≤ s.re) (hi : 2 ≤ s.im) :
    ‖deriv riemannZeta s‖ ≤ 336*(2+‖s‖)^2 := by
  have disk {w : ℂ} (hw : w ∈ Metric.closedBall s (1/8)) : 1/40 ≤ w.re ∧ 1 ≤ w.im ∧ ‖w‖ ≤ ‖s‖+1 := by
    rw [Metric.mem_closedBall,dist_eq_norm] at hw
    have a := (abs_le.mp ((abs_re_le_norm (w-s)).trans hw)).1
    have b := (abs_le.mp ((abs_im_le_norm (w-s)).trans hw)).1
    have c := norm_add_le (w-s) s
    rw [sub_add_cancel] at c
    simp only [Complex.sub_re] at a
    simp only [Complex.sub_im] at b
    exact ⟨by linarith,by linarith,by linarith⟩
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s) (R := 1/8)
    (f := riemannZeta) (C := 42*(2+‖s‖)^2) (by norm_num) (by
      apply DifferentiableOn.diffContOnCl
      intro w hw
      have d := disk (Metric.closure_ball_subset_closedBall hw)
      exact (differentiableAt_riemannZeta (fun e ↦ by rw [e,Complex.one_im] at d; linarith [d.2.1])).differentiableWithinAt)
    (fun w hw ↦ by
      have d := disk (Metric.sphere_subset_closedBall hw)
      exact (zeta_upper d.1 d.2.1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith [d.2.2]) 2) (by norm_num)))
  linarith

/-- Polynomial growth on a fixed strip around the horizontal Jensen discs.
It holds for the actual mollifier of length floor(X^θ). -/
theorem horizontal_growth {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ s : ℂ,
      1/4 ≤ s.re → s.re ≤ 3 → X/2 ≤ s.im → s.im ≤ 3*X →
      ‖G (Real.log X) s‖ ≤ C*X^3 ∧
      ‖G (Real.log X) s*mollifier X R θ Polynomial.X s‖ ≤ C*X^4 := by
  obtain ⟨K,hK,bnd⟩ := H_block (b := 3) (by norm_num)
  let C := 2100*(K+10)+20000
  refine ⟨C,by dsimp only [C]; linarith,?_⟩
  filter_upwards [eventually_ge_atTop (5:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hX log₁
  intro s hr hr₃ ht ht₃
  have xp : 0 < X := by linarith
  have hi : 2 ≤ s.im := by linarith
  have hp : 0 < s.re := by linarith
  have hne : s ≠ 1 := fun e ↦ by norm_num [e] at hi
  have size := norm_le_abs_re_add_abs_im s
  rw [abs_of_pos hp,abs_of_nonneg (by linarith : 0 ≤ s.im)] at size
  have zeta : ‖riemannZeta s‖ ≤ 1050*X^2 := (zeta_upper (by linarith) (by linarith)).trans (by
    calc
      _ ≤ 42*(5*X)^2 := by gcongr; linarith
      _ = _ := by ring)
  have dzeta : ‖deriv riemannZeta s‖ ≤ 8400*X^2 := (zeta_deriv_upper hr hi).trans (by
    calc
      _ ≤ 336*(5*X)^2 := by gcongr; linarith
      _ = _ := by ring)
  let L := Real.log X
  have hL : 1 ≤ L := log₁
  have hL0 : 0 < L := by linarith
  have hlog := bnd (X := s.im) hi hr hr₃ le_rfl (by linarith)
  have lg : ‖((Real.log s.im:ℂ)/2 - (L:ℂ)/2)‖ ≤ 3*X := by
    have ls : 0 ≤ Real.log s.im := Real.log_nonneg (by linarith)
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ls,abs_of_nonneg hL0.le]
    linarith [Real.log_le_sub_one_of_pos xp,Real.log_le_sub_one_of_pos (by linarith : 0 < s.im),
      show L = Real.log X from rfl]
  have hlog' : ‖deriv H s/H s - (L:ℂ)/2‖ ≤ K+3*X := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hlog lg)
  have eq := sub_eq_iff_eq_add.mp (G_sub_V hp hne hL0.ne')
  have gg : ‖G L s‖ ≤ C*X^3 := by
    rw [eq,V]
    grw [norm_add_le,norm_add_le]
    simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL0]
    have bound := mul_le_mul hlog' zeta (norm_nonneg _) (by positivity : 0 ≤ K+3*X)
    have div₁ := div_le_self (by positivity : 0 ≤ ‖deriv H s/H s-(L:ℂ)/2‖*‖riemannZeta s‖) hL
    have div₂ := div_le_self (norm_nonneg (deriv riemannZeta s)) hL
    dsimp only [C]
    have x₁ : 0 ≤ X^3-X^2 := by nlinarith [mul_nonneg (sq_nonneg X) (by linarith : 0 ≤ X-1)]
    nlinarith [mul_nonneg hK.le x₁, mul_nonneg hK.le (sq_nonneg X)]
  refine ⟨gg,?_⟩
  have cm (n : ℕ) : ‖muTerm s n‖ ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn,muTerm]
    · have h₁ : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have m : ‖(ArithmeticFunction.moebius n:ℂ)‖ ≤ 1 := by rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      simp only [muTerm,LSeries.norm_term_eq,hn,↓reduceIte]
      exact (div_le_self (norm_nonneg _) (Real.one_le_rpow h₁ hp.le)).trans m
  have moll : ‖mollifier X R θ Polynomial.X s‖ ≤ X := by
    rw [mollifier_weight,tsum_eq_sum (s := Finset.Icc 1 ⌊X^θ⌋₊) (fun n hn ↦ by simp [weight,hn])]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _ ∈ Finset.Icc 1 ⌊X^θ⌋₊, (1:ℝ) := Finset.sum_le_sum fun n _ ↦ by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (weight_norm (by linarith) hR hθ n)).trans (cm n)
      _ ≤ X := by
        simp only [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul,mul_one,Nat.add_one_sub_one]
        have small := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) hθ₁
        exact (Nat.floor_le (Real.rpow_nonneg xp.le θ)).trans (by simpa using small)
  rw [norm_mul]
  exact (mul_le_mul gg moll (norm_nonneg _) (by dsimp [C]; positivity)).trans_eq (by ring)
/-- Assembly of the normalized block inequality, with exactly the dyadic
transfer needed for the open upper endpoint counting convention. -/
theorem proportion_from_block_inequality {R θ c : ℝ} {P : Polynomial ℝ}
    (hc : 0 < c) (mom : BlockMoments R θ P c)
    (counts : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      1-Real.log (blockMean V X R θ P)/R-ε ≤
      2*Real.pi*((N₀ (2*X):ℝ)-N₀ X)/(X*Real.log X)) :
    1-Real.log c/R ≤ liminf (fun T : ℝ ↦ (N₀ T:ℝ)/N T) atTop := by
  apply liminf_from_blocks
  intro a ha hak
  let δ := (1-Real.log c/R-a)/3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have main : Tendsto (fun X ↦ 1-Real.log (blockMean V X R θ P)/R) atTop (𝓝 (1-Real.log c/R)) :=
    tendsto_const_nhds.sub ((mom.main.log hc.ne').div_const R)
  have total := N_block_asymptotic.const_mul a
  rw [mul_one] at total
  have up : ∀ᶠ X : ℝ in atTop, a*(2*Real.pi*((N (2*X):ℝ)-N X)/(X*Real.log X)) < a+δ :=
    total.eventually_lt_const (by linarith)
  filter_upwards [counts δ hδ,main.eventually_const_lt (show a+2*δ < 1-Real.log c/R by
    dsimp only [δ]; linarith),up,eventually_gt_atTop (1:ℝ)] with X h₀ h₁ h₂ hX
  have hd : 0 < X*Real.log X := mul_pos (by linarith) (Real.log_pos hX)
  have cmp : a*(2*Real.pi*((N (2*X):ℝ)-N X)/(X*Real.log X)) ≤
      2*Real.pi*((N₀ (2*X):ℝ)-N₀ X)/(X*Real.log X) := by linarith
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right hd] at cmp
  apply le_of_mul_le_mul_left (a := 2*Real.pi) _ (by positivity)
  linarith
private theorem right_winding {g : ℂ → ℂ} {u v : ℝ} (huv : u ≤ v)
    (reg : ∀ t ∈ Set.Icc u v, AnalyticAt ℂ g ((3/2:ℂ)+t*I))
    (close : ∀ t ∈ Set.Icc u v, 0 < (g ((3/2:ℂ)+t*I) / riemannZeta ((3/2:ℂ)+t*I)).re) :
    ∀ {B : ℝ}, (∀ s : ℂ, s.re=3/2 → ‖logDeriv riemannZeta s‖ ≤ B) →
      |(VIntegral (logDeriv g) (3/2) u v).im| ≤ Real.pi+B*(v-u) := by
  intro B bound
  let p := fun t : ℝ ↦ (3/2:ℂ)+t*I
  let f := fun s : ℂ ↦ g s/riemannZeta s
  have re (t : ℝ) : (p t).re = 3/2 := by norm_num [p]
  have zne (t : ℝ) : riemannZeta (p t) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [re]; norm_num)
  have zr (t : ℝ) := analyticOn_riemannZeta (p t) (fun h ↦ by have hh := re t; rw [h,one_re] at hh; norm_num at hh)
  have dp (t : ℝ) : HasDerivAt p I t := by
    change HasDerivAt (fun y : ℝ ↦ (3/2:ℂ)+y*I) I t
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (3/2:ℂ)
  have fn {t} (ht : t ∈ Set.Icc u v) : f (p t) ≠ 0 := fun h ↦ by
    have H := close t ht; change 0 < (f (p t)).re at H; rw [h,zero_re] at H; linarith
  have fe {t} (ht : t ∈ Set.Icc u v) : AnalyticAt ℂ f (p t) := (reg t ht).div (zr t) (zne t)
  have gne {t} (ht : t ∈ Set.Icc u v) : g (p t) ≠ 0 := fun e ↦ fn ht (by simp [f,e])
  have small := straight_edge_argument huv (f := f) (k := 1) one_ne_zero dp (fun _ ht ↦ ⟨fe ht,fn ht⟩) ∅
    (fun t ht eq ↦ (close t ht).ne' (by simpa [f] using eq) |>.elim)
  simp only [Finset.card_empty,Nat.cast_zero,zero_add,one_mul] at small
  let S := fun (F : ℂ → ℂ) t ↦ I * logDeriv F (p t)
  have intg (F : ℂ → ℂ) (hf : ∀ t ∈ Set.Icc u v, AnalyticAt ℂ F (p t) ∧ F (p t) ≠ 0) :
      IntervalIntegrable (S F) volume u v := (show ContinuousOn (S F) _ from fun t ht ↦
        (continuousAt_const.mul (((hf t ht).1.deriv.div (hf t ht).1 (hf t ht).2).continuousAt.comp
          (dp t).continuousAt)).continuousWithinAt).intervalIntegrable_of_Icc huv
  have eq : (∫ t in u..v,S g t) = (∫ t in u..v,S f t)+(∫ t in u..v,S riemannZeta t) := by
    rw [← intervalIntegral.integral_add (intg _ fun _ ht ↦ ⟨fe ht,fn ht⟩) (intg _ fun t _ ↦ ⟨zr t,zne t⟩)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le huv] at ht
    dsimp only [S]; unfold f
    rw [logDeriv_fun_div _ (gne ht) (zne t) (reg t ht).differentiableAt (zr t).differentiableAt]
    ring
  have zbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (f := S riemannZeta)
    (fun t _ ↦ by simpa only [S,norm_mul,norm_I,one_mul] using bound (p t) (re t))
  simp only [VIntegral,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
  rw [← intervalIntegral.integral_const_mul]
  change |(∫ t in u..v,S g t).im| ≤ _
  rw [eq,Complex.add_im]
  rw [abs_of_nonneg (sub_nonneg.mpr huv)] at zbound
  exact (abs_add_le ..).trans (add_le_add small ((abs_im_le_norm _).trans zbound))
set_option maxHeartbeats 900000 in
private theorem finite_rectangle_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {X R u v a e m η M j : ℝ} {ψ : ℂ → ℂ},
    4 ≤ X → 0 < R → 1/3 ≤ a → a ≤ sigma X R → X ≤ u → u < v → v ≤ 2*X →
    0 < m → 0 < j → 1 ≤ M →
    let g := shiftedG (Real.log X) e
    let z := fun (x t : ℝ) ↦ (x:ℂ)+t*I
    (∀ t ∈ Set.Icc u v, shifted (Real.log X) e (line t) ≠ 0) →
    riemannZeta (line v) ≠ 0 →
    (∀ s : ℂ, AnalyticAt ℂ ψ s) →
    (∀ p ∈ RectangleBorder ⟨a,u⟩ ⟨3/2,v⟩, (g*ψ) p ≠ 0) →
    (∀ t ∈ Set.Icc u v, j ≤ ‖g (z (3/2) t)‖ ∧ j ≤ ((g*ψ) (z (3/2) t)).re ∧
      0 < (g (z (3/2) t) / riemannZeta (z (3/2) t)).re) →
    (∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 3 → X/2 ≤ s.im → s.im ≤ 3*X →
      ‖g s‖ ≤ M ∧ ‖(g*ψ) s‖ ≤ M) →
    ((∫ t in u..v, ‖(g*ψ) (z a t)‖^2) ≤ (v-u)*m) →
    |∫ t in u..v, Real.log ‖(g*ψ) (z (3/2) t)‖| ≤ η*(v-u) →
    let J := Real.log (M/j)/Real.log ((6/5)/(7/6))
    (v-u)*(Real.log X/2) ≤ ((N₀ v-N₀ u:ℕ)+1:ℝ)*Real.pi +
      C*(v-u) + (2*J+3)*Real.pi +
      (Real.log X/R)*((v-u)/2*Real.log m+η*(v-u)+(2*J+3)*Real.pi*2) := by
  obtain ⟨C,hC,aux⟩ := auxiliary_rectangle
  obtain ⟨B,hB,right⟩ := ShortPrimes.right_log_bound
  refine ⟨C+B,by linarith,?_⟩
  intro X R u v a e m η M j ψ hX hR ha ha' hu huv hv hm hj hM
  dsimp only
  let g := shiftedG (Real.log X) e
  let b : ℝ := 3/2
  let z := fun (x t : ℝ) ↦ (x:ℂ)+t*I
  let J := Real.log (M/j)/Real.log ((6/5)/(7/6))
  intro lineClear zetaV psia border rightInfo growth mean rightErr
  have Lpos : 0 < Real.log X := Real.log_pos (by linarith)
  have half : a ≤ 1/2 := ha'.trans (sub_le_self _ (div_nonneg hR.le Lpos.le))
  have ana {s : ℂ} (hr : 0 < s.re) (hi : 0 < s.im) := shiftedG_analytic hr
    (fun H ↦ by simp [H] at hi) (Real.log X) e
  have reg (s : ℂ) (lo : 1/4 ≤ s.re) (_ : s.re ≤ 3) (ht : X/2 ≤ s.im) (_ : s.im ≤ 3*X) :
      AnalyticAt ℂ g s := ana (by linarith) (by linarith)
  have anaK {c : ℝ} (hc : 0 < c) (hcb : c ≤ b) :
      AnalyticOnNhd ℂ g (Rectangle ⟨c,u⟩ ⟨b,v⟩) := by
    intro s hs
    have rr : c ≤ s.re := ((Set.uIcc_of_le hcb ▸ hs.1) : s.re ∈ Set.Icc c b).1
    have ii : u ≤ s.im := ((Set.uIcc_of_le huv.le ▸ hs.2) : s.im ∈ Set.Icc u v).1
    exact ana (by linarith) (by linarith)
  have big := anaK (c := a) (by linarith) (by dsimp only [b]; linarith)
  have small := anaK (c := 1/2) (by norm_num) (by norm_num [b])
  have inEdge {x t : ℝ} (hx : x ∈ Set.Icc a b) (ht : t=u ∨ t=v) :
      z x t ∈ RectangleBorder ⟨a,u⟩ ⟨b,v⟩ := by
    rcases ht with rfl|rfl
    · exact Or.inl (Or.inl (Or.inl (by simpa [z,Complex.mem_reProdIm,Set.uIcc_of_le (show a ≤ b by dsimp [b]; linarith)] using hx)))
    · exact Or.inl (Or.inr (by simpa [z,Complex.mem_reProdIm,Set.uIcc_of_le (show a ≤ b by dsimp [b]; linarith)] using hx))
  have nonzero {x t : ℝ} (hx : x ∈ Set.Icc (1/2) b) (ht : t=u ∨ t=v) : g (z x t) ≠ 0 :=
    left_ne_zero_of_mul (border _ (inEdge ⟨half.trans hx.1,hx.2⟩ ht))
  have smBd {p : ℂ} (hp : p ∈ RectangleBorder ⟨1/2,u⟩ ⟨b,v⟩) : g p ≠ 0 := by
    have repr : z p.re p.im = p := Complex.re_add_im p
    simp only [RectangleBorder,Set.mem_union,Complex.mem_reProdIm,Set.mem_singleton_iff,
      Set.uIcc_of_le (show (1/2:ℝ) ≤ b by norm_num [b]),Set.uIcc_of_le huv.le] at hp
    rw [← repr]
    rcases hp with (((h|h)|h)|h)
    · exact nonzero h.1 (Or.inl h.2)
    · rw [h.1]
      have eqL : z (1/2) p.im = line p.im := by simp [z,line]
      rw [eqL]
      exact shiftedG_line_ne (lineClear _ h.2)
    · exact nonzero h.1 (Or.inr h.2)
    · rw [h.1]; exact norm_pos_iff.mp (hj.trans_le (rightInfo p.im h.2).1)
  have ng := aux (by linarith : 2 ≤ X) hu huv.le hv (by norm_num [b] : 1/2 ≤ b) zetaV e lineClear (fun _ hp ↦ smBd hp)
  have caps (t : ℝ) (ht : t ∈ Set.Icc u v) := strip_crossings (f := g*ψ) hX
    (hu.trans ht.1) (ht.2.trans hv) ha hM hj (by simpa [z] using (rightInfo t ht).2.1)
    (fun s h₁ h₂ h₃ h₄ ↦ (reg s h₁ h₂ h₃ h₄).mul (psia s)) (fun s h₁ h₂ h₃ h₄ ↦ (growth s h₁ h₂ h₃ h₄).2)
  obtain ⟨S,lo,hS⟩ := caps u (Set.left_mem_Icc.mpr huv.le)
  obtain ⟨T,up,hT⟩ := caps v (Set.right_mem_Icc.mpr huv.le)
  have lw := littlewood_count half (by norm_num [b] : 1/2 ≤ b) huv (by linarith) big
    (fun s _ ↦ psia s) border hm mean S T lo up (fun t ht ↦ hj.trans_le (rightInfo t ht).2.1)
  have hzarg (t : ℝ) (ht : t ∈ Set.Icc u v) (h : t=u ∨ t=v) := strip_argument (f := g) hX
    (hu.trans ht.1) (ht.2.trans hv) hM hj (by simpa [z] using (rightInfo t ht).1)
    reg (fun s h₁ h₂ h₃ h₄ ↦ (growth s h₁ h₂ h₃ h₄).1) (fun x hx ↦ nonzero hx h)
  have bot := hzarg u (Set.left_mem_Icc.mpr huv.le) (Or.inl rfl)
  have top := hzarg v (Set.right_mem_Icc.mpr huv.le) (Or.inr rfl)
  have rwnd := right_winding huv.le (g := g) (fun t ht ↦ reg _ (by norm_num) (by norm_num)
    (by simp; linarith [ht.1]) (by simp; linarith [ht.2])) (fun t ht ↦ by simpa [z] using (rightInfo t ht).2.2) right
  let D := ∑ p ∈ (divisor_support_rectangle_finite g ⟨1/2,u⟩ ⟨b,v⟩).toFinset,
    ((MeromorphicOn.divisor g (Rectangle ⟨1/2,u⟩ ⟨b,v⟩) p : ℤ):ℝ)
  have dpos : 0 ≤ D := Finset.sum_nonneg (fun p _ ↦ by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg small p)
  have nonneg : 0 ≤ S.card+T.card+3 := by positivity
  have coeff : (S.card+T.card+3:ℝ)*Real.pi*(b-a) ≤ (2*J+3)*Real.pi*2 := by
    have width : b-a ≤ 2 := by dsimp [b]; linarith
    have cs : (S.card+T.card+3:ℝ) ≤ 2*J+3 := by change (S.card:ℝ) ≤ J at hS; change (T.card:ℝ) ≤ J at hT; linarith
    calc
      _ ≤ ((S.card+T.card+3:ℝ)*Real.pi)*2 := mul_le_mul_of_nonneg_left width (by positivity)
      _ ≤ _ := by gcongr
  let O := HIntegral (logDeriv g) (1/2) b u-HIntegral (logDeriv g) (1/2) b v+VIntegral (logDeriv g) b u v
  have horiz : |O.im| ≤ (2*J+3)*Real.pi+B*(v-u) := by
    dsimp only [O]
    rw [Complex.add_im,Complex.sub_im]
    apply (abs_add_le ..).trans; apply (add_le_add_left (abs_sub ..) _).trans
    change _ ≤ (J+1)*Real.pi at bot top
    dsimp only [b] at *
    linarith
  change (v-u)*(Real.log X/2) ≤ _ + C*(v-u)+2*Real.pi*D+|O.im| at ng
  change (1/2-a)*(2*Real.pi*D) ≤ _ at lw
  have weight : R/Real.log X ≤ 1/2-a := by dsimp only [sigma] at ha'; linarith
  have le := (mul_le_mul_of_nonneg_right weight (by positivity : 0 ≤ 2*Real.pi*D)).trans lw
  have mult : (R/Real.log X)*(2*Real.pi*D) ≤ (v-u)/2*Real.log m+η*(v-u)+(2*J+3)*Real.pi*2 := by
    dsimp only [b,z] at *
    linarith [(abs_le.mp rightErr).1]
  have mult' := mul_le_mul_of_nonneg_left mult (div_pos Lpos hR).le
  rw [← mul_assoc,div_mul_div_cancel₀ (by linarith : R ≠ 0),div_self Lpos.ne',one_mul] at mult'
  dsimp only [J] at horiz mult' ⊢
  linarith only [ng,horiz,mult']

private structure BlockEdges (X R θ C j η e : ℝ) : Prop where
  clear : ∀ t ∈ Set.Icc X (2*X), shifted (Real.log X) e (line t) ≠ 0
  growth : ∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 3 → X/2 ≤ s.im → s.im ≤ 3*X →
    ‖shiftedG (Real.log X) e s‖ ≤ C*X^4 ∧
    ‖shiftedG (Real.log X) e s*mollifier X R θ Polynomial.X s‖ ≤ C*X^4
  right : ∀ s : ℂ, s.re = 3/2 → X ≤ s.im → s.im ≤ 2*X →
    let g := shiftedG (Real.log X) e s
    let F := g*mollifier X R θ Polynomial.X s
    j ≤ ‖g‖ ∧ j ≤ F.re ∧ 0 < (g/riemannZeta s).re ∧ |Real.log ‖F‖| ≤ η

private theorem choose_block_edges {R θ η : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hη : 0 < η) : ∃ C ≥ (1:ℝ), ∃ j > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ δ > (0:ℝ),
    ∃ e : ℝ, 0 < e ∧ e < δ ∧ BlockEdges X R θ C j η e := by
  obtain ⟨C,hC,growth⟩ := horizontal_growth hR hθ hθ₁
  obtain ⟨m,hm,ratio⟩ := right_ratio_control
  obtain ⟨E,hE,prod⟩ := right_edge hR hθ
  obtain ⟨r,hr,hrlog⟩ := Metric.continuousAt_iff.mp (Real.continuousAt_log one_ne_zero) η hη
  let q := min (1/8:ℝ) (r/3)
  let k := min (1:ℝ) (m/4)
  have hq : 0 < q := lt_min (by norm_num) (by positivity)
  have hk : 0 < k := lt_min one_pos (by positivity)
  refine ⟨C+1,by linarith,min (1/2) (m/2),lt_min (by norm_num) (by positivity),?_⟩
  filter_upwards [growth,ratio,prod,hE.eventually_lt_const hq,eventually_ge_atTop (4:ℝ)] with X grow rat pr ep hX
  intro δ hδ
  let K := Set.Icc (1/4:ℝ) 3 ×ℂ Set.Icc (X/2) (3*X)
  let ψ := mollifier X R θ Polynomial.X
  have reg (s : ℂ) (hs : s ∈ K) : 0 < s.re ∧ s ≠ 1 := by
    have h := hs.1.1
    have i := hs.2.1
    exact ⟨by linarith,fun eq ↦ by rw [eq,one_im] at i; linarith⟩
  have comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have φ : ContinuousOn ψ K := fun s _ ↦ (mollifier_analytic _ _ _ _ s).continuousAt.continuousWithinAt
  have one := perturb_on_compact comp reg (ψ := fun _ ↦ 1) continuousOn_const (Real.log X) hk
  have two := perturb_on_compact comp reg φ (Real.log X) hq
  have all : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ e < δ ∧ BlockEdges X R θ (C+1) (min (1/2) (m/2)) η e := by
    filter_upwards [one,two,shifted_nonzero (u := X) (v := 2*X) (L := Real.log X) (by linarith),
      (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with e one two clear he hp
    refine ⟨hp,he,clear,?_,?_⟩
    · intro s a b u v
      have hs : s ∈ K := ⟨⟨a,b⟩,u,v⟩
      have h₁ : ‖shiftedG (Real.log X) e s - G (Real.log X) s‖ ≤ 1 :=
        (by simpa using one s hs : ‖shiftedG (Real.log X) e s - G (Real.log X) s‖ ≤ k).trans (min_le_left ..)
      have h₂ := (two s hs).trans (min_le_left ..)
      have H := grow s a b u v
      have A : X^3 ≤ X^4 := pow_le_pow_right₀ (by linarith) (by decide)
      have B : (1:ℝ) ≤ X^4 := one_le_pow₀ (by linarith)
      constructor
      · linarith [norm_sub_norm_le (shiftedG (Real.log X) e s) (G (Real.log X) s),
          H.1,mul_le_mul_of_nonneg_left A (by linarith : 0 ≤ C)]
      · change ‖shiftedG (Real.log X) e s * ψ s‖ ≤ _
        have base : ‖G (Real.log X) s * ψ s‖ ≤ C*X^4 := H.2
        linarith [norm_sub_norm_le (shiftedG (Real.log X) e s*ψ s) (G (Real.log X) s*ψ s)]
    · intro s re ht hv
      let g := shiftedG (Real.log X) e s
      let z := riemannZeta s
      let f := G (Real.log X) s
      have hs : s ∈ K := ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
      obtain ⟨zbd,fbd⟩ := rat s re ht hv
      have hz : 0 < ‖z‖ := hm.trans_le zbd
      have gd : ‖g-f‖ ≤ m/4 := (by simpa [g,f] using one s hs : ‖g-f‖ ≤ k).trans (min_le_right ..)
      have rd : ‖g/z-1‖ ≤ 1/2 := by
        rw [show g/z-1=(g-f)/z+(f/z-1) by ring]
        apply (norm_add_le ..).trans
        rw [norm_div]
        have div := (div_le_iff₀ hz).mpr (by linarith : ‖g-f‖ ≤ 1/4*‖z‖)
        linarith
      have rg : 1/2 ≤ (g/z).re := by
        have h := (abs_re_le_norm (g/z-1)).trans rd
        rw [Complex.sub_re,one_re] at h
        linarith [(abs_le.mp h).1]
      have gn : m/2 ≤ ‖g‖ := by
        have h := rg.trans ((le_abs_self _).trans (abs_re_le_norm (g/z)))
        rw [norm_div,le_div_iff₀ hz] at h
        linarith
      have fbd' : ‖g*ψ s-1‖ ≤ q+q :=
        (by simpa only [dist_eq_norm] using dist_triangle (g*ψ s) (f*ψ s) 1 :
          ‖g*ψ s-1‖ ≤ ‖g*ψ s-f*ψ s‖ + ‖f*ψ s-1‖).trans (add_le_add (two s hs) ((pr s re ht hv).trans ep.le))
      have hq₁ : q ≤ 1/8 := min_le_left .. 
      have hq₂ : q ≤ r/3 := min_le_right ..
      have reF : 1/2 ≤ (g*ψ s).re := by
        have h := (abs_re_le_norm (g*ψ s-1)).trans fbd'
        rw [Complex.sub_re,one_re] at h
        linarith [(abs_le.mp h).1]
      have near : dist ‖g*ψ s‖ 1 < r := by
        rw [Real.dist_eq,← norm_one (α := ℂ)]
        exact (abs_norm_sub_norm_le ..).trans_lt (fbd'.trans_lt (by linarith))
      exact ⟨(min_le_right ..).trans gn,(min_le_left ..).trans reF,by linarith,
        by simpa [Real.dist_eq] using (hrlog near).le⟩
  exact all.exists

private theorem subblock_mean {X u v η : ℝ} {A B : ℝ → ℝ} (hu : X ≤ u) (huv : u ≤ v) (hv : v ≤ 2*X)
    (ha : ContinuousOn A (Set.Icc X (2*X))) (hb : ContinuousOn B (Set.Icc u v))
    (hpos : ∀ t, 0 ≤ A t) (close : ∀ t ∈ Set.Icc u v, B t ≤ A t + η) :
    (∫ t in u..v, B t) ≤ (∫ t in X..2*X,A t) + (v-u)*η := by
  have hsmall := (ha.mono (Set.Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv (μ := volume)
  have big := ha.intervalIntegrable_of_Icc (hu.trans (huv.trans hv)) (μ := volume)
  have h := intervalIntegral.integral_mono_on huv (hb.intervalIntegrable_of_Icc huv)
    (hsmall.add (intervalIntegrable_const (c := η))) close
  rw [intervalIntegral.integral_add hsmall intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul] at h
  exact h.trans (add_le_add_left (intervalIntegral.integral_mono_interval hu huv hv
    (Eventually.of_forall hpos) big) _)

private theorem jensen_error {C j : ℝ} (hC : 0 < C) (hj : 0 < j) :
    Tendsto (fun X : ℝ ↦ ((2*(Real.log (C*X^4/j)/Real.log ((6/5)/(7/6)))+3)*Real.pi*2)/X)
      atTop (𝓝 0) := by
  let D := Real.log ((6/5)/(7/6))
  have h₁ : Tendsto (fun X : ℝ ↦ (Real.log C - Real.log j)/X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₂ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 4
  have h₃ : Tendsto (fun X : ℝ ↦ 3/X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h := (((h₁.add h₂).div_const D).const_mul 2 |>.add h₃).mul_const (Real.pi*2)
  simp only [mul_zero,add_zero,zero_div,zero_mul] at h
  apply h.congr' 
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  dsimp only [Pi.add_apply,Pi.mul_apply,id_eq]
  rw [Real.log_div (mul_pos hC (pow_pos hX _)).ne' hj.ne',Real.log_mul hC.ne' (pow_pos hX _).ne',Real.log_pow]
  dsimp only [D]
  push_cast
  ring

set_option maxHeartbeats 1200000 in
/-- The finite rectangles can be chosen separately on every real dyadic block.
The only analytic inputs at this interface are the two block averages. -/
theorem dyadic_count_bound {R θ c m η : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hc : 0 < c) (hm : c < m) (hη : 0 < η) (mom : BlockMoments R θ Polynomial.X c) :
    ∃ K > (0:ℝ), ∀ᶠ X : ℝ in atTop,
      (X-2)*(Real.log X/2) ≤ ((N₀ (2*X):ℝ)-N₀ X+1)*Real.pi + K*X +
        (Real.log X/R)*((X-2)/2*Real.log m + 2*η*X) := by
  obtain ⟨B,hB,rect⟩ := finite_rectangle_bound
  obtain ⟨C,hC,j,hj,edges⟩ := choose_block_edges hR.le hθ hθ₁ hη
  let tol := (m-c)/4
  have ht : 0 < tol := by dsimp [tol]; linarith
  have sig : Tendsto (fun X : ℝ ↦ sigma X R) atTop (𝓝 (1/2)) := by
    simpa [sigma] using (tendsto_const_nhds (x := (1/2:ℝ))).sub
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop : Tendsto (fun X : ℝ ↦ R/Real.log X) atTop (𝓝 0))
  have js := jensen_error (show 0<C by linarith) hj
  refine ⟨B+1,by linarith,?_⟩
  filter_upwards [edges,mom.auxiliary.eventually_lt_const (show c<c+tol by linarith),
    sig.eventually_const_lt (by norm_num : (3/8:ℝ)<1/2),eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop (2*m/tol),js.eventually_lt_const (lt_min hη one_pos)] with X edge am sig₃ hX huge je
  let a := sigma X R
  let L := Real.log X
  let ψ := mollifier X R θ Polynomial.X
  let F := fun s ↦ G L s * ψ s
  let J := fun s ↦ (I/H s)*ψ s
  let z := fun (a t : ℝ) ↦ (a:ℂ)+t*I
  have xp : 0 < X := by linarith
  have lp : 0 < L := Real.log_pos (by linarith)
  have ha : a ≤ 1/2 := sub_le_self _ (div_nonneg hR.le lp.le)
  have analyticψ (s : ℂ) := mollifier_analytic X R θ Polynomial.X s
  have coord (t : ℝ) (ht' : t ∈ Set.Icc X (2*X)) : 0 < (z a t).re ∧ z a t ≠ 1 := by
    have im : (z a t).im=t := by simp [z]
    refine ⟨by simp [z,a]; linarith,fun eq ↦ ?_⟩
    rw [eq,one_im] at im; linarith [ht'.1]
  have fc (t : ℝ) (h : t ∈ Set.Icc X (2*X)) : ContinuousAt F (z a t) :=
    ((block_analytic (coord t h).1 (coord t h).2 lp.ne').1.mul (analyticψ _)).continuousAt
  have jc (t : ℝ) (h : t ∈ Set.Icc X (2*X)) : ContinuousAt J (z a t) :=
    (continuousAt_const.div (H_regular_at (coord t h).1).continuousAt (H_nonzero_at (coord t h).1 (coord t h).2)).mul
      (analyticψ _).continuousAt
  obtain ⟨δ,hδ,stab⟩ := left_square_stable ht fc jc
  obtain ⟨e,he,he',data⟩ := edge δ hδ
  let g := shiftedG L e
  have reg (s : ℂ) (lo : 1/4 ≤ s.re) (_ : s.re ≤ 3) (bot : X/2 ≤ s.im) (_ : s.im ≤ 3*X) :
      AnalyticAt ℂ (g*ψ) s :=
    (shiftedG_analytic (by linarith) (fun eq ↦ by rw [eq,one_im] at bot; linarith) L e).mul (analyticψ s)
  have right (t : ℝ) (h : t ∈ Set.Icc X (2*X)) := data.right ((3/2:ℂ)+t*I) (by norm_num)
    (by simpa using h.1) (by simpa using h.2)
  obtain ⟨d,hd,hd',hd₁,border,ztop⟩ := choose_inner_cuts hX sig₃.le ha hδ reg
    (fun t h eq ↦ by have hh := (right t h).2.1; change j ≤ ((g*ψ) _).re at hh; rw [eq,zero_re] at hh; linarith)
  let u := X+1-d
  let v := 2*X-1-d
  have hu : X ≤ u := by dsimp only [u]; linarith
  have huv : u < v := by dsimp only [u,v]; linarith
  have hv : v ≤ 2*X := by dsimp only [v]; linarith
  have len : v-u=X-2 := by dsimp only [v,u]; ring
  have inc := Set.Icc_subset_Icc hu hv
  have σ₁ : 1/3 ≤ a-d := by change 3/8 < a at sig₃; linarith
  have zs (t : ℝ) (h : t ∈ Set.Icc u v) := reg (z (a-d) t) (by simp [z]; linarith)
    (by simp [z]; linarith) (by simp [z]; linarith [h.1]) (by simp [z]; linarith [h.2])
  have zcont (x t : ℝ) : ContinuousAt (z x) t := by dsimp [z]; fun_prop
  have cmp (t : ℝ) (h : t ∈ Set.Icc u v) :
      ‖(g*ψ) (z (a-d) t)‖^2 ≤ ‖F (z a t)‖^2+tol := by
    let s := z (a-d) t
    have hr : 0 < s.re := by simp [s,z]; linarith
    have hn : s ≠ 1 := fun eq ↦ by
      have hh : s.im=t := by simp [s,z]
      rw [eq,one_im] at hh
      linarith [h.1]
    have eq : (g*ψ) s = F s + (e:ℂ)*J s := by
      change shiftedG L e s*ψ s = G L s*ψ s+(e:ℂ)*((I/H s)*ψ s)
      rw [shiftedG_eq hr hn]; ring
    change ‖(g*ψ) s‖^2 ≤ _
    rw [eq]
    exact stab d e (by rwa [abs_of_pos hd]) (by rwa [abs_of_pos he]) t (inc h)
  have bound := subblock_mean (A := fun t ↦ ‖F (z a t)‖^2) (B := fun t ↦ ‖(g*ψ) (z (a-d) t)‖^2) hu huv.le hv
    (fun t ht' ↦ (((fc t ht').comp (zcont a t)).norm.pow 2).continuousWithinAt)
    (fun t h ↦ ((((zs t h).continuousAt.comp (zcont (a-d) t)).norm).pow 2).continuousWithinAt)
    (fun t ↦ sq_nonneg ‖F (z a t)‖) cmp
  change (∫ t in X..2*X, ‖F (z a t)‖^2)/X < c+tol at am
  have main := (div_lt_iff₀ xp).mp am
  have big := (div_le_iff₀ ht).mp huge
  have mean : (∫ t in u..v, ‖(g*ψ) (z (a-d) t)‖^2) ≤ (v-u)*m := by
    rw [len] at bound ⊢
    dsimp only [tol] at main big bound
    linarith [mul_nonneg xp.le (sub_nonneg.mpr hm.le)]
  have er : |∫ t in u..v, Real.log ‖(g*ψ) (z (3/2) t)‖| ≤ η*(v-u) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr huv.le),← Real.norm_eq_abs (∫ t in u..v, _)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht'
    rw [Set.uIoc_of_le huv.le] at ht'
    simpa only [z,g,L,ψ,Pi.mul_apply,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Real.norm_eq_abs] using
      (right t (inc ⟨ht'.1.le,ht'.2⟩)).2.2.2
  have bd := rect (X := X) (R := R) (m := m) (e := e) (ψ := ψ) (M := C*X^4) (j := j) hX hR σ₁ (sub_le_self _ hd.le)
    hu huv hv (hc.trans hm) hj (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith)))
    (fun t h ↦ data.clear _ (inc h)) (by simpa [line,v] using ztop) analyticψ border
    (fun t h ↦ by
      have h' := right t (inc h)
      simpa only [Pi.mul_apply,ψ,Complex.ofReal_div,Complex.ofReal_ofNat] using And.intro h'.1 (And.intro h'.2.1 h'.2.2.1))
    data.growth mean er
  rw [len,Nat.cast_sub (N₀_mono huv.le)] at bd
  let A := (2*(Real.log (C*X^4/j)/Real.log ((6/5)/(7/6)))+3)*Real.pi
  have je' : A*2 < min η 1 *X := (div_lt_iff₀ xp).mp je
  have jη := je'.trans_le (mul_le_mul_of_nonneg_right (min_le_left ..) xp.le)
  have j₂ := je'.trans_le (mul_le_mul_of_nonneg_right (min_le_right ..) xp.le)
  have ht₀ : (N₀ v:ℝ)-(N₀ u:ℝ) ≤ (N₀ (2*X):ℝ)-N₀ X :=
    sub_le_sub (by exact_mod_cast N₀_mono hv) (by exact_mod_cast N₀_mono hu)
  change (X-2)*(Real.log X/2) ≤ _+B*(X-2)+A+(Real.log X/R)*((X-2)/2*Real.log m+η*(X-2)+A*2) at bd
  have tail := mul_le_mul_of_nonneg_left (show (X-2)/2*Real.log m+η*(X-2)+A*2 ≤
    (X-2)/2*Real.log m+2*η*X by linarith) (div_pos lp hR).le
  linarith [mul_le_mul_of_nonneg_right ht₀ Real.pi_pos.le]

private theorem dyadic_lower {R θ c a : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1/2)
    (hc : 0 < c) (mom : BlockMoments R θ Polynomial.X c) (hak : a < 1-Real.log c/R) :
    ∀ᶠ X : ℝ in atTop, a ≤ 2*Real.pi*((N₀ (2*X):ℝ)-N₀ X)/(X*Real.log X) := by
  let k := 1-Real.log c/R
  let m := Real.exp (R*(1-(a+k)/2))
  let η := R*(k-a)/32
  have hη : 0 < η := div_pos (mul_pos hR (sub_pos.mpr hak)) (by norm_num)
  have lk : R*(1-k) = Real.log c := by dsimp [k]; field_simp; ring
  have hm : c < m := by
    rw [← Real.exp_log hc]
    apply Real.exp_lt_exp.mpr
    rw [← lk]
    exact mul_lt_mul_of_pos_left (by change a<k at hak; linarith) hR
  have lm : Real.log m/R = 1-(a+k)/2 := by rw [show Real.log m = _ from Real.log_exp _]; field_simp
  have em : 4*η/R=(k-a)/8 := by dsimp [η]; field_simp; ring
  obtain ⟨K,_,count⟩ := dyadic_count_bound hR hθ (by linarith) hc hm hη mom
  let low := fun X : ℝ ↦ (1-2/X)*(1-Real.log m/R)-4*η/R-2*K/Real.log X-2*Real.pi/(X*Real.log X)
  have inv₁ : Tendsto (fun X : ℝ ↦ 2/X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have inv₂ : Tendsto (fun X : ℝ ↦ 2*K/Real.log X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have den := tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
  have inv₃ : Tendsto (fun X : ℝ ↦ 2*Real.pi/(X*Real.log X)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop den
  have lim : Tendsto low atTop (𝓝 (1-Real.log m/R-4*η/R)) := by
    have main := ((tendsto_const_nhds (x := (1:ℝ))).sub inv₁).mul_const (1-Real.log m/R)
    simpa only [low,sub_zero,one_mul] using (((main.sub_const (4*η/R)).sub inv₂).sub inv₃)
  have gap : a < 1-Real.log m/R-4*η/R := by rw [lm,em]; change a<k at hak; linarith
  filter_upwards [count,lim.eventually_const_lt gap,eventually_gt_atTop (1:ℝ)] with X bd cmp hx
  have hp : 0<X := by linarith
  have hl := Real.log_pos hx
  have hd := mul_pos hp hl
  have eq : low X*(X*Real.log X) = (X-2)*Real.log X -
      (Real.log X/R)*((X-2)*Real.log m+4*η*X) -2*K*X-2*Real.pi := by
    dsimp only [low]; field_simp; ring
  have lower : low X ≤ 2*Real.pi*((N₀ (2*X):ℝ)-N₀ X)/(X*Real.log X) := by
    rw [le_div_iff₀ hd,eq]
    linarith only [bd]
  exact cmp.le.trans lower

/-- On each large real dyadic block the normalized critical-line count
dominates the moving logarithmic moment bound, up to an arbitrarily small loss. -/
theorem dyadic_levinson {R θ c : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1/2)
    (hc : 0 < c) (mom : BlockMoments R θ Polynomial.X c) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, 1-Real.log (blockMean V X R θ Polynomial.X)/R-ε ≤
      2*Real.pi*((N₀ (2*X):ℝ)-N₀ X)/(X*Real.log X) := by
  intro ε hε
  let k := 1-Real.log c/R
  have main : Tendsto (fun X ↦ 1-Real.log (blockMean V X R θ Polynomial.X)/R) atTop (𝓝 k) :=
    tendsto_const_nhds.sub ((mom.main.log hc.ne').div_const R)
  filter_upwards [dyadic_lower hR hθ hθ' hc mom (a := k-ε/2) (by change k-ε/2 < k; linarith),
    main.eventually_lt_const (show k<k+ε/2 by linarith)] with X lo hi
  linarith only [lo,hi]

/-- Young's Levinson–Littlewood reduction for P(x)=x and Q(x)=1-x.
Both averages in BlockMoments use the same X-dependent parameters on [X,2X]. -/
theorem levinson_littlewood {R θ c : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1/2)
    (hc : 0 < c) (mom : BlockMoments R θ Polynomial.X c) :
    1-Real.log c/R ≤ liminf (fun T : ℝ ↦ (N₀ T:ℝ)/N T) atTop :=
  proportion_from_block_inequality hc mom (dyadic_levinson hR hθ hθ' hc mom)

theorem proportion_gt_one_third_of_block_moments {R θ c : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1/2) (hc : 0 < c)
    (mom : BlockMoments R θ Polynomial.X c) (margin : 1/3 < 1-Real.log c/R) :
    (1/3:ℝ) < liminf (fun T : ℝ ↦ (N₀ T:ℝ)/N T) atTop :=
  margin.trans_le (levinson_littlewood hR hθ hθ' hc mom)

#print axioms Levinson.proportion_gt_one_third_of_block_moments
#print axioms Levinson.levinson_littlewood
#print axioms Levinson.dyadic_count_bound
#print axioms Levinson.dyadic_levinson
#print axioms Levinson.auxiliary_rectangle
#print axioms Levinson.shifted_left_integral_of_nonzero
#print axioms Levinson.strip_argument
#print axioms Levinson.choose_inner_cuts
#print axioms Levinson.littlewood_count
#print axioms Levinson.horizontal_growth
#print axioms Levinson.right_log_integral
#print axioms Levinson.N_block_symmetry
#print axioms Levinson.multiplicity_pos
#print axioms Levinson.reflected_order
#print axioms Levinson.unit_count
#print axioms Levinson.xi_completed
#print axioms Levinson.H_zeta
#print axioms Levinson.critical_phase
#print axioms Levinson.critical_arc
#print axioms Levinson.G_sub_V
#print axioms Levinson.digamma_block
#print axioms Levinson.H_block
#print axioms Levinson.log_edge_le
#print axioms Levinson.littlewood_bound
#print axioms Levinson.weighted_product_count
#print axioms Levinson.mollifier_analytic
#print axioms Levinson.blockMean_error
#print axioms Levinson.BlockMoments.auxiliary
#print axioms Levinson.telescope_blocks
#print axioms Levinson.liminf_from_blocks
#print axioms Levinson.shifted_left_integral
#print axioms Levinson.good_block_rectangles
#print axioms Levinson.full_count_integral
#print axioms Levinson.near_good_cut
#print axioms Levinson.zeta_left_main
#print axioms Levinson.count_main_error
#print axioms Levinson.N_asymptotic
#print axioms Levinson.N_block_asymptotic
#print axioms Levinson.N_atTop
#print axioms Levinson.mollifier_right
#print axioms Levinson.mem_zerosBelow
#print axioms Levinson.zerosBelow_mono
#print axioms Levinson.N_mono
#print axioms Levinson.N₀_le
#print axioms Levinson.N_block
#print axioms Levinson.reflect_zero
#print axioms Levinson.N₀_mono
#print axioms Levinson.near_height
#print axioms Levinson.xi_smooth
#print axioms Levinson.xi_real
#print axioms Levinson.deriv_xi_re
#print axioms Levinson.line_phase_bound_of_real
#print axioms Levinson.line_phase_bound
#print axioms Levinson.real_arc_log
#print axioms Levinson.H_logDeriv
#print axioms Levinson.shifted_re
#print axioms Levinson.shifted_nonzero
#print axioms Levinson.count_on_good_cuts
#print axioms Levinson.shiftedG_eq
#print axioms Levinson.shiftedG_analytic
#print axioms Levinson.perturb_on_compact
#print axioms Levinson.right_ratio_control
#print axioms Levinson.shiftedG_line_ne
#print axioms Levinson.H_regular_at
#print axioms Levinson.H_nonzero_at
#print axioms Levinson.horizontal_crossings
#print axioms Levinson.straight_edge_argument
#print axioms Levinson.nested_product_count
#print axioms Levinson.strip_crossings
#print axioms Levinson.left_square_stable
#print axioms Levinson.right_edge
#print axioms Levinson.proportion_from_block_inequality
end Levinson
