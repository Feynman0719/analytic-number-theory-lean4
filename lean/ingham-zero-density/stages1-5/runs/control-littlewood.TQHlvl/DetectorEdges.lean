import Mollifier
noncomputable section
set_option autoImplicit false
open Complex Metric Set
open scoped BigOperators ComplexConjugate
namespace Ingham

private def cleared (X : ℕ) (s : ℂ) :=
  let A := riemannZeta₁ s * mollifier X s
  A * (2*(s-1)-A)

private def reflection (X : ℕ) (t : ℝ) (z : ℂ) :=
  (z-t*I-1)^2 * cleared X (z+t*I) + (z+t*I-1)^2 * cleared X (z-t*I)

private theorem cleared_value {s : ℂ} (hs : s ≠ 1) (X : ℕ) :
    cleared X s = (s-1)^2 * detector (mollifier X) s := by
  unfold cleared detector
  rw [riemannZeta_eq_inv_sub_mul hs]
  field_simp

private theorem reflection_real (X : ℕ) (t x : ℝ) (ht : 0 < t) :
    reflection X t x =
      ((2*((x-1)^2+t^2)^2*(detector (mollifier X) (x+t*I)).re : ℝ) : ℂ) := by
  let s : ℂ := x+t*I
  have hn : s ≠ 1 := by intro h; have := congrArg Complex.im h; simp [s] at this; linarith
  have hn' : conj s ≠ 1 := by intro h; apply hn; simpa using congrArg (starRingEnd ℂ) h
  have he : (x:ℂ)-t*I = conj s := by simp [s,sub_eq_add_neg]
  have sym : detector (mollifier X) (conj s) = conj (detector (mollifier X) s) := by
    simp [detector,riemannZeta_conj,mollifier_conj,map_ofNat]
  unfold reflection
  change (_-1)^2*cleared X s + (s-1)^2*cleared X _ = _
  rw [he,cleared_value hn,cleared_value hn',sym]
  generalize hd : detector (mollifier X) s = d
  apply Complex.ext <;> simp [s,pow_two,mul_re,mul_im] <;> ring

private theorem reflection_bound (X : ℕ) {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : z ∈ sphere (4:ℂ) (15/4)) :
    ‖reflection X t z‖ ≤ 100*(10+t)^6*(1+X)^2 := by
  let L := 10+t
  let Y : ℝ := 1+X
  have hL : 10 ≤ L := by dsimp [L]; linarith
  have hY : 1 ≤ Y := by dsimp [Y]; linarith [Nat.cast_nonneg (α := ℝ) X]
  have hd : ‖z-4‖ = 15/4 := by simpa [mem_sphere,dist_eq_norm] using hz
  have hre := (abs_le.mp (abs_re_le_norm (z-4))).1
  simp only [hd,sub_re,re_ofNat] at hre
  have zn : ‖z‖ ≤ 8 := by
    have h := norm_add_le (z-4) (4:ℂ)
    rw [sub_add_cancel,hd] at h; norm_num at h; linarith
  have tn : ‖(t:ℂ)*I‖ = t := by simp [abs_of_nonneg ht]
  have h₁ : ‖z+t*I‖ ≤ L-1 := (norm_add_le ..).trans (by rw [tn]; dsimp [L]; linarith)
  have h₂ : ‖z-t*I‖ ≤ L-1 := (norm_sub_le ..).trans (by rw [tn]; dsimp [L]; linarith)
  have sub1 {s : ℂ} (h : ‖s‖ ≤ L-1) : ‖s-1‖ ≤ L := (norm_sub_le ..).trans (by simp; linarith)
  have est {s : ℂ} (h : ‖s‖ ≤ L-1) (hs : 1/4 ≤ s.re) : ‖cleared X s‖ ≤ 50*L^4*Y^2 := by
    have hq := quarter_growth s hs
    have hq' : ‖riemannZeta₁ s‖ ≤ 5*L^2 := hq.trans <| by
      calc
        _ ≤ L * (5*L) := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
        _ = _ := by ring
    let A := riemannZeta₁ s * mollifier X s
    have hA : ‖A‖ ≤ 5*L^2*Y := by
      rw [show ‖A‖ = ‖riemannZeta₁ s‖ * ‖mollifier X s‖ by rw [← norm_mul]]
      exact mul_le_mul hq' (mollifier_bound X (by linarith)) (norm_nonneg _) (by positivity)
    have hLY : L^2 ≤ L^2 * Y := le_mul_of_one_le_right (sq_nonneg _) hY
    have hh : ‖2*(s-1)-A‖ ≤ 10*L^2*Y := (norm_sub_le ..).trans <| by
      rw [norm_mul]; norm_num
      nlinarith [sub1 h, sq_nonneg (L-1)]
    change ‖A*(2*(s-1)-A)‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ (5*L^2*Y)*(10*L^2*Y) := mul_le_mul hA hh (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have side {w s : ℂ} (hw : ‖w‖ ≤ L-1) (hs : ‖s‖ ≤ L-1) (hr : 1/4 ≤ s.re) :
      ‖(w-1)^2*cleared X s‖ ≤ 50*L^6*Y^2 := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ L^2*(50*L^4*Y^2) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (sub1 hw) 2) (est hs hr)
        (norm_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have p := side h₂ h₁ (by simp; linarith)
  have m := side h₁ h₂ (by simp; linarith)
  apply (norm_add_le _ _).trans
  change _ ≤ 100*L^6*Y^2
  linarith

private theorem detector_edge (X : ℕ) {a t : ℝ} (ha : 3/8 ≤ a) (ht : 0 < t) :
    ∃ S : Finset ℝ, (∀ x ∈ Icc a 4, (detector (mollifier X) (x+t*I)).re = 0 → x ∈ S) ∧
    (S.card : ℝ) ≤ Real.log (100*(10+t)^6*(1+X)^2) / Real.log (30/29) := by
  let P : ℝ := 100*(10+t)^6*(1+X)^2
  have hP : 1 ≤ P := by
    dsimp [P]
    have h1 := one_le_pow₀ (show 1 ≤ 10+t by linarith) (n := 6)
    have h2 := one_le_pow₀ (show (1:ℝ) ≤ 1+X by linarith [Nat.cast_nonneg (α := ℝ) X]) (n := 2)
    nlinarith [mul_le_mul h1 h2 (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ (10+t)^6)]
  have hc : 1 ≤ ‖reflection X t 4‖ := by
    have hh := reflection_real X t 4 ht
    change reflection X t 4 = (((2*((4-1)^2+t^2)^2*(detector (mollifier X) (4+t*I)).re : ℝ)):ℂ) at hh
    rw [hh,Complex.norm_real,Real.norm_eq_abs]
    apply le_abs.mpr (Or.inl ?_)
    norm_num
    have h := detector_right X t
    nlinarith [mul_le_mul (show (1:ℝ) ≤ (9+t^2)^2 by nlinarith [sq_nonneg t, sq_nonneg (t^2)])
      h (by norm_num : (0:ℝ) ≤ 1/2) (sq_nonneg (9+t^2))]
  have hn : reflection X t 4 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hg : AnalyticOnNhd ℂ (reflection X t) (closedBall 4 (15/4)) := by
    have hp : ∀ s : ℂ, AnalyticAt ℂ (cleared X) s := fun s => by
      have hA := (differentiable_riemannZeta₁.analyticAt s).mul (mollifier_analytic X s)
      exact hA.mul ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).sub hA)
    intro z _
    unfold reflection
    fun_prop (disch := exact hp _)
  obtain ⟨S,hS,hcard⟩ := edge_crossings_of_disk (g := reflection X t) (a := a) (b := 4) (r := 29/8)
    (by norm_num) (by norm_num : (29/8:ℝ) < 15/4) hP (by linarith) hg (by simpa using hn)
    (fun z hz => reflection_bound X ht.le hz) (f := fun x => detector (mollifier X) (x+t*I))
    (by intro x _ hx; simp [reflection_real X t x ht,hx])
  refine ⟨S,hS,hcard.trans ?_⟩
  norm_num at hcard ⊢
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply Real.log_le_log (div_pos (by linarith) (by simpa using norm_pos_iff.mpr hn))
  exact div_le_self (by linarith) (by simpa using hc)

/-- Uniform horizontal error for the actual Möbius cutoff X+1, at arbitrary positive
good heights. It is logarithmic in the upper height and cutoff. -/
theorem detector_horizontal_error (X : ℕ) {a H T : ℝ} (ha : 3/8 ≤ a) (ha' : a ≤ 4)
    (hH : 0 < H) (hT : H ≤ T) {B U : ℝ → ℂ}
    (hm : Matched (detector (mollifier X)) a 4 H T B U)
    (he : ∀ x ∈ Icc a 4, exp (B x) = detector (mollifier X) (x+H*I) ∧
      exp (U x) = detector (mollifier X) (x+T*I)) :
    |(∫ x in a..4, (U x).im) - ∫ x in a..4, (B x).im| ≤
      (2*Real.log (100*(10+T)^6*(1+X)^2)/Real.log (30/29)+3)*Real.pi*(4-a) := by
  obtain ⟨SB,hB,cB⟩ := detector_edge X ha hH
  obtain ⟨SU,hU,cU⟩ := detector_edge X ha (hH.trans_le hT)
  have right (t : ℝ) (_ : t ∈ Icc H T) (hz : (detector (mollifier X) ((4:ℝ)+t*I)).re = 0) :
      t ∈ (∅ : Finset ℝ) := by have := detector_right X t; norm_num at hz; linarith
  apply (boundary_error_crossings ha' hT hm he SB SU ∅ hB hU right).trans
  gcongr
  simp only [Finset.card_empty,Nat.cast_zero,add_zero]
  have mono : Real.log (100*(10+H)^6*(1+X)^2) / Real.log (30/29) ≤
      Real.log (100*(10+T)^6*(1+X)^2) / Real.log (30/29) := by
    gcongr
  rw [mul_div_assoc]
  linarith

open Filter
open scoped Topology

private theorem detector_good (X : ℕ) {a T : ℝ} (ha : a ≤ 1) (hT : 0 < T) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ p ∈ RectangleBorder ⟨a-e,e⟩ ⟨4,T+e⟩, detector (mollifier X) p ≠ 0 := by
  let z : ℂ := ⟨a-1,0⟩
  let w : ℂ := ⟨4,T+1⟩
  let R := Rectangle z w
  let D := MeromorphicOn.divisor (cleared X) R
  have hf : AnalyticOnNhd ℂ (cleared X) univ := by
    intro s _
    have hA := (differentiable_riemannZeta₁.analyticAt s).mul (mollifier_analytic X s)
    exact hA.mul ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).sub hA)
  have hfR := hf.mono (subset_univ R)
  have base : cleared X 4 ≠ 0 := by
    rw [cleared_value (by norm_num)]
    apply mul_ne_zero (by norm_num)
    have hh := detector_right X 0
    norm_num at hh
    rintro h
    rw [h] at hh; norm_num at hh
  have fin (p : ℂ) : analyticOrderAt (cleared X) p ≠ ⊤ := hf.analyticOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 4) (mem_univ p) (by rw [(hf _ (mem_univ _)).analyticOrderAt_eq_zero.mpr base]; simp)
  have hd : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ p ∈ D.support,
      e ≠ p.im ∧ e ≠ p.im-T ∧ e ≠ a-p.re := by
    apply (divisor_support_rectangle_finite (cleared X) z w).eventually_all.mpr
    intro p _
    have avoid (d : ℝ) : ∀ᶠ e in 𝓝[>] (0:ℝ), e ≠ d := by
      by_cases h : 0 < d
      · exact ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds).mono (fun _ he => he.ne)
      · filter_upwards [self_mem_nhdsWithin] with e he
        exact ne_of_gt (lt_of_le_of_lt (le_of_not_gt h) he)
    exact (avoid _).and ((avoid _).and (avoid _))
  filter_upwards [hd,self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with e hd he he1
  change 0 < e at he
  intro p hp hz
  have hr := rectangleBorder_subset_rectangle _ _ hp
  rw [Rectangle,mem_reProdIm,uIcc_of_le (by dsimp; linarith),uIcc_of_le (by dsimp; linarith)] at hr
  obtain ⟨⟨hr₁,hr₂⟩,hi₁,hi₂⟩ := hr
  have hi : 0 < p.im := he.trans_le hi₁
  have hp1 : p ≠ 1 := by intro hh; simp [hh] at hi
  have hpR : p ∈ R := by
    change p ∈ Rectangle z w
    rw [Rectangle,mem_reProdIm,uIcc_of_le (by dsimp [z,w]; linarith),uIcc_of_le (by dsimp [z,w]; linarith)]
    exact ⟨⟨by dsimp [z]; linarith,hr₂⟩,hi.le,by dsimp [w]; linarith⟩
  have hzero : cleared X p = 0 := by rw [cleared_value hp1,hz,mul_zero]
  have inD : p ∈ D.support := by
    change MeromorphicOn.divisor (cleared X) R p ≠ 0
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hfR hpR, ← Nat.cast_analyticOrderNatAt (fin p)]
    have h := (hfR p hpR).analyticOrderAt_ne_zero.mpr hzero
    rw [← Nat.cast_analyticOrderNatAt (fin p)] at h
    simpa using h
  obtain ⟨lo,up,left⟩ := hd p inD
  simp only [RectangleBorder,mem_union,mem_reProdIm,mem_singleton_iff] at hp
  rcases hp with (((h|h)|h)|h)
  · exact lo h.2.symm
  · exact left (by linarith [h.1])
  · exact up (by linarith [h.2])
  · have right := detector_right X p.im
    have eq : p = 4 + p.im*I := by apply Complex.ext <;> simp [h.1]
    rw [← eq,hz] at right; norm_num at right

/-- Full perturbed rectangle bound with the stage-2 count and no good-height hypothesis. -/
theorem ingham_rectangle (X : ℕ) {a σ T : ℝ} (ha : 1/2 ≤ a) (has : a ≤ σ) (hs : σ ≤ 1) (hT : 2 ≤ T) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
    2*Real.pi*((σ-(a-e))*(zeroCount σ T : ℝ)) ≤
      (∫ t in e..(T+e), Real.log ‖detector (mollifier X) ((a-e:ℝ)+t*I)‖) -
      (∫ t in e..(T+e), Real.log ‖detector (mollifier X) (4+t*I)‖) +
      (2*Real.log (100*(10+(T+e))^6*(1+X)^2)/Real.log (30/29)+3)*Real.pi*(4-(a-e)) := by
  have low : ∀ᶠ e in 𝓝[>] (0:ℝ), zeroRegion σ e = ∅ := by
    have hall : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ p ∈ zeroRegion σ T, e < p.im := by
      apply (zeroRegion_finite σ T).eventually_all.mpr
      intro p hp
      exact (eventually_lt_nhds hp.2.2.1).filter_mono nhdsWithin_le_nhds
    filter_upwards [hall,(eventually_lt_nhds (show 0 < T by linarith)).filter_mono nhdsWithin_le_nhds] with e h hET
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨hz,hσ,hp,ht⟩
    exact (h p ⟨hz,hσ,hp,ht.trans hET.le⟩).not_ge ht
  have top : ∀ᶠ e in 𝓝[>] (0:ℝ), zeroRegion σ (T+e) = zeroRegion σ T := by
    have h := upper_edge_stable σ T
    have tr : Tendsto (fun e : ℝ => T+e) (𝓝[>] 0) (𝓝[>] T) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · exact (show ContinuousAt (fun e : ℝ => T+e) 0 by fun_prop).continuousWithinAt.tendsto |> (by simpa using ·)
      · filter_upwards [self_mem_nhdsWithin] with e he
        change T < T + e
        exact lt_add_of_pos_right _ (show 0 < e from he)
    exact tr.eventually (h.mono fun _ hh => hh.1)
  filter_upwards [detector_good X (has.trans hs) (by linarith : 0 < T),low,top,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/8)).filter_mono nhdsWithin_le_nhds] with e good hlow htop he he'
  change 0 < e at he
  obtain ⟨B,U,hm,hlog,hcount⟩ := detector_count (M := mollifier X) (by linarith : a-e ≤ σ)
    (by norm_num : (1:ℝ) ≤ 4) (by linarith) he (by linarith : e ≤ T+e) (fun p _ => mollifier_analytic X p) good
  have herr := detector_horizontal_error X (by linarith : 3/8 ≤ a-e) (by linarith) he (by linarith : e ≤ T+e) hm hlog
  have bot : zeroCount σ e = 0 := by simp [zeroCount,hlow]
  have ceil : zeroCount σ (T+e) = zeroCount σ T := by simp [zeroCount,htop]
  rw [bot,ceil,Nat.cast_zero,sub_zero] at hcount
  push_cast at hcount ⊢
  linarith [(abs_le.mp herr).2]

end Ingham
