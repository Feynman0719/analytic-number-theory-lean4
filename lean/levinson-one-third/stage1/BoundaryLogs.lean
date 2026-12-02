import Formula
import JensenEdge
import Mathlib.Tactic
noncomputable section
open Complex Set MeasureTheory MeromorphicOn
open scoped Interval Topology
namespace Levinson

/-- The logarithmic mean on a nonvanishing edge, with the interval length retained. -/
theorem log_edge_le {u v : ℝ} (huv : u < v) {q : ℝ → ℝ}
    (hc : ContinuousOn q (Icc u v)) (hp : ∀ t ∈ Icc u v, 0 < q t)
    {m : ℝ} (hm : 0 < m) (hmean : (∫ t in u..v, q t) ≤ (v-u)*m) :
    (∫ t in u..v, Real.log (q t)) ≤ (v-u)*Real.log m := by
  have hq := hc.intervalIntegrable_of_Icc huv.le (μ := volume)
  have hlog := (hc.log (fun t ht ↦ (hp t ht).ne')).intervalIntegrable_of_Icc huv.le (μ := volume)
  have upper (t : ℝ) (ht : t ∈ Icc u v) : Real.log (q t) ≤ q t / m - 1 + Real.log m := by
    have H := Real.log_le_sub_one_of_pos (div_pos (hp t ht) hm)
    rw [Real.log_div (hp t ht).ne' hm.ne'] at H
    linarith
  have h₁ := (hq.div_const m).sub (intervalIntegrable_const (c := (1:ℝ)))
  have H := intervalIntegral.integral_mono_on huv.le hlog
    (h₁.add (intervalIntegrable_const (c := Real.log m))) upper
  rw [intervalIntegral.integral_add h₁ intervalIntegrable_const,
    intervalIntegral.integral_sub (hq.div_const m) intervalIntegrable_const,
    intervalIntegral.integral_div] at H
  have bound := (div_le_iff₀ hm).mpr hmean
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at H
  linarith

/-- The geometric mean bound on the left side of the actual Littlewood rectangle. -/
theorem littlewood_bound {f : ℂ → ℂ} {a b u v m : ℝ}
    (hab : a ≤ b) (huv : u < v) (hu : 0 < u)
    (hf : AnalyticOnNhd ℂ f (Rectangle ⟨a,u⟩ ⟨b,v⟩))
    (ho : ∀ p ∈ Rectangle ⟨a,u⟩ ⟨b,v⟩, meromorphicOrderAt f p ≠ ⊤)
    (hn : ∀ p ∈ RectangleBorder ⟨a,u⟩ ⟨b,v⟩, f p ≠ 0)
    (hm : 0 < m) (he : (∫ t in u..v, ‖f (a+t*I)‖^2) ≤ (v-u)*m)
    (S₁ S₂ : Finset ℝ)
    (h₁ : ∀ x ∈ Icc a b, (f (x+u*I)).re = 0 → x ∈ S₁)
    (h₂ : ∀ x ∈ Icc a b, (f (x+v*I)).re = 0 → x ∈ S₂)
    (hr : ∀ t ∈ Icc u v, 0 < (f (b+t*I)).re) :
    2*Real.pi*(∑ p ∈ (divisor_support_rectangle_finite f ⟨a,u⟩ ⟨b,v⟩).toFinset,
      (p.re-a)*((MeromorphicOn.divisor f (Rectangle ⟨a,u⟩ ⟨b,v⟩) p : ℤ):ℝ)) ≤
      (v-u)/2 * Real.log m - (∫ t in u..v, Real.log ‖f (b+t*I)‖) +
      ((S₁.card + S₂.card + 3 : ℝ)*Real.pi)*(b-a) := by
  obtain ⟨B,U,hmat,hbu,heq⟩ := Ingham.littlewood_formula hab huv.le hu hf ho hn
  have bd := Ingham.boundary_error_crossings hab huv.le hmat hbu S₁ S₂ ∅ h₁ h₂
    (fun t ht eq ↦ False.elim ((hr t ht).ne' eq))
  have edge (t : ℝ) (ht : t ∈ Icc u v) : (a+t*I : ℂ) ∈ RectangleBorder ⟨a,u⟩ ⟨b,v⟩ :=
    Or.inl (Or.inl (Or.inr (by simpa [Complex.mem_reProdIm,uIcc_of_le huv.le] using ht)))
  have hc : ContinuousOn (fun t : ℝ ↦ ‖f (a+t*I)‖) (Icc u v) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.norm
    exact (hf _ (rectangleBorder_subset_rectangle _ _ (edge t ht))).continuousAt.comp (f := fun t : ℝ ↦ (a+t*I : ℂ))
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ (a+t*I : ℂ)) t)
  have hp (t : ℝ) (ht : t ∈ Icc u v) := norm_pos_iff.mpr (hn _ (edge t ht))
  have hh := log_edge_le (q := fun t : ℝ ↦ ‖f (a+t*I)‖^2) huv (hc.pow 2) (fun t ht ↦ pow_pos (hp t ht) 2) hm he
  simp only [Real.log_pow, Nat.cast_ofNat, intervalIntegral.integral_const_mul] at hh
  simp only [Finset.card_empty, Nat.cast_zero, add_zero] at bd
  linarith [le_abs_self ((∫ x in a..b, (U x).im) - ∫ x in a..b, (B x).im)]

/-- Every zero of the first factor on or right of the critical line pays the
full horizontal distance, even when the second factor also vanishes there. -/
theorem weighted_product_count {g ψ : ℂ → ℂ} {a b u v : ℝ}
    (hab : a ≤ b) (ha : a ≤ 1/2)
    (hg : AnalyticOnNhd ℂ g (Rectangle ⟨a,u⟩ ⟨b,v⟩))
    (hm : AnalyticOnNhd ℂ ψ (Rectangle ⟨a,u⟩ ⟨b,v⟩))
    (p₀ : ℂ) (hp₀ : p₀ ∈ Rectangle ⟨a,u⟩ ⟨b,v⟩) (hn : (g * ψ) p₀ ≠ 0) :
    (1/2-a) * (∑ p ∈ ((divisor_support_rectangle_finite g ⟨a,u⟩ ⟨b,v⟩).toFinset.filter
        (fun p ↦ 1/2 ≤ p.re)), (analyticOrderNatAt g p : ℝ)) ≤
      ∑ p ∈ (divisor_support_rectangle_finite (g*ψ) ⟨a,u⟩ ⟨b,v⟩).toFinset,
        (p.re-a)*((MeromorphicOn.divisor (g*ψ) (Rectangle ⟨a,u⟩ ⟨b,v⟩) p : ℤ):ℝ) := by
  classical
  let z : ℂ := ⟨a,u⟩
  let w : ℂ := ⟨b,v⟩
  let K := Rectangle z w
  let D (f : ℂ → ℂ) := (divisor_support_rectangle_finite f z w).toFinset
  have hk : IsPreconnected K := by
    change IsPreconnected (Rectangle z w)
    rw [Rectangle, segment_reProdIm_segment_eq_convexHull]
    exact (convex_convexHull ..).isPreconnected
  have hf : AnalyticOnNhd ℂ (g*ψ) K := hg.mul hm
  have fin {p} (hp : p ∈ K) : analyticOrderAt (g*ψ) p ≠ ⊤ :=
    hf.analyticOrderAt_ne_top_of_isPreconnected hk hp₀ hp
      (by rw [(hf _ hp₀).analyticOrderAt_eq_zero.mpr hn]; simp)
  have hsum {p} (hp : p ∈ K) : analyticOrderNatAt g p ≤ analyticOrderNatAt (g*ψ) p := by
    rw [analyticOrderNatAt_mul (hg _ hp) (hm _ hp)
      (fun h ↦ fin hp (analyticOrderAt_mul_eq_top_of_left h))
      (fun h ↦ fin hp (analyticOrderAt_mul_eq_top_of_right h))]
    omega
  have inside {f p} (h : p ∈ D f) : p ∈ K :=
    (MeromorphicOn.divisor f K).supportWithinDomain ((divisor_support_rectangle_finite f z w).mem_toFinset.mp h)
  have ord {p} (hp : p ∈ K) : MeromorphicOn.divisor (g*ψ) K p =
      (analyticOrderNatAt (g*ψ) p : ℤ) := by
    rw [AnalyticOnNhd.divisor_apply hf hp, ← Nat.cast_analyticOrderNatAt (fin hp)]; simp
  have inc {p} (hp : p ∈ D g) : p ∈ D (g*ψ) := by
    have mem := inside hp
    have h := (divisor_support_rectangle_finite g z w).mem_toFinset.mp hp
    change MeromorphicOn.divisor g K p ≠ 0 at h
    rw [AnalyticOnNhd.divisor_apply hg mem, ← Nat.cast_analyticOrderNatAt
      (fun e ↦ fin mem (analyticOrderAt_mul_eq_top_of_left e))] at h
    apply (divisor_support_rectangle_finite (g*ψ) z w).mem_toFinset.mpr
    change MeromorphicOn.divisor (g*ψ) K p ≠ 0
    rw [ord mem]
    simp at h ⊢
    exact (Nat.pos_of_ne_zero h |>.trans_le (hsum mem)).ne'
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (g := fun p : ℂ ↦ (p.re-a) * ((MeromorphicOn.divisor (g*ψ) K p : ℤ) : ℝ)) ?_)
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun p hp ↦ inc (Finset.mem_filter.mp hp).1
    · intro p hp _
      have hpr := inside hp
      have re : p.re ∈ Icc a b := (uIcc_of_le hab) ▸ hpr.1
      exact mul_nonneg (sub_nonneg.mpr re.1) (by exact_mod_cast AnalyticOnNhd.divisor_nonneg hf p)
  · intro p hp
    obtain ⟨hD,hr⟩ := Finset.mem_filter.mp hp
    rw [ord (inside hD)]
    exact mul_le_mul (by linarith) (by exact_mod_cast hsum (inside hD)) (by positivity) (by linarith)
/-- Move three sides by the same positive epsilon. The limiting height convention
includes u and excludes v, for the fixed function on this block. -/
theorem good_block_rectangles {f : ℂ → ℂ} {a b u v δ : ℝ} (hδ : 0 < δ) (hab : a ≤ b) (huv : u ≤ v)
    (hf : AnalyticOnNhd ℂ f (Rectangle ⟨a-δ,u-1⟩ ⟨b,v+1⟩))
    (hr : ∀ t ∈ Icc (u-1) (v+1), f ⟨b,t⟩ ≠ 0) :
    ∀ᶠ e in nhdsWithin (0:ℝ) (Ioi 0),
      (∀ p ∈ RectangleBorder ⟨a-e,u-e⟩ ⟨b,v-e⟩, f p ≠ 0) ∧
      ∀ p : ℂ, f p = 0 → (p ∈ Rectangle ⟨a-e,u-e⟩ ⟨b,v-e⟩ ↔
        a ≤ p.re ∧ p.re ≤ b ∧ u ≤ p.im ∧ p.im < v) := by
  classical
  let K := Rectangle (⟨a-δ,u-1⟩:ℂ) ⟨b,v+1⟩
  let S := (divisor_support_rectangle_finite f ⟨a-δ,u-1⟩ ⟨b,v+1⟩).toFinset
  have hx : a-δ ≤ b := by linarith
  have hy : u-1 ≤ v+1 := by linarith
  have hp₀ : (⟨b,u⟩:ℂ) ∈ K := by
    simp only [K,Rectangle,mem_reProdIm,uIcc_of_le hx,uIcc_of_le hy,mem_Icc]
    exact ⟨⟨hx,le_rfl⟩,by linarith,by linarith⟩
  have hk : IsPreconnected K := by
    change IsPreconnected (Rectangle _ _)
    rw [Rectangle,segment_reProdIm_segment_eq_convexHull]
    exact (convex_convexHull ..).isPreconnected
  have mem {p : ℂ} (hp : p ∈ K) (hz : f p = 0) : p ∈ S := by
    have ne := hf.analyticOrderAt_ne_top_of_isPreconnected hk hp₀ hp
      (by rw [(hf _ hp₀).analyticOrderAt_eq_zero.mpr (hr u ⟨by linarith,by linarith⟩)]; simp)
    apply (divisor_support_rectangle_finite f _ _).mem_toFinset.mpr
    change MeromorphicOn.divisor f K p ≠ 0
    rw [AnalyticOnNhd.divisor_apply hf hp, ← Nat.cast_analyticOrderNatAt ne]
    simp only [ENat.map_natCast,WithTop.untop₀_coe,Nat.cast_ne_zero]
    exact fun h ↦ (by simpa [← Nat.cast_analyticOrderNatAt ne,h] using
      ((hf p hp).analyticOrderAt_eq_zero.not.mpr (not_not_intro hz)))
  have small {d : ℝ} (hd : 0 < d) : ∀ᶠ e in nhdsWithin (0:ℝ) (Ioi 0), e < d :=
    (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds
  have sep : ∀ᶠ e in nhdsWithin (0:ℝ) (Ioi 0), ∀ p ∈ S,
      (p.re < a → e < a-p.re) ∧ (p.im < u → e < u-p.im) ∧ (p.im < v → e < v-p.im) := by
    apply S.finite_toSet.eventually_all.mpr
    intro p _
    have near {y x : ℝ} : ∀ᶠ e in nhdsWithin (0:ℝ) (Ioi 0), x < y → e < y-x := by
      by_cases h : x < y
      · exact (small (sub_pos.mpr h)).mono fun _ he _ ↦ he
      · exact Filter.Eventually.of_forall fun _ hx ↦ (h hx).elim
    exact near.and (near.and near)
  filter_upwards [sep,small zero_lt_one,small hδ,self_mem_nhdsWithin] with e hed he₁ heδ he₀
  change 0 < e at he₀
  have heab : a-e ≤ b := by linarith
  have heuv : u-e ≤ v-e := by linarith
  have rect {p : ℂ} : p ∈ Rectangle ⟨a-e,u-e⟩ ⟨b,v-e⟩ ↔
      (a-e ≤ p.re ∧ p.re ≤ b) ∧ (u-e ≤ p.im ∧ p.im ≤ v-e) := by
    simp only [Rectangle,mem_reProdIm,uIcc_of_le heab,uIcc_of_le heuv,mem_Icc]
  have big {p : ℂ} (h₁ : a-δ ≤ p.re) (h₂ : p.re ≤ b) (h₃ : u-1 ≤ p.im) (h₄ : p.im ≤ v+1) :
      p ∈ K := by
    simpa only [K,Rectangle,mem_reProdIm,uIcc_of_le hx,uIcc_of_le hy,mem_Icc] using
      And.intro (And.intro h₁ h₂) (And.intro h₃ h₄)
  have inner {p : ℂ} (hz : f p = 0) (hp : p ∈ Rectangle ⟨a-e,u-e⟩ ⟨b,v-e⟩) :
      a ≤ p.re ∧ p.re < b ∧ u ≤ p.im ∧ p.im < v-e := by
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := rect.mp hp
    have hK := big (by linarith) h₂ (by linarith) (by linarith)
    obtain ⟨ha,hu,ht⟩ := hed p (mem hK hz)
    have hne : p.re ≠ b := fun e' ↦ hr p.im ⟨by linarith,by linarith⟩ (by simpa only [← e'] using hz)
    exact ⟨by by_contra! h; linarith [ha h],lt_of_le_of_ne h₂ hne,
      by by_contra! h; linarith [hu h],by linarith [ht (by linarith)]⟩
  constructor
  · intro p hp hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := inner hz (rectangleBorder_subset_rectangle _ _ hp)
    simp only [RectangleBorder,mem_union,mem_reProdIm,mem_singleton_iff] at hp
    rcases hp with (((h|h)|h)|h)
    · linarith [h.2]
    · linarith [h.1]
    · linarith [h.2]
    · linarith [h.1]
  · intro p hz
    constructor
    · intro h
      obtain ⟨h₁,h₂,h₃,h₄⟩ := inner hz h
      exact ⟨h₁,h₂.le,h₃,by linarith⟩
    · rintro ⟨h₁,h₂,h₃,h₄⟩
      have he := (hed p (mem (big (by linarith) h₂ (by linarith) (by linarith)) hz)).2.2 h₄
      exact rect.mpr ⟨⟨by linarith,h₂⟩,by linarith,by linarith⟩
open scoped ComplexConjugate
/-- Schwarz symmetrization turns the zeros of the real part on a horizontal
edge into complex zeros detectable by the cached disk Jensen estimate. -/
theorem horizontal_crossings {f : ℂ → ℂ} {a b r R M m : ℝ}
    (hr : 0 < r) (hR : r < R) (hw : b-a ≤ r) (hM : 1 ≤ M) (hm : 0 < m)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (b:ℂ) R))
    (hb : m ≤ (f b).re) (bd : ∀ z ∈ Metric.sphere (b:ℂ) R, ‖f z‖ ≤ M) :
    ∃ S : Finset ℝ, (∀ x ∈ Set.Icc a b, (f x).re = 0 → x ∈ S) ∧
      (S.card : ℝ) ≤ Real.log (M/m)/Real.log (R/r) := by
  let g := fun z ↦ (f z + conj (f (conj z)))/2
  have conjDist (z : ℂ) : dist (conj z) (b:ℂ) = dist z (b:ℂ) := by
    rw [dist_eq_norm,dist_eq_norm, ← Complex.conj_ofReal b,← map_sub,RCLike.norm_conj]
    simp
  have ga : AnalyticOnNhd ℂ g (Metric.closedBall (b:ℂ) R) := by
    intro z hz
    have hz' : conj z ∈ Metric.closedBall (b:ℂ) R := by simpa [Metric.mem_closedBall,conjDist] using hz
    have ev := Complex.analyticAt_iff_eventually_differentiableAt.mp (hf _ hz')
    have pull : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f (conj w) :=
      (Complex.continuous_conj.tendsto z).eventually ev
    have reg : AnalyticAt ℂ ((starRingEnd ℂ) ∘ f ∘ (starRingEnd ℂ)) z :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr (pull.mono
        (fun _ hh ↦ differentiableAt_conj_conj_iff.mpr hh))
    exact ((hf _ hz).add reg).div analyticAt_const two_ne_zero
  have realv (x : ℝ) : g x = ((f x).re : ℂ) := by
    simp only [g,Complex.conj_ofReal,Complex.add_conj]; push_cast; ring
  have normg : ‖g b‖ = |(f b).re| := by rw [realv,Complex.norm_real,Real.norm_eq_abs]
  have lo : m ≤ ‖g b‖ := by rw [normg,abs_of_nonneg (hm.le.trans hb)]; exact hb
  obtain ⟨S,hS,hcard⟩ := Ingham.edge_crossings_of_disk (f := fun x ↦ f x) hr hR hM hw ga
    (norm_pos_iff.mp (hm.trans_le lo)) (fun z hz ↦ by
      have h' := bd (conj z) (by rw [Metric.mem_sphere,conjDist]; exact hz)
      change ‖(f z+conj (f (conj z)))/2‖ ≤ _
      rw [norm_div,Complex.norm_ofNat]
      exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
        have h := norm_add_le (f z) (conj (f (conj z)))
        rw [RCLike.norm_conj] at h; linarith [bd z hz])) (fun x _ hx ↦ by simp [realv,hx])
  exact ⟨S,hS,hcard.trans (div_le_div_of_nonneg_right (Real.log_le_log
    (div_pos (by linarith) (hm.trans_le lo)) (div_le_div_of_nonneg_left (by linarith) hm lo))
    (Real.log_nonneg ((one_le_div hr).mpr hR.le)))⟩
/-- Variation of argument along an oriented straight segment. The rotated
reference direction is fixed along that segment. -/
theorem straight_edge_argument {a b : ℝ} (hab : a ≤ b) {f : ℂ → ℂ} {p : ℝ → ℂ} {v k : ℂ}
    (hk : k ≠ 0) (dp : ∀ t, HasDerivAt p v t)
    (hf : ∀ t ∈ Set.Icc a b, AnalyticAt ℂ f (p t) ∧ f (p t) ≠ 0)
    (S : Finset ℝ) (hs : ∀ t ∈ Set.Icc a b, (k*f (p t)).re = 0 → t ∈ S) :
    |(∫ t in a..b, v * logDeriv f (p t)).im| ≤ (S.card+1:ℝ)*Real.pi := by
  let q := fun t ↦ v * logDeriv f (p t)
  have hc : ContinuousOn q (Set.Icc a b) := fun t ht ↦ (continuousAt_const.mul
    (((hf t ht).1.deriv.div (hf t ht).1 (hf t ht).2).continuousAt.comp (dp t).continuousAt)).continuousWithinAt
  have df (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun x ↦ k*f (p x)) (q t*(k*f (p t))) t := by
    have comp := ((hf t ht).1.differentiableAt.hasDerivAt.scomp t (dp t)).const_mul k
    change HasDerivAt (fun x : ℝ ↦ k*f (p x)) (k*(v*deriv f (p t))) t at comp
    have hn := (hf t ht).2
    have id : q t*(k*f (p t)) = k*(v*deriv f (p t)) := by dsimp only [q,logDeriv_apply]; field_simp
    rw [id]; exact comp
  obtain ⟨phase,_,hP⟩ := Ingham.edge_log_exists hab (Set.left_mem_Icc.mpr hab)
    (exp_log (mul_ne_zero hk (hf a (Set.left_mem_Icc.mpr hab)).2)) df hc
  have integ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ (hP t (Set.uIcc_of_le hab ▸ ht)).1) (hc.intervalIntegrable_of_Icc hab)
  change |(∫ t in a..b,q t).im| ≤ _
  rw [integ,Complex.sub_im]
  exact Ingham.phase_oscillation (fun t ht ↦ (hP t ht).1.continuousAt.continuousWithinAt) S
    (fun t ht h ↦ hs t ht ((hP t ht).2 ▸ h)) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
/-- With common heights, the critical half-rectangle carries exactly the
restriction of the large rectangle's divisor to Re >= 1/2. -/
theorem nested_product_count {g ψ : ℂ → ℂ} {a b u v : ℝ}
    (ha : a ≤ 1/2) (hb : 1/2 ≤ b)
    (hg : AnalyticOnNhd ℂ g (Rectangle ⟨a,u⟩ ⟨b,v⟩))
    (hm : AnalyticOnNhd ℂ ψ (Rectangle ⟨a,u⟩ ⟨b,v⟩))
    (p₀ : ℂ) (hp₀ : p₀ ∈ Rectangle ⟨a,u⟩ ⟨b,v⟩) (hn : (g*ψ) p₀ ≠ 0) :
    (1/2-a)*(∑ p ∈ (divisor_support_rectangle_finite g ⟨1/2,u⟩ ⟨b,v⟩).toFinset,
      ((MeromorphicOn.divisor g (Rectangle ⟨1/2,u⟩ ⟨b,v⟩) p : ℤ):ℝ)) ≤
      ∑ p ∈ (divisor_support_rectangle_finite (g*ψ) ⟨a,u⟩ ⟨b,v⟩).toFinset,
        (p.re-a)*((MeromorphicOn.divisor (g*ψ) (Rectangle ⟨a,u⟩ ⟨b,v⟩) p : ℤ):ℝ) := by
  classical
  let K (c : ℝ) := Rectangle (⟨c,u⟩:ℂ) ⟨b,v⟩
  let D (c : ℝ) := (divisor_support_rectangle_finite g ⟨c,u⟩ ⟨b,v⟩).toFinset
  have membership {p : ℂ} : p ∈ K (1/2) ↔ p ∈ K a ∧ 1/2 ≤ p.re := by
    simp only [K,Rectangle,Complex.mem_reProdIm,Set.uIcc_of_le hb,Set.uIcc_of_le (ha.trans hb),Set.mem_Icc]
    grind
  have sub : K (1/2) ⊆ K a := fun _ hp ↦ (membership.mp hp).1
  have connected : IsPreconnected (K a) := by
    change IsPreconnected (Rectangle _ _)
    rw [Rectangle,segment_reProdIm_segment_eq_convexHull]
    exact (convex_convexHull ..).isPreconnected
  have reg {p : ℂ} (hp : p ∈ K a) : analyticOrderAt g p ≠ ⊤ :=
    hg.analyticOrderAt_ne_top_of_isPreconnected connected hp₀ hp (by
      rw [(hg _ hp₀).analyticOrderAt_eq_zero.mpr (left_ne_zero_of_mul hn)]; simp)
  have div {k} (hk : K k ⊆ K a) {p} (hp : p ∈ K k) :
      MeromorphicOn.divisor g (K k) p = (analyticOrderNatAt g p:ℤ) := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hg.mono hk) hp,← Nat.cast_analyticOrderNatAt (reg (hk hp))]; simp
  have inside {k p} (hp : p ∈ D k) : p ∈ K k := (MeromorphicOn.divisor g (K k)).supportWithinDomain
    ((divisor_support_rectangle_finite g _ _).mem_toFinset.mp hp)
  have ds {k} (hk : K k ⊆ K a) {p} : p ∈ D k ↔ p ∈ K k ∧ analyticOrderNatAt g p ≠ 0 := by
    constructor
    · intro hp
      have h := (divisor_support_rectangle_finite g _ _).mem_toFinset.mp hp
      change MeromorphicOn.divisor g (K k) p ≠ 0 at h
      rw [div hk (inside hp),Nat.cast_ne_zero] at h
      exact ⟨inside hp,h⟩
    · rintro ⟨hp,h⟩
      apply (divisor_support_rectangle_finite g _ _).mem_toFinset.mpr
      change MeromorphicOn.divisor g (K k) p ≠ 0
      rwa [div hk hp,Nat.cast_ne_zero]
  have eq : (D a).filter (fun p ↦ 1/2 ≤ p.re) = D (1/2) := by
    ext p; rw [Finset.mem_filter,ds Set.Subset.rfl,ds sub,membership]; tauto
  have H := weighted_product_count (ha.trans hb) ha hg hm p₀ hp₀ hn
  change (1/2-a)*(∑ p ∈ (D a).filter _, (analyticOrderNatAt g p:ℝ)) ≤ _ at H
  rw [eq] at H
  apply H.trans_eq' ?_
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [div sub (inside hp)]
  simp
/-- Ordinary half-strip count and the shifted logarithmic integral, on the same
two horizontal cuts, with an explicit weight for every counted zero. -/
theorem littlewood_count {g ψ : ℂ → ℂ} {a b u v m : ℝ}
    (ha : a ≤ 1/2) (hb : 1/2 ≤ b) (huv : u < v) (hu : 0 < u)
    (hg : AnalyticOnNhd ℂ g (Rectangle ⟨a,u⟩ ⟨b,v⟩))
    (hψ : AnalyticOnNhd ℂ ψ (Rectangle ⟨a,u⟩ ⟨b,v⟩))
    (hbd : ∀ p ∈ RectangleBorder ⟨a,u⟩ ⟨b,v⟩, (g*ψ) p ≠ 0)
    (hm : 0 < m) (he : (∫ t in u..v, ‖(g*ψ) (a+t*I)‖^2) ≤ (v-u)*m)
    (S₁ S₂ : Finset ℝ)
    (h₁ : ∀ x ∈ Icc a b, ((g*ψ) (x+u*I)).re = 0 → x ∈ S₁)
    (h₂ : ∀ x ∈ Icc a b, ((g*ψ) (x+v*I)).re = 0 → x ∈ S₂)
    (hr : ∀ t ∈ Icc u v, 0 < ((g*ψ) (b+t*I)).re) :
    (1/2-a)*(2*Real.pi*(∑ p ∈ (divisor_support_rectangle_finite g ⟨1/2,u⟩ ⟨b,v⟩).toFinset,
      ((MeromorphicOn.divisor g (Rectangle ⟨1/2,u⟩ ⟨b,v⟩) p : ℤ):ℝ))) ≤
      (v-u)/2*Real.log m - (∫ t in u..v,Real.log ‖(g*ψ) (b+t*I)‖) +
        ((S₁.card+S₂.card+3:ℝ)*Real.pi)*(b-a) := by
  let z : ℂ := ⟨a,u⟩
  let w : ℂ := ⟨b,v⟩
  have hz : z ∈ RectangleBorder z w := Or.inl (Or.inl (Or.inl ⟨left_mem_uIcc,rfl⟩))
  have hp := rectangleBorder_subset_rectangle z w hz
  have reg : AnalyticOnNhd ℂ (g*ψ) (Rectangle z w) := hg.mul hψ
  have connected : IsPreconnected (Rectangle z w) := by
    rw [Rectangle,segment_reProdIm_segment_eq_convexHull]; exact (convex_convexHull ..).isPreconnected
  have finiteO {p : ℂ} (h : p ∈ Rectangle z w) : meromorphicOrderAt (g*ψ) p ≠ ⊤ := by
    have ho := reg.analyticOrderAt_ne_top_of_isPreconnected connected hp h (by
      rw [(reg z hp).analyticOrderAt_eq_zero.mpr (hbd z hz)]; simp)
    rw [(reg _ h).meromorphicOrderAt_eq,← Nat.cast_analyticOrderNatAt ho]; simp
  have weighted := nested_product_count ha hb hg hψ z hp (hbd z hz)
  have outer := littlewood_bound (ha.trans hb) huv hu reg (fun _ h ↦ finiteO h) hbd hm he S₁ S₂ h₁ h₂ hr
  linarith [mul_le_mul_of_nonneg_left weighted (by positivity : 0 ≤ 2*Real.pi)]
/-- A fixed translated Jensen disk at 3/2. The same estimate applies when
the two horizontal cuts are chosen after X has been fixed. -/
theorem strip_crossings {f : ℂ → ℂ} {X t a M m : ℝ} (hX : 4 ≤ X) (ht : X ≤ t) (ht' : t ≤ 2*X)
    (ha : 1/3 ≤ a) (hM : 1 ≤ M) (hm : 0 < m) (hc : m ≤ (f ((3/2:ℂ)+t*I)).re)
    (reg : ∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 3 → X/2 ≤ s.im → s.im ≤ 3*X → AnalyticAt ℂ f s)
    (bd : ∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 3 → X/2 ≤ s.im → s.im ≤ 3*X → ‖f s‖ ≤ M) :
    ∃ S : Finset ℝ, (∀ x ∈ Icc a (3/2), (f (x+t*I)).re = 0 → x ∈ S) ∧
      (S.card:ℝ) ≤ Real.log (M/m) / Real.log ((6/5)/(7/6)) := by
  let b : ℝ := 3/2
  let φ := fun z : ℂ ↦ z+t*I
  have inStrip {z : ℂ} (hz : z ∈ Metric.closedBall (b:ℂ) (6/5)) :
      1/4 ≤ (φ z).re ∧ (φ z).re ≤ 3 ∧ X/2 ≤ (φ z).im ∧ (φ z).im ≤ 3*X := by
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    have realbd := abs_le.mp ((abs_re_le_norm (z-(b:ℂ))).trans hz)
    have imbd := abs_le.mp ((abs_im_le_norm (z-(b:ℂ))).trans hz)
    simp only [sub_re,sub_im,ofReal_re,ofReal_im,sub_zero,b] at realbd imbd
    simp [φ,Complex.add_re,Complex.add_im]
    exact ⟨by linarith [realbd.1],by linarith [realbd.2],by linarith [imbd.1],by linarith [imbd.2]⟩
  apply horizontal_crossings (f := fun z ↦ f (φ z)) (b := b) (r := 7/6) (R := 6/5)
    (by norm_num) (by norm_num) (by dsimp [b]; linarith) hM hm
  · intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := inStrip hz
    exact (reg _ h₁ h₂ h₃ h₄).comp (analyticAt_id.add analyticAt_const)
  · simpa [b,φ] using hc
  · intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := inStrip (Metric.sphere_subset_closedBall hz)
    exact bd _ h₁ h₂ h₃ h₄
/-- Continuity of the square mean integrand uniformly in ordinate on one
fixed block. The horizontal displacement and additive perturbation are independent. -/
theorem left_square_stable {F J : ℂ → ℂ} {a u v η : ℝ} (hη : 0 < η)
    (hF : ∀ t ∈ Icc u v, ContinuousAt F ((a:ℂ)+t*I))
    (hJ : ∀ t ∈ Icc u v, ContinuousAt J ((a:ℂ)+t*I)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d e : ℝ, |d| < δ → |e| < δ → ∀ t ∈ Icc u v,
      ‖F ((a-d:ℝ)+t*I) + (e:ℂ)*J ((a-d:ℝ)+t*I)‖^2 ≤ ‖F ((a:ℂ)+t*I)‖^2 + η := by
  let p := fun (x : (ℝ×ℝ)×ℝ) ↦ (((a-x.1.1:ℝ):ℂ)+(x.2:ℂ)*I)
  let q := fun (x : (ℝ×ℝ)×ℝ) ↦ ((a:ℂ)+(x.2:ℂ)*I)
  have ev : ∀ᶠ h : ℝ×ℝ in 𝓝 (0,0), ∀ t ∈ Icc u v,
      ‖F (p (h,t))+(h.2:ℂ)*J (p (h,t))‖^2-‖F (q (h,t))‖^2 < η := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    let x : (ℝ×ℝ)×ℝ := ((0,0),t)
    have peq : p x = (a:ℂ)+t*I := by simp [p,x]
    have Fp := ((peq.symm ▸ hF t ht) : ContinuousAt F (p x)).comp (by dsimp [p]; fun_prop : ContinuousAt p x)
    have Jp := ((peq.symm ▸ hJ t ht) : ContinuousAt J (p x)).comp (by dsimp [p]; fun_prop : ContinuousAt p x)
    have Fq := (show ContinuousAt F (q x) from hF t ht).comp (f := q) (by dsimp [q]; fun_prop : ContinuousAt q x)
    have Ce : ContinuousAt (fun z : (ℝ×ℝ)×ℝ ↦ (z.1.2:ℂ)) x := by fun_prop
    have h := ((Fp.add (Ce.mul Jp)).norm.pow 2).sub (Fq.norm.pow 2)
    apply h.tendsto.eventually_lt_const
    simpa [p,q,x] using hη
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨δ,hδ,fun d e hd he t ht ↦ ?_⟩
  have close : dist (d,e) ((0:ℝ),(0:ℝ)) < δ := by simpa [Prod.dist_eq,Real.dist_eq] using And.intro hd he
  exact (sub_lt_iff_lt_add'.mp (hh close t ht)).le
/-- For an ordinary change in argument each horizontal edge can use its own
reference direction, chosen from its value at the right endpoint. -/
theorem strip_argument {f : ℂ → ℂ} {X t M m : ℝ} (hX : 4 ≤ X) (ht : X ≤ t) (ht' : t ≤ 2*X)
    (hM : 1 ≤ M) (hm : 0 < m) (hc : m ≤ ‖f ((3/2:ℂ)+t*I)‖)
    (reg : ∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 3 → X/2 ≤ s.im → s.im ≤ 3*X → AnalyticAt ℂ f s)
    (bd : ∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 3 → X/2 ≤ s.im → s.im ≤ 3*X → ‖f s‖ ≤ M)
    (hn : ∀ x ∈ Icc (1/2:ℝ) (3/2), f (x+t*I) ≠ 0) :
    |(HIntegral (logDeriv f) (1/2) (3/2) t).im| ≤
      (Real.log (M/m)/Real.log ((6/5)/(7/6))+1)*Real.pi := by
  let z := f ((3/2:ℂ)+t*I)
  let k := conj z/(‖z‖:ℂ)
  have nz : 0 < ‖z‖ := hm.trans_le hc
  have nk : ‖k‖=1 := by simp [k,nz.ne']
  have kz : (k*z).re = ‖z‖ := by
    rw [show k*z = (z*conj z)/(‖z‖:ℂ) by dsimp only [k]; ring,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [div_eq_mul_inv, pow_two,nz.ne']
  obtain ⟨S,hS,card⟩ := strip_crossings (f := fun s ↦ k*f s) hX ht ht' (a := 1/2) (by norm_num) hM hm
    (by change m ≤ (k*z).re; rwa [kz]) (fun s a b c d ↦ analyticAt_const.mul (reg s a b c d))
    (fun s a b c d ↦ by simpa [norm_mul,nk] using bd s a b c d)
  let p := fun x : ℝ ↦ (x:ℂ)+t*I
  have dp (x : ℝ) : HasDerivAt p 1 x := by
    simpa [p] using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((t:ℂ)*I)
  have ha := straight_edge_argument (by norm_num : (1/2:ℝ) ≤ 3/2) (k := k)
    (fun e ↦ by rw [e,norm_zero] at nk; norm_num at nk) dp (f := f)
    (fun x hx ↦ ⟨reg _ (by simp [p]; linarith [hx.1]) (by simp [p]; linarith [hx.2])
      (by simp [p]; linarith) (by simp [p]; linarith),hn x hx⟩) S hS
  simpa only [one_mul,HIntegral,p] using ha.trans
    (mul_le_mul_of_nonneg_right (add_le_add_left card 1) Real.pi_pos.le)
/-- Shrink the dyadic block by two units. The right edge stays in [X,2X]
even on the compact used to avoid exceptional ordinates. -/
theorem choose_inner_cuts {X a δ : ℝ} (hX : 4 ≤ X) (ha : 3/8 ≤ a) (ha' : a ≤ 1/2)
    (hδ : 0 < δ) {F : ℂ → ℂ}
    (reg : ∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 3 → X/2 ≤ s.im → s.im ≤ 3*X → AnalyticAt ℂ F s)
    (right : ∀ t ∈ Set.Icc X (2*X), F ((3/2:ℂ)+t*I) ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ d < δ ∧ d < 1/24 ∧
      (∀ p ∈ RectangleBorder ⟨a-d,X+1-d⟩ ⟨3/2,2*X-1-d⟩, F p ≠ 0) ∧
      riemannZeta ((1/2:ℂ)+(2*X-1-d:ℝ)*I) ≠ 0 := by
  let b : ℝ := 3/2
  let u := X+1
  let v := 2*X-1
  let f := riemannZeta*F
  have rr {p : ℂ} (hp : p ∈ Rectangle ⟨a-1/16,u-1⟩ ⟨b,v+1⟩) :
      1/4 ≤ p.re ∧ p.re ≤ 3 ∧ X ≤ p.im ∧ p.im ≤ 2*X := by
    have h₁ : p.re ∈ Icc (a-1/16) b := (uIcc_of_le (show a-1/16 ≤ b by dsimp [b]; linarith)) ▸ hp.1
    have h₂ : p.im ∈ Icc (u-1) (v+1) := (uIcc_of_le (show u-1 ≤ v+1 by dsimp [u,v]; linarith)) ▸ hp.2
    dsimp only [u,v,b] at *
    exact ⟨by linarith [h₁.1],by linarith [h₁.2],by linarith [h₂.1],by linarith [h₂.2]⟩
  have hf : AnalyticOnNhd ℂ f (Rectangle ⟨a-1/16,u-1⟩ ⟨b,v+1⟩) := by
    intro s hs
    obtain ⟨l,r,d,t⟩ := rr hs
    exact (analyticOn_riemannZeta s (fun e ↦ by rw [e,one_im] at d; linarith)).mul (reg _ l r (by linarith) (by linarith))
  have rc (t : ℝ) (ht : t ∈ Icc (u-1) (v+1)) : f ⟨b,t⟩ ≠ 0 := by
    have e : (⟨b,t⟩:ℂ) = ((3/2:ℂ)+t*I) := Complex.ext (by simp [b]) (by simp)
    have ht' : t ∈ Icc X (2*X) := by dsimp only [u,v] at ht; constructor <;> linarith [ht.1,ht.2]
    exact mul_ne_zero (riemannZeta_ne_zero_of_one_le_re (by norm_num [b])) (e ▸ right _ ht')
  have cut := good_block_rectangles (δ := 1/16) (by norm_num) (by dsimp [b]; linarith : a ≤ b)
    (by dsimp [u,v]; linarith : u ≤ v) hf rc
  have all : ∀ᶠ d in nhdsWithin (0:ℝ) (Ioi 0), 0 < d ∧ d < δ ∧ d < 1/24 ∧
      ∀ p ∈ RectangleBorder ⟨a-d,u-d⟩ ⟨b,v-d⟩, f p ≠ 0 := by
    filter_upwards [cut,(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1/24)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with d h h' h'' hd
    exact ⟨hd,h',h'',h.1⟩
  obtain ⟨d,hd,hδ',hs,hgood⟩ := all.exists
  refine ⟨d,hd,hδ',hs,fun p hp ↦ right_ne_zero_of_mul (hgood p hp),?_⟩
  let p := (1/2:ℂ)+(v-d:ℝ)*I
  have top : p ∈ RectangleBorder ⟨a-d,u-d⟩ ⟨b,v-d⟩ := by
    apply Or.inl (Or.inr ?_)
    norm_num [p,mem_reProdIm,uIcc_of_le (by dsimp [b]; linarith : a-d ≤ b),b] ; linarith
  exact left_ne_zero_of_mul (hgood p top)
end Levinson
