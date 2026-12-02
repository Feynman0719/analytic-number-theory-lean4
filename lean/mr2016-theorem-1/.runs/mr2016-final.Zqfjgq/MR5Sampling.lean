import MR5LogSmoothing

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Finset
namespace MR2016

lemma interval_cauchy_square {a b : ℝ} (ab : a<b) (g : ℝ → ℝ)
    (gi : IntervalIntegrable g volume a b) (si : IntervalIntegrable (fun t => g t^2) volume a b) :
    (∫ t in a..b,g t)^2 ≤ (b-a)*(∫ t in a..b,g t^2) := by
  let M := (∫ t in a..b,g t)/(b-a)
  have sign := intervalIntegral.integral_nonneg (μ := volume) ab.le (f := fun t => (g t-M)^2) (fun t _ => sq_nonneg _)
  have id (t : ℝ) : (g t-M)^2=g t^2-(2*M)*g t+M^2 := by ring
  simp_rw [id] at sign
  rw [intervalIntegral.integral_add (si.sub (gi.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub si (gi.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at sign
  dsimp [M] at sign
  field_simp [sub_ne_zero.mpr ab.ne'] at sign
  nlinarith only [sign,mul_self_pos.mpr (sub_ne_zero.mpr ab.ne'),sub_pos.mpr ab,
    mul_nonneg (sub_nonneg.mpr ab.le) (intervalIntegral.integral_nonneg (μ := volume) ab.le (f := fun t => g t^2) (fun _ _ => sq_nonneg _))]

lemma log_sample_overlap (X h : ℝ) (h1 : 1≤h) (hx : h≤X) (z : ℝ) :
    (((dyadicNaturals X).filter (fun n : ℕ => z∈Set.Ioc (Real.log n) (Real.log (n+h)))).card:ℝ)≤2*h := by
  let V := (dyadicNaturals X).filter (fun n : ℕ => z∈Set.Ioc (Real.log n) (Real.log (n+h)))
  change (V.card:ℝ)≤2*h
  by_cases nil : V=∅
  · rw [nil]; simp; linarith
  obtain ⟨n,m⟩ := Finset.nonempty_iff_ne_empty.mpr nil
  have xp : 0<X := by linarith
  have limits {n : ℕ} (m : n∈V) : X≤(n:ℝ) ∧ (n:ℝ)<Real.exp z ∧ Real.exp z≤n+h := by
    obtain ⟨dy,lo,hi⟩ := Finset.mem_filter.mp m
    have nn := ((mem_dyadic X xp.le n).mp dy).1
    exact ⟨nn,(Real.log_lt_iff_lt_exp (xp.trans_le nn)).mp lo,(Real.le_log_iff_exp_le (by linarith)).mp hi⟩
  have ref := limits m
  have lo : 0≤Real.exp z-h := by linarith [ref.1,ref.2.1]
  have sub : V⊆window (Real.exp z-h) h := by
    intro i hi; obtain ⟨_,a,b⟩ := limits hi
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith),Nat.le_floor (by linarith)⟩
  have c : (V.card:ℝ)≤((window (Real.exp z-h) h).card:ℝ) := by exact_mod_cast Finset.card_le_card sub
  linarith [(abs_le.mp (window_card lo h1)).2]

/-- Sample positive logarithmic integrals at all integer starts, with no
loss depending on the tolerance. -/
theorem sample_log_means {X h : ℝ} (h1 : 1≤h) (hx : h≤X) (g : ℝ → ℝ)
    (gi : ∀ a b : ℝ,IntervalIntegrable g volume a b) (gs : Integrable (fun t => g t^2)) :
    (∑ n ∈ dyadicNaturals X, ((X/h)*(∫ t in Real.log n..Real.log (n+h),g t))^2) ≤
      2*X*(∫ t : ℝ,g t^2) := by
  let W := dyadicNaturals X
  let I := fun n : ℕ => Set.Ioc (Real.log n) (Real.log (n+h))
  have xp : 0<X := by linarith
  have hp : 0<h := by linarith
  have A (n : ℕ) (m : n∈W) : 0<(n:ℝ) := xp.trans_le ((mem_dyadic X xp.le n).mp m).1
  have area (n : ℕ) (m : n∈W) : ((X/h)*(∫ t in Real.log n..Real.log (n+h),g t))^2 ≤ (X/h)*(∫ t in I n,g t^2) := by
    have np := A n m
    have Xn := ((mem_dyadic X xp.le n).mp m).1
    have lr := Real.log_lt_log np (show (n:ℝ)<n+h by linarith)
    have rat := interval_cauchy_square lr g (gi _ _) (gs.intervalIntegrable ..)
    have gap : Real.log (n+h)-Real.log n≤h/X := by
      rw [←Real.log_div (by linarith : (n:ℝ)+h≠0) np.ne']
      apply (Real.log_le_sub_one_of_pos (div_pos (by linarith) np)).trans
      have e : ((n:ℝ)+h)/n-1=h/n := by field_simp; ring
      rw [e]; exact div_le_div_of_nonneg_left hp.le xp Xn
    have sn := intervalIntegral.integral_nonneg (μ := volume) lr.le (f := fun t => g t^2) (fun _ _ => sq_nonneg _)
    rw [mul_pow,←intervalIntegral.integral_of_le lr.le]
    apply (mul_le_mul_of_nonneg_left (rat.trans (mul_le_mul_of_nonneg_right gap sn)) (sq_nonneg (X/h))).trans_eq
    field_simp
  apply (Finset.sum_le_sum area).trans
  rw [←Finset.mul_sum]
  have eq (n : ℕ) : (∫ t in I n,g t^2)=∫ t,(I n).indicator (fun t => g t^2) t := (integral_indicator measurableSet_Ioc).symm
  simp_rw [eq]
  rw [←integral_finsetSum W (fun _ _ => gs.indicator measurableSet_Ioc)]
  have cmp : (∫ t : ℝ,∑ n ∈ W,(I n).indicator (fun z => g z^2) t)≤∫ t : ℝ,(2*h)*g t^2 := by
    apply integral_mono (integrable_finsetSum W (fun _ _ => gs.indicator measurableSet_Ioc)) (gs.const_mul _)
    intro t
    have id (n) : (I n).indicator (fun z => g z^2) t = (if t∈I n then (1:ℝ) else 0)*g t^2 := by simp only [Set.indicator]; split_ifs <;> simp
    change (∑ n ∈ W,(I n).indicator (fun z => g z^2) t) ≤ 2*h*g t^2
    simp_rw [id]; rw [←Finset.sum_mul,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact mul_le_mul_of_nonneg_right (log_sample_overlap X h h1 hx t) (sq_nonneg _)
  rw [integral_const_mul] at cmp
  apply (mul_le_mul_of_nonneg_left cmp (div_nonneg xp.le hp.le)).trans_eq
  field_simp
end MR2016
