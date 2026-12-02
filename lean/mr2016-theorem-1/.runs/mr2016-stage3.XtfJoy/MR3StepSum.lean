import MR3LogMean
import MR3PrimeWindow

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Complex
namespace MR2016

def positiveSum (f : ℕ → ℝ) (t y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, twistedTerm f t n

lemma positiveSum_diff (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) (t : ℝ) {u v : ℝ} (hu : 0≤u) (h : u≤v) :
    ‖positiveSum f t v-positiveSum f t u‖≤v-u+1 := by
  have m := Nat.floor_le_floor h
  unfold positiveSum
  rw [←Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le ⌊u⌋₊) m,Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),add_sub_cancel_left]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, (1:ℝ) := Finset.sum_le_sum fun n _ => by
      simpa [twistedTerm,norm_mul,phase_norm,Real.norm_eq_abs] using hf n
    _ = (⌊v⌋₊:ℝ)-(⌊u⌋₊:ℝ) := by simp [Nat.cast_sub m]
    _ ≤ _ := by linarith [Nat.floor_le (hu.trans h),Nat.lt_floor_add_one u]

lemma positiveSum_norm (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) (t : ℝ) {y : ℝ} (hy : 0≤y) :
    ‖positiveSum f t y‖ ≤ y := by
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _n ∈ Finset.Ioc 0 ⌊y⌋₊, (1:ℝ) := Finset.sum_le_sum fun n _ => by simpa [twistedTerm,norm_mul,phase_norm,Real.norm_eq_abs] using hf n
    _ ≤ _ := by simpa using Nat.floor_le hy

lemma positiveSum_meas (f : ℕ → ℝ) (t : ℝ) : Measurable (positiveSum f t) :=
  (measurable_of_countable (f := fun k : ℕ => ∑ n ∈ Finset.Ioc 0 k, twistedTerm f t n)).comp Nat.measurable_floor

private lemma closed_prefix_endpoint {X x : ℝ} (xp : 0<X) (hx : x≤Real.log X) (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) (t : ℝ) :
    ‖positiveSum f t (Real.exp x)‖≤‖plainPrefix X t f x‖+1 := by
  let A := Finset.Icc 1 ⌊X⌋₊
  let S := A.filter fun n : ℕ => Real.log n<x
  let D := Finset.Ioc 0 ⌊Real.exp x⌋₊
  have equiv {n : ℕ} (nn : 0<n) : Real.log n<x ↔ (n:ℝ)<Real.exp x := by
    rw [←Real.exp_lt_exp,(Real.exp_log (Nat.cast_pos.mpr nn))]
  have ex : Real.exp x≤X := (Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log xp)
  have sub : S ⊆ D := by
    intro n hn
    obtain ⟨h,j⟩ := Finset.mem_filter.mp hn
    have hp : 0<n := (Finset.mem_Icc.mp h).1
    exact Finset.mem_Ioc.mpr ⟨hp,Nat.le_floor ((equiv hp).mp j).le⟩
  have one : D\S ⊆ {⌊Real.exp x⌋₊} := by
    intro n h
    obtain ⟨hd,hs⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hn,hu⟩ := Finset.mem_Ioc.mp hd
    rw [Finset.mem_singleton]; by_contra j
    have lt : n<⌊Real.exp x⌋₊ := lt_of_le_of_ne hu j
    have ee : (n:ℝ)<Real.exp x := (by exact_mod_cast lt : (n:ℝ)<(⌊Real.exp x⌋₊:ℝ)).trans_le (Nat.floor_le (Real.exp_pos _).le)
    exact hs (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn,Nat.le_floor (ee.le.trans ex)⟩,(equiv hn).mpr ee⟩)
  change ‖∑ n ∈ D, twistedTerm f t n‖ ≤ _
  rw [←Finset.sum_sdiff sub]
  apply (norm_add_le ..).trans
  have r : ‖∑ n ∈ D\S, twistedTerm f t n‖ ≤ 1 := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _n ∈ D\S, (1:ℝ) := Finset.sum_le_sum fun n _ => by simpa [twistedTerm,norm_mul,phase_norm,Real.norm_eq_abs] using hf n
      _ ≤ _ := by simpa using (show ((D\S).card:ℝ) ≤ 1 by exact_mod_cast (Finset.card_le_card one).trans_eq (Finset.card_singleton _))
  have p : plainPrefix X t f x=∑ n ∈ S, twistedTerm f t n := by simp [plainPrefix,S,A,Finset.sum_filter]
  rw [p]; linarith

/-- The closed positive prefix in the variable N/y. The change of variable y = X exp(-x)
matches the logarithmic mean; the choice at integer endpoints costs at most X. -/
theorem hyperbolic_integral (X t : ℝ) (hx : 1≤X) (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) :
    (∫ y in Ioc 1 X, ‖positiveSum f t (X/y)‖) ≤
      X*((∫ x in Ioc 0 (Real.log X), Real.exp (-x)*‖plainPrefix X t f x‖)+1) := by
  let L := Real.log X
  let F := fun y : ℝ => ‖positiveSum f t (X/y)‖
  let g := fun x : ℝ => X*Real.exp (-x)
  have xp : 0<X := by linarith
  have lp : 0≤L := Real.log_nonneg hx
  have sub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := 0) (b := L) (f := g)
    (f' := fun x => -(X*Real.exp (-x))) (g := F) (by dsimp [g]; fun_prop)
    (fun x _ => by dsimp [g]; convert (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul X) using 1 <;> first | rfl | ring)
    (fun x _ => by exact neg_nonpos.mpr (mul_nonneg xp.le (Real.exp_pos _).le))
  have gl : g L=1 := by dsimp [g,L]; rw [Real.exp_neg,Real.exp_log xp]; field_simp
  have g0 : g 0=X := by simp [g]
  have rev : (∫ y in (1:ℝ)..X, F y) = ∫ x in (0:ℝ)..L, X*(Real.exp (-x)*‖positiveSum f t (Real.exp x)‖) := by
    rw [g0,gl,intervalIntegral.integral_symm 1 X] at sub
    rw [←neg_eq_iff_eq_neg.mpr sub,←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    have eq : X/g x=Real.exp x := by dsimp [g]; rw [Real.exp_neg]; field_simp
    dsimp only [Function.comp_def,F]
    rw [eq]; ring
  have pn : Measurable (plainPrefix X t f) := by
    apply Finset.measurable_fun_sum; intro n _
    exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
  let w := fun x : ℝ => Real.exp (-x)*‖plainPrefix X t f x‖
  have wi : IntegrableOn w (Ioc 0 L) := by
    apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne (by apply Measurable.aestronglyMeasurable; dsimp [w]; fun_prop)
    exact .of_forall fun x => by rw [Real.norm_of_nonneg (show 0≤w x by dsimp [w]; positivity)]; exact prefix_unit_bound _ _ _ hf _
  have ei : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioc 0 L) := Continuous.integrableOn_Icc (by fun_prop) |>.mono_set Ioc_subset_Icc_self
  change (∫ y in Ioc 1 X, F y) ≤ X*((∫ x in Ioc 0 L, w x)+1)
  rw [←intervalIntegral.integral_of_le hx,rev,intervalIntegral.integral_of_le lp,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ xp.le
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (wi.add ei) ?_).trans
  · simp only [Pi.add_apply]; rw [integral_add wi ei]
    have i : (∫ x in Ioc 0 L, Real.exp (-x))≤1 := by
      rw [←intervalIntegral.integral_of_le lp,intervalIntegral.integral_comp_neg,integral_exp,neg_zero,Real.exp_zero]
      linarith [Real.exp_pos (-L)]
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx'
    change _≤w x+Real.exp (-x)
    dsimp [w]; nlinarith only [mul_le_mul_of_nonneg_left (closed_prefix_endpoint xp hx'.2 f hf t) (Real.exp_pos (-x)).le]
end MR2016
