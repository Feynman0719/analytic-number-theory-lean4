import EpsteinZeta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

section
open MeasureTheory Set Real
open scoped Topology
namespace KroneckerLimit

/-- A shifted sample of a decreasing half-line kernel lies between its two endpoint sums. -/
theorem shifted_half_error {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 0))
    (hn : ∀ x ∈ Ici 0, 0 ≤ f x) (hint : IntegrableOn f (Ioi 0))
    {a : ℝ} (ha : a ∈ Icc 0 1) :
    |(∑' n : ℕ, f (n+a)) - ∫ x in Ioi 0, f x| ≤ f 0 := by
  have hpos := fun t (ht : t ∈ Ioi (0:ℝ)) ↦ hn t (mem_Ioi.mp ht).le
  have h0 := hf.summable_of_integrableOn_Ioi_zero hint hpos
  have h1 := (summable_nat_add_iff 1).mpr h0
  have hu (n : ℕ) : f (n+a) ≤ f n := hf (mem_Ici.mpr (Nat.cast_nonneg n)) (mem_Ici.mpr (add_nonneg (Nat.cast_nonneg n) ha.1))
    (by linarith [ha.1])
  have hl (n : ℕ) : f (↑(n+1 : ℕ)) ≤ f (n+a) := by
    apply hf (mem_Ici.mpr (add_nonneg (Nat.cast_nonneg n) ha.1)) (mem_Ici.mpr (Nat.cast_nonneg (n+1)))
    push_cast; linarith [ha.2]
  have hs := h0.of_nonneg_of_le (fun n ↦ hn _ (mem_Ici.mpr (add_nonneg (Nat.cast_nonneg n) ha.1))) hu
  have hU := hs.tsum_le_tsum hu h0
  have hL := h1.tsum_le_tsum hl hs
  have hlow := hf.integral_le_tsum h0 hpos
  have hhi := hf.tsum_le_integral hint hpos
  have hsplit := h0.tsum_eq_zero_add
  simp only [Nat.cast_zero] at hsplit
  exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def kernel (b s x : ℝ) : ℝ := (b^2+x^2)^(-s)

/-- Mellin transform of the split Gaussian, before interchange of the two integrals. -/
private lemma kernel_laplace {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (x : ℝ) :
    ∫ t in Ioi (0:ℝ), t^(s-1)*exp (-(b^2*t))*exp (-t*x^2) = kernel b s x * Gamma s := by
  have hp : 0 < b^2+x^2 := by positivity
  convert integral_rpow_mul_exp_neg_mul_Ioi hs hp using 1
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    rw [mul_assoc, ← exp_add]
    ring_nf
  · simp [kernel, one_div, Real.inv_rpow hp.le, Real.rpow_neg hp.le]

private lemma gaussian_slice {b s t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, t^(s-1)*exp (-(b^2*t))*exp (-t*x^2) =
      √π * (t^(s-1/2-1)*exp (-(b^2*t))) := by
  rw [integral_const_mul, integral_gaussian, Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow]
  rw [show s-1/2-1=(s-1) + -(1/2) by ring, Real.rpow_add ht, Real.rpow_neg ht.le]
  rw [Real.sqrt_eq_rpow]
  ring

theorem kernel_integral {b s : ℝ} (hb : 0 < b) (hs : 1/2 < s) :
    ∫ x : ℝ, kernel b s x = √π * ((1/b^2)^(s-1/2)*Gamma (s-1/2)) / Gamma s := by
  let F (t x : ℝ) := t^(s-1)*exp (-(b^2*t))*exp (-t*x^2)
  have hhalf : 0 < s-1/2 := by linarith
  have hs0 : 0 < s := by linarith
  have hm : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod volume) := by
    have hmeas : Measurable (Function.uncurry F) := by
      change Measurable (fun p : ℝ × ℝ ↦ p.1^(s-1)*exp (-(b^2*p.1))*exp (-p.1*p.2^2))
      fun_prop
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change Integrable (fun x : ℝ ↦ t^(s-1)*exp (-(b^2*t))*exp (-t*x^2)) volume
      exact (integrable_exp_neg_mul_sq (show 0 < t from ht)).const_mul (t^(s-1)*exp (-(b^2*t)))
    · have H := Real.integral_rpow_mul_exp_neg_mul_Ioi hhalf (sq_pos_of_pos hb)
      have hi : IntegrableOn (fun t : ℝ ↦ t^(s-1/2-1)*exp (-(b^2*t))) (Ioi 0) := by
        by_contra hbad
        rw [integral_undef hbad] at H
        exact (ne_of_gt (show 0 < (1/b^2)^(s-1/2)*Gamma (s-1/2) by positivity)) H.symm
      refine (hi.const_mul (√π)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change √π * _ = ∫ x : ℝ, ‖F t x‖
      rw [← gaussian_slice (b := b) (s := s) (mem_Ioi.mp ht)]
      apply integral_congr_ae
      filter_upwards with x
      exact (Real.norm_of_nonneg (show 0 ≤ F t x by have := mem_Ioi.mp ht; dsimp [F]; positivity)).symm
  apply (eq_div_iff (Gamma_pos_of_pos hs0).ne').mpr
  rw [← integral_mul_const]
  calc
    _ = ∫ x : ℝ, ∫ t in Ioi 0, F t x := integral_congr_ae (.of_forall fun x ↦ (kernel_laplace hb hs0 x).symm)
    _ = ∫ t in Ioi 0, ∫ x : ℝ, F t x := (integral_integral_swap hm).symm
    _ = ∫ t in Ioi 0, √π * (t^(s-1/2-1)*exp (-(b^2*t))) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ gaussian_slice ht
    _ = _ := by rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hhalf (sq_pos_of_pos hb)]

end KroneckerLimit
end

section
open MeasureTheory Real Set Filter
open scoped UpperHalfPlane Topology
namespace KroneckerLimit

noncomputable def discrepancy (b x s : ℝ) : ℝ :=
  (∑' n : ℤ, kernel b s (n+x)) - ∫ t : ℝ, kernel b s t

/-- Reducing the translation modulo one leaves two half-line sampling errors. -/
theorem discrepancy_bound {b s : ℝ} (hb : 0 < b) (hs : 1/2 < s) (x : ℝ) :
    |discrepancy b x s| ≤ 2*(b^2)^(-s) := by
  let f := kernel b s
  have hanti : AntitoneOn f (Ici 0) := by
    intro u hu v hv huv
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    exact add_le_add_right (pow_le_pow_left₀ (mem_Ici.mp hu) huv 2) _
  have hn (t : ℝ) : 0 ≤ f t := by dsimp [f,kernel]; positivity
  have hi : Integrable f := by
    by_contra hbad
    have h := kernel_integral hb hs
    rw [show (∫ t, kernel b s t) = 0 from integral_undef hbad] at h
    have : 0 < √π * ((1/b^2)^(s-1/2)*Gamma (s-1/2)) / Gamma s := by
      have : 0 < s-1/2 := by linarith
      have : 0 < s := by linarith
      positivity
    linarith
  have hh {a : ℝ} (ha : a ∈ Icc 0 1) := shifted_half_error hanti (fun t _ ↦ hn t) hi.integrableOn ha
  have hsum := hanti.summable_of_integrableOn_Ioi_zero hi.integrableOn (fun t _ ↦ hn t)
  have ht (a : ℝ) (ha : 0 ≤ a) : Summable (fun n : ℕ ↦ f (n+a)) := by
    apply hsum.of_nonneg_of_le (fun n ↦ hn _)
    intro n
    exact hanti (mem_Ici.mpr (Nat.cast_nonneg n)) (mem_Ici.mpr (add_nonneg (Nat.cast_nonneg n) ha))
      (le_add_of_nonneg_right ha)
  let a := Int.fract x
  have ha : a ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have ha' : 1-a ∈ Icc (0:ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hneg (n : ℕ) : f ((↑(-(↑n+1) : ℤ) : ℝ)+a) = f ((n:ℝ)+(1-a)) := by
    dsimp [f,kernel]; push_cast; congr 2; ring
  have haSum : (∑' n : ℤ, f (n+a)) =
      (∑' n : ℕ, f (n+a)) + ∑' n : ℕ, f (n+(1-a)) := by
    rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ f (n+a))]
    · simp only [Int.cast_natCast, hneg]
    · exact ht a ha.1
    · exact (ht _ ha'.1).congr fun n ↦ (hneg n).symm
  have hshift : (∑' n : ℤ, f (n+x)) = ∑' n : ℤ, f (n+a) := by
    rw [← (Equiv.addRight ⌊x⌋).tsum_eq (f := fun n : ℤ ↦ f (n+a))]
    apply tsum_congr; intro n
    congr 1
    change (n:ℝ)+x = ((n+⌊x⌋:ℤ):ℝ) + (x-⌊x⌋)
    push_cast; ring
  have hInt : (∫ t, f t) = 2 * ∫ t in Ioi 0, f t := by
    convert integral_comp_abs (f := f) using 1
    simp [f,kernel]
  change |(∑' n : ℤ, f (n+x)) - ∫ t, f t| ≤ _
  rw [hshift, haSum, hInt]
  have H₁ := abs_le.mp (hh ha)
  have H₂ := abs_le.mp (hh ha')
  have hzero : f 0 = (b^2)^(-s) := by simp [f,kernel]
  rw [hzero] at H₁ H₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end KroneckerLimit
end

section
open MeasureTheory Real Filter Set
open scoped Topology UpperHalfPlane
namespace KroneckerLimit

theorem power_envelope {x s : ℝ} (hx : 0 < x) (hs : s ∈ Icc (1:ℝ) 2) :
    x^(-s) ≤ x^(-(1:ℝ)) + x^(-(2:ℝ)) := by
  rcases le_total 1 x with h | h
  · exact (Real.rpow_le_rpow_of_exponent_le h (neg_le_neg hs.1)).trans (le_add_of_nonneg_right (by positivity))
  · exact (Real.rpow_le_rpow_of_exponent_ge hx h (neg_le_neg hs.2)).trans (le_add_of_nonneg_left (by positivity))

theorem kernel_shift_summable {b : ℝ} (hb : 0 < b) (x : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    Summable (fun n : ℤ ↦ kernel b (k:ℝ) (n+x)) := by
  let z : ℂ := ⟨x,b⟩
  have h := (EisensteinSeries.linear_right_summable z 1 (k := (2*k:ℕ)) (by exact_mod_cast (show 2 ≤ 2*k by omega))).norm
  apply h.congr
  intro n
  have he : ‖z+n‖^2 = b^2+((n:ℝ)+x)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z, Complex.add_re, Complex.add_im]; ring
  simp only [kernel, Int.cast_one, one_mul, zpow_natCast, norm_inv, norm_pow,
    Real.rpow_neg (by positivity : 0 ≤ b^2+((n:ℝ)+x)^2), Real.rpow_natCast, pow_mul, he]

theorem discrepancy_continuous {b : ℝ} (hb : 0 < b) (x : ℝ) :
    ContinuousOn (discrepancy b x) (Icc 1 2) := by
  have h1 := kernel_shift_summable hb x 1 (by decide)
  have h2 := kernel_shift_summable hb x 2 (by decide)
  have hrow : ContinuousOn (fun s : ℝ ↦ ∑' n : ℤ, kernel b s (n+x)) (Icc 1 2) := by
    refine continuousOn_tsum ?_ (h1.add h2) ?_
    · intro n; unfold kernel; fun_prop (disch := positivity)
    · intro n s hs
      have hx : 0 < b^2+((n:ℝ)+x)^2 := by positivity
      simpa [kernel, Real.norm_of_nonneg (Real.rpow_nonneg hx.le (-s))] using power_envelope hx hs
  have hg {v : ℝ} (hv : 0 < v) : ContinuousAt Gamma v :=
    (Real.differentiableAt_Gamma (by intro n; have := Nat.cast_nonneg (α := ℝ) n; linarith)).continuousAt
  apply hrow.sub
  intro s hs
  have hhalf : 0 < s-1/2 := by linarith [hs.1]
  have hspos : 0 < s := by linarith
  apply ContinuousWithinAt.congr_of_eventuallyEq (f := fun t : ℝ ↦ √π*((1/b^2)^(t-1/2)*Gamma (t-1/2))/Gamma t)
  · apply ContinuousAt.continuousWithinAt
    fun_prop (disch := first | positivity | exact hg hhalf | exact hg hspos | exact (Gamma_pos_of_pos hspos).ne')
  · filter_upwards [self_mem_nhdsWithin] with u hu using kernel_integral hb (by linarith [hu.1])
  · exact kernel_integral hb (by linarith)

noncomputable def rowError (τ : ℍ) (m : ℕ+) (s : ℝ) : ℝ :=
  discrepancy ((m:ℝ)*τ.im) ((m:ℝ)*τ.re) s

/-- The majorant absorbs the full dependence on height into a constant times m⁻². -/
theorem uniform_error (τ : ℍ) : ∃ g : ℕ+ → ℝ, Summable g ∧
    ∀ m s, s ∈ Icc (1:ℝ) 2 → ‖rowError τ m s‖ ≤ g m := by
  let g (m : ℕ+) := 2*((τ.im^2)^(-(1:ℝ)) + (τ.im^2)^(-(2:ℝ))) * (m:ℝ)^(-(2:ℝ))
  refine ⟨g, ?_, ?_⟩
  · apply Summable.mul_left
    exact summable_pnat_iff_summable_nat.mpr (Real.summable_nat_rpow.mpr (by norm_num))
  · intro m s hs
    have hm : (1:ℝ) ≤ m := by exact_mod_cast m.2
    have hb : 0 < (m:ℝ)*τ.im := mul_pos (by positivity) τ.im_pos
    have h := discrepancy_bound hb (show 1/2 < s by linarith [hs.1]) ((m:ℝ)*τ.re)
    rw [Real.norm_eq_abs]
    apply h.trans
    rw [mul_pow, Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast_mul (by positivity)]
    have H := Real.rpow_le_rpow_of_exponent_le hm (show (2:ℝ)*(-s) ≤ -2 by linarith [hs.1])
    dsimp [g]
    nlinarith [mul_le_mul H (power_envelope (sq_pos_of_pos τ.im_pos) hs) (Real.rpow_nonneg (sq_nonneg _) _) (Real.rpow_nonneg (by positivity) _)]

theorem regular_continuous (τ : ℍ) :
    ContinuousOn (fun s ↦ ∑' m : ℕ+, rowError τ m s) (Icc 1 2) := by
  obtain ⟨g,hg,hb⟩ := uniform_error τ
  exact continuousOn_tsum (fun m ↦ discrepancy_continuous (mul_pos (by positivity) τ.im_pos) _) hg hb

end KroneckerLimit
end
