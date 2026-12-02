import MR3PrimeMass

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
namespace MR2016

private def cap (h r : ℝ) := (max h⁻¹ r)⁻¹

private lemma cap_cont {h : ℝ} (hh : 0<h) : Continuous (cap h) :=
  (continuous_const.max continuous_id).inv₀ (fun r => (lt_of_lt_of_le (inv_pos.mpr hh) (le_max_left _ r)).ne')

private lemma cap_area {l h : ℝ} (hl : 0<l) (hh : l≤h) :
    (∫ r in (0:ℝ)..l⁻¹, cap h r-l) = Real.log (h/l) := by
  have hp := hl.trans_le hh
  have li := inv_anti₀ hl hh
  have c := cap_cont hp
  rw [intervalIntegral.integral_sub (c.intervalIntegrable ..) intervalIntegrable_const,
    ← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (0:ℝ) h⁻¹)
      (c.intervalIntegrable h⁻¹ l⁻¹)]
  have left : (∫ r in (0:ℝ)..h⁻¹, cap h r) = ∫ _ in (0:ℝ)..h⁻¹, h := by
    apply intervalIntegral.integral_congr; intro r hr
    rw [uIcc_of_le (inv_nonneg.mpr hp.le)] at hr
    simp [cap,max_eq_left hr.2]
  have right : (∫ r in h⁻¹..l⁻¹, cap h r) = ∫ r in h⁻¹..l⁻¹, r⁻¹ := by
    apply intervalIntegral.integral_congr; intro r hr
    rw [uIcc_of_le li] at hr
    simp [cap,max_eq_right hr.1]
  rw [left,right,integral_inv,intervalIntegral.integral_const,intervalIntegral.integral_const]
  · simp [smul_eq_mul,hl.ne',hp.ne',div_eq_mul_inv,mul_comm]
  · rw [uIcc_of_le li]; exact fun h0 => (not_le_of_gt (inv_pos.mpr hp)) h0.1

set_option maxHeartbeats 1500000 in
/-- Finite partial summation with the exact main term and the original endpoints. -/
private theorem reciprocal_centered (N : ℕ) (l h K : ℝ) (hl : 0<l) (hh : l≤h)
    (H : ∀ t ∈ Icc l h, |primeLogMass N l t-(t-l)| ≤ K) :
    |(∑ p ∈ primes N l h, (p:ℝ)⁻¹) - Real.log (h/l)| ≤ K/l := by
  let P := primes N l h
  let f := fun p : ℕ => (Ioc (0:ℝ) (Real.log p)⁻¹).indicator (fun _ : ℝ => Real.log p/(p:ℝ))
  have fi (p : ℕ) : IntervalIntegrable (f p) volume 0 l⁻¹ :=
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc).intervalIntegrable
  have ev (p : ℕ) (hp : p∈P) : (∫ r in (0:ℝ)..l⁻¹, f p r) = (p:ℝ)⁻¹ := by
    have j := (Finset.mem_filter.mp hp).2.2.1
    have jp := hl.trans j
    have sub : Ioc (0:ℝ) (Real.log p)⁻¹ ⊆ Ioc 0 l⁻¹ := Ioc_subset_Ioc le_rfl (inv_anti₀ hl j.le)
    rw [intervalIntegral.integral_of_le (inv_nonneg.mpr hl.le)]
    unfold f
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr sub,integral_const,
      Measure.real,Measure.restrict_apply_univ,←Measure.real,Real.volume_real_Ioc_of_le (inv_nonneg.mpr jp.le),sub_zero,smul_eq_mul]
    field_simp [jp.ne']
  have ei : (∫ r in (0:ℝ)..l⁻¹, ∑ p ∈ P, f p r) = ∑ p ∈ P, (p:ℝ)⁻¹ := by
    rw [intervalIntegral.integral_finsetSum (fun p _ => fi p)]
    exact Finset.sum_congr rfl ev
  have fiSum : IntervalIntegrable (fun r => ∑ p ∈ P, f p r) volume 0 l⁻¹ := by
    rw [show (fun r => ∑ p ∈ P, f p r) = ∑ p ∈ P, f p by ext r; simp]
    exact IntervalIntegrable.sum P (fun p _ => fi p)
  have fiCap : IntervalIntegrable (fun r => cap h r-l) volume 0 l⁻¹ :=
    ((cap_cont (hl.trans_le hh)).sub continuous_const).intervalIntegrable ..
  rw [←ei,←cap_area hl hh,←intervalIntegral.integral_sub fiSum fiCap]
  have est := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r => (∑ p ∈ P, f p r)-(cap h r-l)) (a := 0) (b := l⁻¹) (C := K) (fun r hr => by
      rw [uIoc_of_le (inv_nonneg.mpr hl.le)] at hr
      have rp := hr.1
      have he : cap h r = min h r⁻¹ := by
        by_cases x : h⁻¹≤r
        · rw [cap,max_eq_right x,min_eq_right]; simpa using inv_anti₀ (inv_pos.mpr (hl.trans_le hh)) x
        · rw [cap,max_eq_left (le_of_not_ge x),inv_inv,min_eq_left]; exact (le_inv_comm₀ (hl.trans_le hh) rp).mpr (le_of_not_ge x)
      have id : (∑ p ∈ P, f p r) = primeLogMass N l (min h r⁻¹) := by
        simp only [P,primes,primeLogMass,Finset.sum_filter,f,Set.indicator,Set.mem_Ioc,le_min_iff]
        apply Finset.sum_congr rfl; intro p _
        by_cases hp : p.Prime
        · have j := Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ)<p)
          simp [hp,rp,le_inv_comm₀ rp j,ite_and]
        · simp [hp]
      rw [id,he,Real.norm_eq_abs]
      exact H _ ⟨le_min hh ((le_inv_comm₀ hl rp).mpr hr.2),min_le_left ..⟩)
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg (inv_nonneg.mpr hl.le),div_eq_mul_inv] using est

/-- Mertens' reciprocal-prime estimate on the MR logarithmic block. -/
theorem mertens_mr_block : ∃ K : ℝ, 0≤K ∧ ∀ᶠ L : ℝ in atTop,
    let l := L^((49:ℝ)/64)
    |(∑ p ∈ primes (cutoff L) l L, (p:ℝ)⁻¹) - (15/64)*Real.log L| ≤ K/l := by
  obtain ⟨K,hK,H⟩ := prime_log_block_mass
  refine ⟨K,hK,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with L h hL
  have p : 0<L := by linarith
  have l := Real.rpow_pos_of_pos p ((49:ℝ)/64)
  have leL := (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (49:ℝ)/64≤1)).trans_eq (Real.rpow_one L)
  have bd := reciprocal_centered (cutoff L) _ _ K l leL h
  rw [Real.log_div p.ne' l.ne',Real.log_rpow p] at bd
  convert bd using 2
  ring

end MR2016
