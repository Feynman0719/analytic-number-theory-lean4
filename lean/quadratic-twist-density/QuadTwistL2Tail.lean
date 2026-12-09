import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set
open scoped BigOperators

namespace QuadTwistL2Tail

/-- A pointwise finite second moment gives an integrated second moment on a power tail.
The nonnegativity hypothesis is included for use with norm-valued envelopes. -/
theorem sum_sq_integral_div_le {ι : Type*} (S : Finset ι) {η C T : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C) (hT : 0 < T) (f : ι → ℝ → ℝ)
    (_hf_nonneg : ∀ v ∈ S, ∀ u ∈ Ioi T⁻¹, 0 ≤ f v u)
    (hf_int : ∀ v ∈ S, IntegrableOn (fun u ↦ f v u / u) (Ioi T⁻¹))
    (hf_sq : ∀ u ≥ T⁻¹, ∑ v ∈ S, (f v u) ^ 2 ≤ C * T ^ 2 * u ^ (-2 * η)) :
    ∑ v ∈ S, (∫ u in Ioi T⁻¹, f v u / u) ^ 2 ≤ C / η ^ 2 * T ^ (2 + 2 * η) := by
  let J (v : ι) : ℝ := ∫ u in Ioi T⁻¹, f v u / u
  let R := Real.sqrt (∑ v ∈ S, J v ^ 2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = ∑ v ∈ S, J v ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hc_sq := Real.sq_sqrt hC
  have hcut := inv_pos.mpr hT
  have hdecay : -η - 1 < -1 := by linarith
  have hpow (x : ℝ) (hx : 0 ≤ x) (y : ℝ) : x ^ (2 * y) = (x ^ y) ^ 2 := by
    rw [mul_comm, ← Real.rpow_mul_natCast hx]; norm_num
  -- Pair the integrand with its own vector of integrals, before integrating.
  have hpoint (u : ℝ) (hu : u ∈ Ioi T⁻¹) :
      ∑ v ∈ S, J v * (f v u / u) ≤ (R * Real.sqrt C * T) * u ^ (-η - 1) := by
    have hu' : 0 < u := hcut.trans hu
    have hroot : Real.sqrt (∑ v ∈ S, f v u ^ 2) ≤ Real.sqrt C * T * u ^ (-η) := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, (hf_sq u (le_of_lt hu)).trans_eq ?_⟩
      rw [show -2 * η = 2 * -η by ring, hpow u hu'.le, mul_pow, mul_pow, hc_sq]
    calc
      _ = (∑ v ∈ S, J v * f v u) / u := by simp [Finset.sum_div, mul_div_assoc]
      _ ≤ (R * Real.sqrt (∑ v ∈ S, f v u ^ 2)) / u :=
        div_le_div_of_nonneg_right (Real.sum_mul_le_sqrt_mul_sqrt S J (fun v ↦ f v u)) hu'.le
      _ ≤ (R * (Real.sqrt C * T * u ^ (-η))) / u := by gcongr
      _ = _ := by rw [Real.rpow_sub_one hu'.ne']; ring
  have hsum_int (v : ι) (hv : v ∈ S) := (hf_int v hv).const_mul (J v)
  have hpair : R ^ 2 ≤ R * (Real.sqrt C * T * T ^ η / η) := by
    calc
      R ^ 2 = ∑ v ∈ S, J v * J v := by simp only [hR_sq, pow_two]
      _ = ∫ u in Ioi T⁻¹, ∑ v ∈ S, J v * (f v u / u) := by
        rw [integral_finsetSum S hsum_int]; simp only [integral_const_mul, J]
      _ ≤ ∫ u in Ioi T⁻¹, (R * Real.sqrt C * T) * u ^ (-η - 1) :=
        setIntegral_mono_on (integrable_finsetSum S hsum_int)
          ((integrableOn_Ioi_rpow_of_lt hdecay hcut).const_mul _) measurableSet_Ioi hpoint
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hdecay hcut,
          sub_add_cancel, Real.inv_rpow hT.le, Real.rpow_neg hT.le, inv_inv]
        ring
  have hbound : R ≤ Real.sqrt C * T * T ^ η / η := by
    rcases hR.eq_or_lt with hzero | hpos
    · rw [← hzero]; positivity
    · exact le_of_mul_le_mul_left (by simpa only [← pow_two] using hpair) hpos
  calc
    _ = R ^ 2 := hR_sq.symm
    _ ≤ (Real.sqrt C * T * T ^ η / η) ^ 2 := by gcongr
    _ = _ := by
      rw [Real.rpow_add hT, hpow T hT.le, Real.rpow_two, div_pow, mul_pow, mul_pow, hc_sq]
      ring

/-- Combine the two norm envelopes of a theta tail, with a common moment bound. -/
theorem sum_sq_thetaTailIntegral_le {ι : Type*} (S : Finset ι) {η C T : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C) (hT : 0 < T) (f g : ι → ℝ → ℝ)
    (hf_nonneg : ∀ v ∈ S, ∀ u ∈ Ioi T⁻¹, 0 ≤ f v u)
    (hg_nonneg : ∀ v ∈ S, ∀ u ∈ Ioi T⁻¹, 0 ≤ g v u)
    (hf_int : ∀ v ∈ S, IntegrableOn (fun u ↦ f v u / u) (Ioi T⁻¹))
    (hg_int : ∀ v ∈ S, IntegrableOn (fun u ↦ g v u / u) (Ioi T⁻¹))
    (hf_sq : ∀ u ≥ T⁻¹, ∑ v ∈ S, (f v u) ^ 2 ≤ C * T ^ 2 * u ^ (-2 * η))
    (hg_sq : ∀ u ≥ T⁻¹, ∑ v ∈ S, (g v u) ^ 2 ≤ C * T ^ 2 * u ^ (-2 * η)) :
    ∑ v ∈ S, (∫ u in Ioi T⁻¹, (f v u + g v u) / u) ^ 2 ≤
      4 * C / η ^ 2 * T ^ (2 + 2 * η) := by
  have hsum (u : ℝ) (hu : T⁻¹ ≤ u) :
      ∑ v ∈ S, (f v u + g v u) ^ 2 ≤ (4 * C) * T ^ 2 * u ^ (-2 * η) := by
    calc
      _ ≤ ∑ v ∈ S, 2 * (f v u ^ 2 + g v u ^ 2) :=
        Finset.sum_le_sum fun v _ ↦ by nlinarith [sq_nonneg (f v u - g v u)]
      _ = 2 * ((∑ v ∈ S, f v u ^ 2) + ∑ v ∈ S, g v u ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := by linarith [hf_sq u hu, hg_sq u hu]
  apply sum_sq_integral_div_le S hη (by positivity : 0 ≤ 4 * C) hT
    (fun v u ↦ f v u + g v u) (fun v hv u hu ↦ add_nonneg (hf_nonneg v hv u hu)
      (hg_nonneg v hv u hu)) _ hsum
  intro v hv
  simpa only [add_div, Pi.add_def] using (hf_int v hv).add (hg_int v hv)

end QuadTwistL2Tail

#print axioms QuadTwistL2Tail.sum_sq_integral_div_le
#print axioms QuadTwistL2Tail.sum_sq_thetaTailIntegral_le
