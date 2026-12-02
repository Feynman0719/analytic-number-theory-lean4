import PrimeDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
noncomputable section
open MeasureTheory Set
namespace B2
abbrev ray : Measure ℝ := volume.restrict (Ioi 0)
def density (f : ℝ → ℝ) := ray.withDensity (fun t ↦ ENNReal.ofReal (f t))
def prime := density p
def powers (πm : Measure ℝ) : Measure ℝ :=
  Measure.sum fun k ↦ ENNReal.ofReal (m k)⁻¹ • πm.map (fun t ↦ m k * t)
private lemma scale_ray {c : ℝ} (hc : 0<c) :
    ray.map (fun t ↦ c*t) = ENNReal.ofReal c⁻¹ • ray := by
  have he : (fun t : ℝ ↦ c*t) ⁻¹' Ioi 0 = Ioi 0 := by ext t; simp [hc]
  have hh := Measure.restrict_map (μ := (volume : Measure ℝ)) (measurable_const_mul c) (measurableSet_Ioi (a:=0))
  rw [he,Real.map_volume_mul_left hc.ne',abs_of_pos (inv_pos.mpr hc),Measure.restrict_smul] at hh
  exact hh.symm
private lemma dilation (k : ℕ) :
    ENNReal.ofReal (m k)⁻¹ • prime.map (fun t ↦ m k*t) =
      density (fun t ↦ p (t/m k)/(m k)^2) := by
  let c := m k
  have hc : 0<c := m_pos _
  let h := fun t ↦ ENNReal.ofReal (p (t/c))
  have hm : Measurable h := (p_cont.comp (continuous_id.div_const _)).measurable.ennreal_ofReal
  have he : prime.map (fun t ↦ c*t) = (ray.map (fun t ↦ c*t)).withDensity h := by
    ext1 s hs
    rw [Measure.map_apply (by fun_prop) hs,withDensity_apply _ hs,setLIntegral_map hs hm (by fun_prop)]
    rw [prime,density,withDensity_apply _ (hs.preimage (measurable_const_mul c))]
    apply lintegral_congr
    intro t; simp [h,hc.ne']
  change ENNReal.ofReal c⁻¹ • prime.map (fun t ↦ c*t) = _
  rw [he,scale_ray hc,withDensity_smul_measure,smul_smul,← withDensity_smul _ hm]
  unfold density
  congr 1
  funext t
  simp only [Pi.smul_apply,smul_eq_mul,h]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),← ENNReal.ofReal_mul (by positivity)]
  congr 1; dsimp only [c]; ring
theorem powers_eq : powers prime = density q := by
  unfold powers
  simp_rw [dilation]
  let f := fun k t ↦ ENNReal.ofReal (p (t/m k)/(m k)^2)
  have hm (k) : Measurable (f k) := ((p_cont.comp (continuous_id.div_const _)).div_const _).measurable.ennreal_ofReal
  change Measure.sum (fun k ↦ ray.withDensity (f k)) = _
  rw [← withDensity_tsum hm]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  rw [Pi.tsum_apply (Pi.summable.mpr fun _ ↦ CompleteLattice.summable)]
  have hs := powers_density (le_of_lt ht)
  dsimp only [f]
  rw [← ENNReal.ofReal_tsum_of_nonneg _ hs.summable,hs.tsum_eq]
  intro k; exact div_nonneg (p_pos (div_nonneg (le_of_lt ht) (m_pos _).le)).le (sq_nonneg _)
end B2
