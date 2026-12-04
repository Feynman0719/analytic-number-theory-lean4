import TailData
import TailGreen
open MeasureTheory Real Set Complex
noncomputable section
namespace PrimeTail

def kernelSum {ι : Type*} (s : Finset ι) (c z : ι → ℝ) (a x : ℝ) : ℝ :=
  ∑ i ∈ s, c i * green a (x-z i)

theorem kernelSum_continuous {ι : Type*} (s : Finset ι) (c z : ι → ℝ) (a : ℝ) :
    Continuous (kernelSum s c z a) := by unfold kernelSum green; fun_prop

theorem kernelSum_integrable {ι : Type*} (s : Finset ι) (c z : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (kernelSum s c z a) := by
  apply integrable_finsetSum
  intro i hi
  exact ((green_integrable ha).comp_sub_right (z i)).const_mul _

def phase (t u : ℝ) := Complex.exp (-(t:ℂ)*u*I)

theorem phase_integrable {w : ℝ → ℝ} (hw : Integrable w) (t : ℝ) :
    Integrable (fun u => phase t u * (w u : ℂ)) := by
  apply hw.norm.mono' (by
    have hc : Continuous (phase t) := by unfold phase; fun_prop
    exact hc.aestronglyMeasurable.mul hw.ofReal.aestronglyMeasurable)
  filter_upwards with u
  simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem angular_translate (w : ℝ → ℝ) (t z : ℝ) :
    angular (fun x => w (x-z)) t = phase t z * angular w t := by
  let f := fun u : ℝ => phase t u*(w (u-z):ℂ)
  change (∫ u, f u) = _
  rw [← MeasureTheory.integral_add_right_eq_self f z]
  change (∫ u : ℝ, phase t (u+z)*(w ((u+z)-z):ℂ)) = _
  unfold angular
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [phase,add_sub_cancel_right,Complex.ofReal_add]
  rw [show -(t:ℂ)*(u+z)*I = -(t:ℂ)*z*I+(-(t:ℂ)*u*I) by ring,Complex.exp_add]
  ring

theorem angular_kernelSum {ι : Type*} (s : Finset ι) (c z : ι → ℝ) {a : ℝ}
    (ha : 0 < a) (t : ℝ) :
    angular (kernelSum s c z a) t =
      (∑ i ∈ s, (c i : ℂ)*phase t (z i)) * (2*a/(a^2+t^2) : ℝ) := by
  unfold angular kernelSum
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
  simp_rw [show ∀ (i : ι) (u : ℝ), Complex.exp (-(t:ℂ)*u*I)*((c i:ℂ)*green a (u-z i)) =
    (c i:ℂ)*(phase t u*(green a (u-z i):ℂ)) by intros; unfold phase; ring]
  rw [integral_finsetSum,Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul]
    change (c i : ℂ) * angular (fun u => green a (u-z i)) t = _
    rw [angular_translate,angular_green ha]
    ring
  · intro i hi
    exact (phase_integrable ((green_integrable ha).comp_sub_right _) _).const_mul _
end PrimeTail
