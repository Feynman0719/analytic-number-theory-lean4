import TailInversion

open MeasureTheory Set Real Complex
noncomputable section
namespace PrimeTail

def green (a x : ℝ) : ℝ := Real.exp (-a * |x|)

theorem green_integrable {a : ℝ} (ha : 0 < a) : Integrable (green a) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_Iic ha 0).congr_fun _ measurableSet_Iic
    intro x hx
    simp [green, abs_of_nonpos (mem_Iic.mp hx)]
  · apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    simp [green, abs_of_pos (mem_Ioi.mp hx)]

theorem angular_green {a : ℝ} (ha : 0 < a) (t : ℝ) :
    angular (green a) t = (2*a/(a^2+t^2) : ℝ) := by
  let v (u : ℝ) := Complex.exp (-(t : ℂ)*u*I) * (green a u : ℂ)
  have hi : Integrable v := by
    apply (green_integrable ha).mono' (by unfold v green; fun_prop)
    filter_upwards with u
    simp [v,green,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have pos (u : ℝ) (hu : 0 < u) :
      v u = Complex.exp ((-(a:ℂ)-t*I)*u) := by
    simp only [v,green, abs_of_pos hu,Complex.ofReal_exp,Complex.ofReal_mul,
      Complex.ofReal_neg,← Complex.exp_add]
    congr 1
    ring
  have neg (u : ℝ) (hu : u ≤ 0) :
      v u = Complex.exp (((a:ℂ)-t*I)*u) := by
    simp only [v,green, abs_of_nonpos hu,Complex.ofReal_exp,Complex.ofReal_mul,
      Complex.ofReal_neg,← Complex.exp_add]
    congr 1
    ring
  change (∫ u, v u) = _
  rw [← integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hi, compl_Ioi,
    setIntegral_congr_fun (s := Ioi (0:ℝ)) measurableSet_Ioi (fun u hu => pos u hu), setIntegral_congr_fun (s := Iic (0:ℝ)) measurableSet_Iic (fun u hu => neg u hu),
    integral_exp_mul_complex_Ioi (by simpa using neg_lt_zero.mpr ha) 0,
    integral_exp_mul_complex_Iic (by simpa using ha) 0]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hp : (-(a:ℂ)-t*I) ≠ 0 := fun h => by
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hm : ((a:ℂ)-t*I) ≠ 0 := fun h => by
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hd : (a:ℂ)^2+(t:ℂ)^2 ≠ 0 := by
    exact_mod_cast (by positivity : a^2+t^2 ≠ 0)
  push_cast
  field_simp [hp,hm,hd]
  ring_nf
  simp [Complex.I_sq]

end PrimeTail
