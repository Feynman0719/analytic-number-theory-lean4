import Cayley
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace CMQR

def moment (n : ℕ) (s : ℂ) (x : ℝ) : ℂ := (x:ℂ)^n * Complex.exp (-s*x)

private theorem absMoment {s : ℂ} (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖moment n s x‖ = x^n * exp (-s.re*x) := by
  simp [moment,Complex.norm_exp,abs_of_nonneg hx,Complex.mul_re]

theorem integrableMoment (n : ℕ) {s : ℂ} (hs : 0<s.re) :
    IntegrableOn (moment n s) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n:ℝ)) (by exact_mod_cast (show (-1:ℤ)<n by omega) : (-1:ℝ)<n) (p:=1) one_pos hs
  simp only [Real.rpow_natCast,Real.rpow_one] at hi
  apply hi.mono' (Continuous.aestronglyMeasurable (by unfold moment; fun_prop))
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  rw [absMoment n (le_of_lt hx)]

theorem laplaceMoment (n : ℕ) {s : ℂ} (hs : 0<s.re) :
    (∫ x in Ioi 0, moment n s x) = n.factorial / s^(n+1) := by
  have hn : s ≠ 0 := fun h => by simp [h] at hs
  induction n with
  | zero =>
    simp only [moment,pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one]
    rw [integral_exp_mul_complex_Ioi (a := -s) (by simpa)]
    simp
  | succ n ih =>
    let u := fun x : ℝ => (x:ℂ)^(n+1)
    let v := fun x : ℝ => Complex.exp (-s*x)
    let du := fun x : ℝ => ((n+1:ℕ):ℂ)*(x:ℂ)^n
    let dv := fun x : ℝ => -s*v x
    have hu (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) : HasDerivAt u (du x) x := by
      simpa [u,du] using ((hasDerivAt_id (x:ℂ)).pow (n+1)).comp_ofReal
    have hv (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) : HasDerivAt v (dv x) x := by
      simpa [v,dv,mul_comm] using ((Complex.hasDerivAt_exp (-s*x)).comp (x:ℂ)
        ((hasDerivAt_id (x:ℂ)).const_mul (-s))).comp_ofReal
    have uv' : u*dv = fun x => -s*moment (n+1) s x := by ext x; dsimp [u,dv,v,moment]; ring
    have u'v : du*v = fun x => ((n+1:ℕ):ℂ)*moment n s x := by ext x; dsimp [du,v,moment]; ring
    have hz : Tendsto (u*v) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous (u*v) := by dsimp [u,v]; fun_prop
      have zero : (u*v) 0 = 0 := by simp [u,v]
      rw [← zero]; exact c.continuousWithinAt
    have ht : Tendsto (u*v) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      apply (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n+1:ℕ):ℝ) s.re hs).congr'
      filter_upwards [Ici_mem_atTop (0:ℝ)] with x hx
      simpa only [u,v,Pi.mul_apply,moment,Real.rpow_natCast] using (absMoment (s:=s) (n+1) hx).symm
    have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv
      (uv' ▸ (integrableMoment (n+1) hs).const_mul (-s))
      (u'v ▸ (integrableMoment n hs).const_mul ((n+1:ℕ):ℂ)) hz ht
    simp only [← Pi.mul_apply,uv',u'v,integral_const_mul,ih,sub_zero,zero_sub] at h
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ s (n+1)]
    field_simp [hn] at h ⊢
    linear_combination -h
end CMQR
