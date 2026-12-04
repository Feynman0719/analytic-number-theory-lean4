import Spectrum
open Real MeasureTheory Set Filter FourierTransform
noncomputable section
namespace CMQR
def model {N : ℕ} (p : Fin N → ℝ) (b u : ℝ) := powerPoly p u * exp (-b*u)
def total {N : ℕ} (p : Fin N → ℝ) (b : ℝ) := ∑ j, p j / b^(j.val+2)
private theorem modelSum {N : ℕ} (p : Fin N → ℝ) (b u : ℝ) :
    model p b u = ∑ j, (p j/(j.val+1).factorial)*(moment (j.val+1) b u).re := by
  unfold model powerPoly moment
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _
  rw [show -(b:ℂ)*(u:ℂ) = ((-b*u:ℝ):ℂ) by push_cast; ring, ← Complex.ofReal_exp,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]; ring

theorem modelIntegrable {N : ℕ} (p : Fin N → ℝ) {b : ℝ} (hb : 0<b) :
    IntegrableOn (model p b) (Ioi 0) := by
  simp_rw [funext (modelSum p b)]
  exact integrable_finsetSum _ fun j _ => ((integrableMoment (j.val+1) (s:=(b:ℂ)) hb).re).const_mul _

theorem modelTotal {N : ℕ} (p : Fin N → ℝ) {b : ℝ} (hb : 0<b) :
    (∫ u in Ioi 0, model p b u) = total p b := by
  simp_rw [funext (modelSum p b)]
  rw [integral_finsetSum _ fun j _ => ((integrableMoment (j.val+1) (s:=(b:ℂ)) hb).re).const_mul _]
  apply Finset.sum_congr rfl; intro j _
  rw [integral_const_mul]
  have h := congrArg Complex.re (laplaceMoment (j.val+1) (s:=(b:ℂ)) hb)
  rw [← RCLike.re_eq_complex_re, ← integral_re (integrableMoment _ (s:=(b:ℂ)) hb)] at h
  simp only [RCLike.re_eq_complex_re] at h
  rw [h,← Complex.ofReal_pow,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re]
  have hf : ((j.val+1).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

def cost {N : ℕ} (p : Fin N → ℝ) (a c : ℝ) :=
  ∫ u in Ioo 0 (c/a), max (model p (1+a) u) 0

theorem witnessScore {N M : ℕ} (h : Fin N → ℝ) (p : Fin M → ℝ)
    {a : ℝ} (ha : 0<a) (c k : ℝ) (hn : 0 < ∑ j, h j ^ 2)
    (expand : ∀ z : ℂ, polyValue p z = polyValue h (2*z-1)^2) :
    4*a*exp c*(total p (1+a) - (1+k)*cost p a c)/(∑ j,h j^2) ∈ scores k := by
  obtain ⟨had,hhat⟩ := forwardSpectrum h p ha c hn expand
  let m := model p (1+a)
  let R := c/a
  let full := (Ioi (0:ℝ)).indicator m
  let pos := (Ioo 0 R).indicator (fun u => max (m u) 0)
  let b := fun u => exp c * (full u - (1+k)*pos u)
  have hi : Integrable full := (modelIntegrable p (by positivity : 0<1+a)).integrable_indicator measurableSet_Ioi
  have hj : Integrable pos := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
    exact ((show Continuous (fun u => max (m u) 0) by unfold m model powerPoly; fun_prop).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hbi : Integrable b := (hi.sub (hj.const_mul _)).const_mul _
  have point (t : ℝ) : gain k (witness a c h) t = b (arg a c t) := by
    let u := arg a c t
    have e : exp (-u)*weight t = exp c * exp (-(1+a)*u) := by
      unfold weight; rw [← exp_add,← exp_add]; congr 1; dsimp [u,arg]; field_simp; ring
    have cond : t ≤ 0 ↔ R ≤ u := by
      dsimp [R,u,arg]; rw [div_le_div_iff_of_pos_right ha]; constructor
      · intro hh; linarith [mul_nonpos_of_nonneg_of_nonpos pi_pos.le hh]
      · intro hh; by_contra! ht; linarith [mul_pos pi_pos ht]
    simp only [gain,hhat,spectrum,Complex.ofReal_re]
    change (if t≤0 then profile p u*weight t else -(max (-profile p u) 0+k*max (profile p u) 0)*weight t) = b u
    by_cases hu : 0<u
    · rw [show profile p u = exp (-u)*powerPoly p u by simp [profile,hu]]
      by_cases ht : t≤0
      · have hr : u ∉ Ioo 0 R := fun hh => (not_lt_of_ge (cond.mp ht)) hh.2
        simp only [ht,ite_true,b,full,pos,indicator_of_mem (show u ∈ Ioi 0 from hu),indicator_of_notMem hr,mul_zero,sub_zero,m,model]
        linear_combination powerPoly p u * e
      · have hr : u ∈ Ioo 0 R := ⟨hu,lt_of_not_ge (fun ge => ht (cond.mpr ge))⟩
        simp only [ht,ite_false,b,full,pos,indicator_of_mem (show u ∈ Ioi 0 from hu),indicator_of_mem hr,m,model]
        rcases le_total 0 (powerPoly p u) with hp|hp
        · rw [max_eq_left (mul_nonneg (exp_pos _).le hp),max_eq_right (neg_nonpos.mpr (mul_nonneg (exp_pos _).le hp)),max_eq_left (mul_nonneg hp (exp_pos _).le)]
          linear_combination -k * powerPoly p u * e
        · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hp),max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hp)),max_eq_right (mul_nonpos_of_nonpos_of_nonneg hp (exp_pos _).le)]
          linear_combination powerPoly p u * e
    · have hh : u ∉ Ioo 0 R := fun hh => hu hh.1
      simp [profile,hu,b,full,pos,hh,show u ∉ Ioi 0 from hu,ite_self]
  have comp : Integrable (fun t => b (arg a c t)) := by
    have e := (hbi.comp_add_right (c/a)).comp_mul_left' (R:=-π/a) (div_ne_zero (neg_ne_zero.mpr pi_ne_zero) ha.ne')
    convert e using 2 with t
    unfold arg; congr 1; ring
  refine ⟨_,had,(funext point) ▸ comp,?_⟩
  rw [rescale _ ha c]
  have inverse (u : ℝ) : arg a c (time a c u) = u := by unfold arg time; field_simp; ring
  simp_rw [point,inverse]
  change _ = _ * ((a/π) * ∫ u, exp c*(full u-(1+k)*pos u))
  rw [integral_const_mul,integral_sub hi (hj.const_mul _),integral_const_mul,
      show (∫ x, full x) = total p (1+a) from (integral_indicator measurableSet_Ioi).trans (modelTotal _ (by positivity)),
      show (∫ x, pos x) = cost p a c from integral_indicator measurableSet_Ioo,cayleyParseval _ _ ha]
  field_simp; ring
end CMQR
