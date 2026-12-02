import Polynomials
noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory
open scoped ComplexConjugate
namespace Fourth
def phase (s : ℂ) := Gammaℝ s * (Gammaℝ (1-s))⁻¹
theorem phase_diff {s : ℂ} (h : 0<s.re) : DifferentiableAt ℂ phase s := by
  apply DifferentiableAt.mul
  · simpa only [Pi.inv_def,inv_inv] using (differentiable_Gammaℝ_inv.differentiableAt (x := s)).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h))
  · exact differentiable_Gammaℝ_inv.differentiableAt.comp s (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 1-z) s)
private theorem reflection (t : ℝ) : 1-line (1/2) t = conj (line (1/2) t) := by
  apply Complex.ext <;> norm_num [line]
theorem phase_center (t : ℝ) : ‖phase (line (1/2) t)‖ = 1 := by
  have hn := Gammaℝ_ne_zero_of_re_pos (s := line (1/2) t) (by norm_num [line])
  rw [phase,reflection,Gammaℝ_conj,norm_mul,norm_inv,norm_conj,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn)]
theorem phase_zeta_square (t : ℝ) :
    phase (line (1/2) t)*riemannZeta (line (1/2) t)^2 =
    ((‖riemannZeta (line (1/2) t)‖^2 : ℝ):ℂ) := by
  let s := line (1/2) t
  have hs : 0<s.re := by norm_num [s,line]
  have hs' : s≠0 := fun h => by simp [h] at hs
  have hh : 1-s≠0 := by intro he; have := congrArg Complex.re he; norm_num [s,line] at this
  have hf : phase s * riemannZeta s = conj (riemannZeta s) := by
    rw [← riemannZeta_conj,← reflection,riemannZeta_def_of_ne_zero hs',riemannZeta_def_of_ne_zero hh,
      completedRiemannZeta_one_sub,phase]
    field_simp [Gammaℝ_ne_zero_of_re_pos hs]
  change phase s * riemannZeta s ^2 = _
  rw [pow_two,← mul_assoc,hf,← Complex.normSq_eq_conj_mul_self,Complex.sq_norm]
theorem phase_right (t : ℝ) : ‖phase (line (3/2) t)‖ = ‖1-line (3/2) t‖/(2*Real.pi) := by
  let s := line (3/2) t
  have h : 1-s+2=conj s := by apply Complex.ext <;> norm_num [s,line]
  have h0 : 1-s≠0 := fun he => by have := congrArg Complex.re he; norm_num [s,line] at this
  have hn : Gammaℝ (1-s)≠0 := by
    intro hz
    have ha := Gammaℝ_add_two h0
    rw [h,Gammaℝ_conj,hz] at ha
    simp [Gammaℝ_ne_zero_of_re_pos (s := s) (by norm_num [s,line])] at ha
  have hh := congrArg norm (Gammaℝ_add_two h0)
  rw [h,Gammaℝ_conj,norm_conj] at hh
  simp only [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos] at hh
  change ‖phase s‖ = _
  rw [phase,norm_mul,norm_inv,hh]; field_simp; rfl
theorem real_square_le (N : ℕ) (t : ℝ) :
    ‖riemannZeta (line (1/2) t)‖^4 ≤
    2*((phase (line (1/2) t)*err N (line (1/2) t))^2).re + 2*‖P N (line (1/2) t)‖^2 := by
  let s := line (1/2) t
  let x := ‖riemannZeta s‖^2
  let p := phase s * P N s
  have id : phase s*err N s = (x:ℂ)-p := by unfold err; rw [mul_sub,phase_zeta_square]
  have eq : ‖P N s‖^2 = p.re^2+p.im^2 := by
    rw [← Complex.sq_norm_sub_sq_re]; ring_nf
    rw [show ‖p‖ = ‖P N s‖ by dsimp [p]; rw [norm_mul,phase_center,one_mul]]
  change ‖riemannZeta s‖^4 ≤ 2*((phase s*err N s)^2).re+2*‖P N s‖^2
  rw [id,eq]
  simp only [pow_two,Complex.mul_re,sub_re,sub_im,ofReal_re,ofReal_im,zero_sub]
  nlinarith [sq_nonneg (x-2*p.re),show x=‖riemannZeta s‖^2 from rfl]

#print axioms reflection
end Fourth
