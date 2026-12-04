import Extremum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Real MeasureTheory Set ComplexConjugate
noncomputable section
namespace CMQR
private def wave (j : ℕ) (x : ℝ) : ℂ := Complex.exp ((-2:ℂ)*j*x*Complex.I)
private theorem orthog (i j : ℕ) :
    (∫ x in -(π/2)..π/2, wave i x * conj (wave j x)) = if i=j then (π:ℂ) else 0 := by
  have pair (x : ℝ) : wave i x * conj (wave j x) =
      Complex.exp ((2*((j:ℂ)-i)*Complex.I)*x) := by
    simp only [wave, ← Complex.exp_conj, map_mul, map_natCast, map_neg, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 1
    ring
  simp_rw [pair]
  by_cases h : i=j
  · subst j
    simp [intervalIntegral.integral_const]
  · have hn : (j:ℂ)-i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
    simp only [h,ite_false]
    rw [integral_exp_mul_complex (by exact mul_ne_zero (mul_ne_zero (by norm_num) hn) Complex.I_ne_zero)]
    have phase : Complex.exp (((j:ℂ)-i)*((π:ℂ)*Complex.I)) =
        Complex.exp (-(((j:ℂ)-i)*((π:ℂ)*Complex.I))) := by
      rw [show (j:ℂ)-i = ((j:ℤ)-(i:ℤ):ℤ) by push_cast; ring]
      rw [show -((((j:ℤ)-(i:ℤ):ℤ):ℂ)*((π:ℂ)*Complex.I)) =
        (((j:ℤ)-(i:ℤ):ℤ):ℂ)*(-((π:ℂ)*Complex.I)) by ring, Complex.exp_int_mul,Complex.exp_int_mul,
        Complex.exp_neg,Complex.exp_pi_mul_I]; simp
    push_cast
    apply div_eq_zero_iff.mpr; left; apply sub_eq_zero.mpr
    convert phase using 2 <;> ring

def polyValue {N : ℕ} (h : Fin N → ℝ) (z : ℂ) : ℂ := ∑ j, (h j:ℂ)*z^j.val

private theorem circleMass {N : ℕ} (h : Fin N → ℝ) :
    (∫ x in -(π/2)..π/2, ‖polyValue h (Complex.exp (-2*x*Complex.I))‖^2) =
      π * ∑ j, h j ^ 2 := by
  have factor (x : ℝ) : polyValue h (Complex.exp (-2*x*Complex.I)) =
      ∑ j, (h j:ℂ)*wave j.val x := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [wave, ← Complex.exp_nat_mul]
    apply congrArg (fun w : ℂ => (h j:ℂ)*Complex.exp w); ring
  have expand (x : ℝ) : (↑(‖polyValue h (Complex.exp (-2*x*Complex.I))‖^2) : ℂ) =
      ∑ i, ∑ j, ((h i:ℂ)*h j)*(wave i.val x * conj (wave j.val x)) := by
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,factor]
    simp only [map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum]
  · push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul,orthog]
      simp [Fin.val_inj,mul_ite,pow_two]; ring
    · intro j _; apply Continuous.intervalIntegrable; unfold wave; fun_prop
  · intro i _; apply Continuous.intervalIntegrable; unfold wave; fun_prop

def zeta (y : ℝ) : ℂ := (1 + (y:ℂ)*Complex.I)⁻¹

private theorem zeta_ne (y : ℝ) : (1+(y:ℂ)*Complex.I) ≠ 0 := by
  intro h; have w := congrArg Complex.re h; simp at w

private theorem cayleyPhase (y : ℝ) :
    2*zeta y - 1 = Complex.exp (-2*(arctan y:ℂ)*Complex.I) := by
  let θ := arctan y
  have h : Complex.exp (-(θ:ℂ)*Complex.I) =
      ((cos θ : ℝ):ℂ) - (sin θ : ℝ)*Complex.I := by
    rw [Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos,Complex.ofReal_sin]
    ring
  rw [show (-2:ℂ)*θ*Complex.I = -(θ:ℂ)*Complex.I + -(θ:ℂ)*Complex.I by ring,Complex.exp_add,h]
  dsimp [θ,zeta]; rw [cos_arctan,sin_arctan]
  push_cast
  have hs : (↑(√(1+y^2)):ℂ)^2 = 1+(y:ℂ)^2 := by exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 1+y^2)
  have hp : (↑(√(1+y^2)):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0<1+y^2)).ne'
  field_simp [zeta_ne y,hp]
  linear_combination (1-(y:ℂ)*Complex.I)*hs + ((y:ℂ)^2- (y:ℂ)^3*Complex.I)*Complex.I_sq

def witness {N : ℕ} (a c : ℝ) (h : Fin N → ℝ) (x : ℝ) : ℂ :=
  (a/π:ℝ) * Complex.exp (↑(2*c*x)*Complex.I) * zeta (2*a*x)^2 *
    polyValue h (2*zeta (2*a*x)-1)^2

private theorem zetaNorm (y : ℝ) : ‖zeta y‖^2 = (1+y^2)⁻¹ := by
  rw [zeta,norm_inv,inv_pow,Complex.sq_norm]
  simp [Complex.normSq_apply,pow_two]

theorem cayleyParseval {N : ℕ} (a c : ℝ) (ha : 0<a) (h : Fin N → ℝ) :
    mass (witness a c h) = (∑ j, h j^2)/2 := by
  let g := fun θ : ℝ => ‖polyValue h (Complex.exp (-2*(θ:ℂ)*Complex.I))‖^2
  have sub := integral_image_eq_integral_abs_deriv_smul (s:=Set.univ)
    MeasurableSet.univ (fun x _ => (hasDerivAt_arctan' x).hasDerivWithinAt)
    (Real.arctan_injective.injOn) g
  rw [Set.image_univ,Real.range_arctan,MeasureTheory.setIntegral_univ] at sub
  have pos : -(π/2) ≤ π/2 := by linarith [pi_pos]
  have circle : ∫ θ in Ioo (-(π/2)) (π/2), g θ = π*∑ j, h j^2 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le pos]; exact circleMass h
  rw [circle] at sub
  have pt (x : ℝ) : ‖witness a c h x‖ = (a/π) * ((fun y : ℝ =>
      |(1+y^2)⁻¹| • g (arctan y)) (2*a*x)) := by
    simp only [witness,norm_mul,norm_pow,Complex.norm_exp_ofReal_mul_I,zetaNorm,cayleyPhase,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos ha pi_pos),mul_one]
    rw [abs_of_pos (by positivity : 0 < (1+(2*a*x)^2)⁻¹)]
    simp only [smul_eq_mul,g,mul_assoc]
  rw [mass]; simp_rw [pt]; rw [integral_const_mul,Measure.integral_comp_mul_left (fun y : ℝ => |(1+y^2)⁻¹| • g (arctan y)) (2*a)]
  rw [abs_of_pos (inv_pos.mpr (mul_pos two_pos ha)),smul_eq_mul]
  rw [←sub]
  field_simp
end CMQR
