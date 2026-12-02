import DigammaSeries
import ArithmeticRemainder
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
noncomputable section
open Complex Filter ArithmeticFunction
open scoped Topology ComplexConjugate
namespace ShortPrimes

theorem right_log_bound : ∃ B : ℝ, 0≤B ∧ ∀ s : ℂ, s.re=3/2 → ‖logDeriv riemannZeta s‖≤B := by
  let a := fun n : ℕ => (vonMangoldt n:ℂ)
  let b : ℂ := 3/2
  have br : b.re=3/2 := by norm_num [b]
  have hb : Summable (LSeries.term a b) := LSeriesSummable_vonMangoldt (br ▸ (by norm_num : (1:ℝ)<3/2))
  refine ⟨∑' n, ‖LSeries.term a b n‖,tsum_nonneg (fun _ => norm_nonneg _),?_⟩
  intro s hs
  have re : 1<s.re := by rw [hs]; norm_num
  have H := LSeries_vonMangoldt_eq_deriv_riemannZeta_div re
  change LSeries a s = _ at H
  rw [neg_div, ← logDeriv_apply] at H
  rw [← norm_neg,← H]
  change ‖∑' n, LSeries.term a s n‖ ≤ _
  have hS : Summable (LSeries.term a s) := LSeriesSummable_vonMangoldt re
  apply (norm_tsum_le_tsum_norm hS.norm).trans_eq
  exact tsum_congr fun n => by simp only [LSeries.norm_term_eq,hs,br]

private theorem tangent_bound {z : ℂ} (h : z.re=3*Real.pi/4) : ‖tan z‖≤1 := by
  have eq : z = ((Real.pi:ℂ)+(Real.pi:ℂ)/2)-conj z := by
    apply Complex.ext <;> simp [h]; ring
  have sinid : sin z = -conj (cos z) := by
    conv_lhs => rw [eq,sin_sub,sin_add,cos_add]
    simp [Complex.cos_conj]
  rw [Complex.tan,norm_div,sinid,norm_neg,RCLike.norm_conj]
  by_cases zero : ‖cos z‖=0 <;> simp [zero]

theorem left_log_growth : ∃ D : ℝ, 0<D ∧ ∀ s : ℂ, s.re= -(1/2) →
    ‖logDeriv riemannZeta s‖ ≤ D*(1+Real.log (|s.im|+2)) := by
  obtain ⟨B,hB,bound⟩ := right_log_bound
  obtain ⟨C,hC,dig⟩ := Complex.exists_norm_digamma_le_log (a := 3/2) (b := 3/2) (by norm_num)
  let A := ‖Complex.log (2*(Real.pi:ℂ))‖
  let P := ‖(Real.pi:ℂ)/2‖
  refine ⟨B+A+C+P+1,by dsimp [A,P]; positivity,?_⟩
  intro s hs
  let z := 1-s
  have re : z.re=3/2 := by simp [z,hs]; ring
  have im : z.im= -s.im := by simp [z]
  have ni (n : ℤ) : z≠n := by
    intro eq
    have h := congrArg Complex.re eq
    rw [re,Complex.intCast_re] at h
    have : (2:ℤ)*n=3 := by exact_mod_cast (by linarith : 2*(n:ℝ)=3)
    omega
  have H := logDeriv_riemannZeta_one_sub ni (riemannZeta_ne_zero_of_one_le_re (by rw [re];norm_num))
  rw [show 1-z=s by dsimp [z]; ring] at H
  have tanb := tangent_bound (z := (Real.pi:ℂ)*z/2) (by
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.re_ofReal_mul,re]; ring)
  have Dg := dig z re.ge re.le
  rw [im,abs_neg] at Dg
  have expr : logDeriv riemannZeta s = Complex.log (2*(Real.pi:ℂ)) - digamma z +
    ((Real.pi:ℂ)/2)*tan ((Real.pi:ℂ)*z/2) - logDeriv riemannZeta z := by linear_combination H
  rw [expr]
  have Q := bound z re
  have V := norm_sub_le (Complex.log (2*(Real.pi:ℂ))) (digamma z)
  have W := norm_add_le (Complex.log (2*(Real.pi:ℂ))-digamma z) (((Real.pi:ℂ)/2)*tan ((Real.pi:ℂ)*z/2))
  have F := norm_sub_le (Complex.log (2*(Real.pi:ℂ))-digamma z+((Real.pi:ℂ)/2)*tan ((Real.pi:ℂ)*z/2)) (logDeriv riemannZeta z)
  rw [norm_mul] at W
  have l : 0≤Real.log (|s.im|+2) := Real.log_nonneg (by linarith [abs_nonneg s.im])
  have pa : 0≤P := norm_nonneg _
  have aa : 0≤A := norm_nonneg _
  change _ ≤ A+_ at V
  change _ ≤ _ + P*_ at W
  nlinarith [mul_le_mul_of_nonneg_left tanb pa, mul_nonneg (show 0≤B+A+P+1 by linarith) l]
end ShortPrimes
