module
public import PCLower
public import PCMontgomery
public import W10CGLUpper
public section
namespace PairCorrelation
open W10EPInfimum
theorem C1_two_sided : (37187504835399:ℝ)/28160000000000 ≤ C₁ ∧ C₁ < 13208/10000 :=
  ⟨PC22.infimum_lower, W10CGLWitness.infimum_upper.trans_le (by norm_num)⟩
theorem exact_method_ceiling : 2-C₁ ≤ 19132495164601/28160000000000 := by
  linarith only [C1_two_sided.1]
theorem method_ceiling : 2-C₁ < 679420993062/1000000000000 := by
  linarith only [C1_two_sided.1]
theorem RH_simple (rh : RiemannHypothesis) (classical_input : RiemannHypothesis → MontgomeryInput) :
    2-C₁ ≤ m₁ ∧ 2-(13208:ℝ)/10000 ≤ m₁ := by
  have h := transfer (classical_input rh)
  exact ⟨h, by linarith only [h,C1_two_sided.2]⟩
end PairCorrelation
