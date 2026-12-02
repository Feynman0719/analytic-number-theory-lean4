import RemoveWeight
import ParameterCertificate

namespace Levinson

/-- Levinson's lower bound for the proportion of critical-line zeros, counted with multiplicity. -/
theorem proportion_gt_one_third :
    (1 / 3 : ℝ) < Filter.liminf
      (fun T : ℝ ↦ (Levinson.N₀ T : ℝ) / (Levinson.N T : ℝ)) Filter.atTop := by
  obtain ⟨lb, _, _, _, margin⟩ := Young.parameter_certificate
  apply proportion_gt_one_third_of_block_moments (R:=13/10) (θ:=499/1000)
    (by norm_num) (by norm_num) (by norm_num) (lt_of_lt_of_le zero_lt_one lb) _ margin
  exact Young.block_moments (by norm_num) (by norm_num) (by norm_num)

end Levinson
