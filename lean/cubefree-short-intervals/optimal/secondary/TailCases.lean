import TailTheorems
namespace Cubefree.Improved
theorem one_above_300 {x : ℝ} (hx : 0<x) (h : 300 ≤ Real.log x) : Good 1 x :=
  good_horizon setups_valid.1 hx h (small_exp_margin h)
theorem half_above_1100 {x : ℝ} (hx : 0<x) (h : 1100 ≤ Real.log x) : Good (1/2) x := by
  simpa [halfCase] using good_horizon setups_valid.2.1 hx h (strong_exp_margin h)
theorem third_above_million {x : ℝ} (hx : 0<x) (h : 1000000 ≤ Real.log x) : Good (33/100) x := by
  simpa [thirdCase] using good_horizon setups_valid.2.2 hx h (strong_exp_margin (by linarith))
end Cubefree.Improved
