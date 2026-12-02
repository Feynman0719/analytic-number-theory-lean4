import RightEdge
open Complex Set Filter Ingham
open scoped Topology BigOperators Interval
set_option autoImplicit false
#check @Ingham.littlewood_formula
#check @Ingham.zeta_littlewood
#check @Ingham.zeta_littlewood_error
#check @Ingham.detector_count
#check @Ingham.ingham_rectangle
#check @Ingham.detector_vertical_error
#check @Ingham.ingham_left_integral
example : ∃ a σ T : ℝ, 1/2 ≤ a ∧ a < σ ∧ σ ≤ 1 ∧ 2 ≤ T :=
  ⟨1/2, 3/4, 2, by norm_num, by norm_num, by norm_num, le_rfl⟩
