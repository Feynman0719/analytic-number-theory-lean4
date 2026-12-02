import LevinsonFinal

#check @Levinson.proportion_gt_one_third

example : (1 / 3 : ℝ) < Filter.liminf
    (fun T : ℝ ↦ (Levinson.N₀ T : ℝ) / (Levinson.N T : ℝ)) Filter.atTop :=
  Levinson.proportion_gt_one_third

example : Levinson.BlockMoments (13/10) (499/1000) Polynomial.X
    (Levinson.Young.linearMomentConstant (13/10) (499/1000)) :=
  Levinson.Young.block_moments (by norm_num) (by norm_num) (by norm_num)

example (T : ℝ) : Levinson.N T = ∑ z ∈ Levinson.zerosBelow T, analyticOrderNatAt riemannZeta z := rfl
example (T : ℝ) : Levinson.N₀ T =
    ∑ z ∈ (Levinson.zerosBelow T).filter (fun z ↦ z.re = 1/2), analyticOrderNatAt riemannZeta z := rfl
example (T : ℝ) (z : ℂ) : z ∈ Levinson.zerosBelow T ↔ riemannZeta z = 0 ∧
    0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im < T := Levinson.mem_zerosBelow
