module

public import W10DualVertex
public import W10DualGridPeriod

@[expose] public section

namespace W10DualCellCoeff
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section

private theorem re_char (n : ℤ) (x : ℝ) :
    (_root_.fourier n (x : UnitAddCircle)).re = cos (2*π*(n:ℝ)*x) := by
  rw [fourier_coe_apply]
  simp [Complex.exp_re,Complex.mul_re, Complex.mul_im]

theorem coefficients {N : ℕ} (a v : Fin N → ℝ) (ha : ∀ j, 0 ≤ a j) (hv : ∀ j, 0 ≤ v j)
    {d p : ℝ} (hd : 0 < d) (_hp : 0 < p) (n : ℤ) :
    (W10DualWholePairing.coeff p (W10DualGridPeriod.cell
      (fun j => W10DualVertex.base (a j) (v j) d) d p) n).re =
    (∑ j, (a j + v j*(d*sinc ((2*π*(n:ℝ)/p)*d/2)^2)) *
      cos ((2*π*(n:ℝ)/p)*((j:ℝ)*d))) / p := by
  let B := fun j => W10DualVertex.base (a j) (v j) d
  let shift := fun (j : Fin N) (x : ℝ) => (x+(j:ℝ)*d)/p
  let μ := fun j => (B j).map (shift j)
  let e := fun x : ℝ => _root_.fourier n (x:UnitAddCircle)
  have ce : Continuous e := (_root_.fourier n).continuous.comp continuous_quotient_mk'
  have ci (j) : Continuous (shift j) := by dsimp [shift]; fun_prop
  have (j : Fin N) : IsFiniteMeasure (B j) := W10DualVertex.finite_base _ _ _ hd
  have (j : Fin N) : IsFiniteMeasure (μ j) := by dsimp [μ]; infer_instance
  have hi (j) : Integrable e (μ j) :=
    (integrable_const (μ:=μ j) (1:ℝ)).mono' ce.aestronglyMeasurable
      (ae_of_all _ (fun x => ((AddCircle.toCircle (n • (x : UnitAddCircle))).norm_coe).le))
  change (p⁻¹ • ∫ x, e x ∂Measure.sum μ).re = _
  rw [Measure.sum_fintype,integral_finsetSum_measure (fun j _ => hi j)]
  simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.re_sum]
  rw [div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← W10DualVertex.base_cos (a j) (v j) d (2*π*(n:ℝ)/p) ((j:ℝ)*d) (ha j) (hv j) hd]
  change (∫ x, e x ∂(B j).map (shift j)).re = _
  rw [integral_map (ci j).aemeasurable ce.aestronglyMeasurable]
  apply (integral_re ((integrable_map_measure ce.aestronglyMeasurable (ci j).aemeasurable).mp (hi j))).symm.trans
  apply integral_congr_ae
  filter_upwards with x
  change (_root_.fourier n ((shift j x) : UnitAddCircle)).re = _
  rw [re_char]
  dsimp [shift]
  congr 1
  ring

end
end W10DualCellCoeff
