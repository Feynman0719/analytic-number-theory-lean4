import TailExtremal
open MeasureTheory Set Real
open scoped ComplexConjugate
noncomputable section
namespace PrimeTail
variable {ι : Type*}
def zerosum (s : Finset ι) (c : ι → ℂ) (g : ι → ℝ) (u : ℝ) :=
  ∑ i ∈ s, c i * phase (g i) u

theorem phase_prod (g h u : ℝ) : phase g u * conj (phase h u) = phase (g-h) u := by
  unfold phase
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp
  ring

theorem gram_identity (s : Finset ι) (c : ι → ℂ) (g : ι → ℝ) (w : ℝ → ℝ)
    (hw : Integrable w) :
    ((∫ u, w u*‖zerosum s c g u‖^2 : ℝ):ℂ) =
    ∑ i ∈ s, ∑ j ∈ s, (c i*conj (c j))*angular w (g i-g j) := by
  let K (i j : ι) (u : ℝ) : ℂ := c i*conj (c j)*(phase (g i-g j) u*w u)
  have hi (i j) : Integrable (K i j) := (phase_integrable hw _).const_mul _
  have he (u : ℝ) : ((w u*‖zerosum s c g u‖^2 : ℝ):ℂ) = ∑ i ∈ s, ∑ j ∈ s, K i j u := by
    simp only [Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj',zerosum,map_sum,map_mul,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold K
    rw [← phase_prod]
    ring
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  exact integral_const_mul _ _

theorem gram_bound (s : Finset ι) (c : ι → ℂ) (g : ι → ℝ) (w : ℝ → ℝ)
    (hw : Integrable w) (U : ℝ) (hU : ∀ t, ‖angular w t‖ ≤ U/(6+t^2)) :
    (∫ u, w u*‖zerosum s c g u‖^2) ≤
      U*∑ i ∈ s, ∑ j ∈ s, ‖c i‖*‖c j‖/(6+(g i-g j)^2) := by
  have he := congrArg norm (gram_identity s c g w hw)
  rw [Complex.norm_real,Real.norm_eq_abs] at he
  apply (le_abs_self _).trans (he.le.trans _)
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simp only [norm_mul, RCLike.norm_conj]
  apply (mul_le_mul_of_nonneg_left (hU _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
  ring

theorem gram_integrable (s : Finset ι) (c : ι → ℂ) (g : ι → ℝ) {w : ℝ → ℝ} (hw : Integrable w) :
    Integrable (fun u => w u*‖zerosum s c g u‖^2) := by
  let C := ∑ i ∈ s, ‖c i‖
  have hC (u : ℝ) : ‖zerosum s c g u‖ ≤ C := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have hc : Continuous (zerosum s c g) := by unfold zerosum phase; fun_prop
  apply (hw.norm.mul_const (C^2)).mono' (hw.aestronglyMeasurable.mul (hc.norm.pow 2).aestronglyMeasurable)
  filter_upwards with u
  change ‖w u*‖zerosum s c g u‖^2‖ ≤ ‖w u‖*C^2
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_norm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC _) _) (abs_nonneg _)

end PrimeTail
