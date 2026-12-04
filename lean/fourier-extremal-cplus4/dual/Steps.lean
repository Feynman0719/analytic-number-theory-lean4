import Cardinal
import Spectrum
open MeasureTheory Real Set FourierTransform
open scoped Topology
noncomputable section
namespace SplineGap.Dual
def leftCell (j : ℤ) := Ico (j:ℝ) (j+1)
def stepFunction (L : ℝ) (c : ℤ → ℝ) (t : ℝ) := c ⌊L*t⌋
private theorem cellDisjoint : Pairwise (fun i j => Disjoint (leftCell i) (leftCell j)) := by
  intro j k hj
  apply Set.disjoint_left.mpr
  intro t ht hk
  have h₁ := Int.floor_eq_iff.mpr ht
  have h₂ := Int.floor_eq_iff.mpr hk
  exact hj (h₁.symm.trans h₂)
private theorem phaseCell (u : ℝ) (j : ℤ) :
    ∫ t in leftCell j, phase (2*π*u) t =
      (S u:ℂ)*phase (2*π*u) ((j:ℝ)+1/2) := by
  let m := (j:ℝ)+1/2
  have trans : (∫ t in leftCell j, phase (2*π*u) t) =
      ∫ t in Icc (-(1/2):ℝ) (1/2), phase (2*π*u) (t+m) := by
    rw [show leftCell j = Ico (j:ℝ) (j+1) from rfl,integral_Ico_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),← intervalIntegral.integral_of_le (by norm_num)]
    rw [intervalIntegral.integral_comp_add_right]
    dsimp [m]; ring_nf
  rw [trans]
  simp_rw [phaseAdd]
  rw [integral_mul_const]
  have h : (∫ t in Icc (-(1/2):ℝ) (1/2), phase (2*π*u) t) = moment box (2*π*u) := by
    rw [←integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Icc (-(1/2):ℝ) (1/2)
    · simp only [box,indicator_of_mem ht,Complex.ofReal_one,mul_one]
    · simp only [box,indicator_of_notMem ht,Complex.ofReal_zero,mul_zero]
  rw [h,momentBox,show 2*π*u/2=π*u by ring]
  rw [←phaseAdd]; rfl

theorem stepSeries {L : ℝ} (hL : 0<L) (c : ℤ → ℝ)
    (hi : Integrable (stepFunction L c)) (x : ℝ) :
    HasSum (fun j : ℤ => (c j:ℂ) * ((S (x/L):ℂ) * phase (2*π*(x/L)) ((j:ℝ)+1/2)))
      ((L:ℂ)*moment (stepFunction L c) (2*π*x)) := by
  let f := fun t : ℝ => phase (2*π*(x/L)) t * (c ⌊t⌋:ℂ)
  have equiv (t : ℝ) : f (L*t) = phase (2*π*x) t * (stepFunction L c t:ℂ) := by
    unfold f stepFunction phase
    congr 4
    field_simp
  have hf : Integrable f := (integrable_comp_mul_left_iff f hL.ne').mp (by
    simpa only [equiv] using momentIntegrable _ hi (2*π*x))
  have h := hasSum_integral_iUnion (s := leftCell) (f := f) (fun _ => measurableSet_Ico) cellDisjoint
    (by simpa only [leftCell,iUnion_Ico_intCast,integrableOn_univ] using hf : IntegrableOn f (⋃ j, leftCell j))
  have hv (j : ℤ) : (∫ t in leftCell j, f t) =
      (c j:ℂ) * ((S (x/L):ℂ) * phase (2*π*(x/L)) ((j:ℝ)+1/2)) := by
    rw [←phaseCell,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ico
    intro t ht
    change phase _ t * (c ⌊t⌋:ℂ) = _
    rw [Int.floor_eq_iff.mpr ht,mul_comm]
  have eqs : (⋃ j, leftCell j)=univ := iUnion_Ico_intCast ℝ
  rw [eqs,setIntegral_univ] at h
  simp only [hv] at h
  have he := Measure.integral_comp_mul_left f L
  simp only [equiv] at he
  change moment (stepFunction L c) (2*π*x) = |L⁻¹| • ∫ t, f t at he
  rw [abs_of_pos (inv_pos.mpr hL),Complex.real_smul,Complex.ofReal_inv] at he
  rw [he,←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hL.ne' : (L:ℂ)≠0),one_mul]
  exact h
end SplineGap.Dual
