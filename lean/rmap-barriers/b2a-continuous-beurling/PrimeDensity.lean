import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Tactic
noncomputable section
open scoped BigOperators
open Set
namespace B2
def beta : ℝ := 3/4
def b (j : ℕ) : ℝ := (1-beta^(j+1))/(j+1).factorial
def m (k : ℕ) : ℝ := k+1
lemma m_pos (k : ℕ) : 0 < m k := by unfold m; positivity
def weight (j k : ℕ) : ℝ := 1/(m k)^(j+2)
def D (j : ℕ) := ∑' k, weight j k
lemma weight_sum (j : ℕ) : Summable (weight j) := by
  unfold weight
  simpa [m] using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega : 1<j+2))
lemma D_one (j : ℕ) : 1 ≤ D j := by
  simpa [weight,m,D] using (weight_sum j).le_tsum (i := 0) (fun k _ ↦ by dsimp [weight,m]; positivity)
lemma b_nn (j : ℕ) : 0 ≤ b j := by
  apply div_nonneg _ (by positivity)
  exact sub_nonneg.mpr (pow_le_one₀ (by norm_num [beta]) (by norm_num [beta]))
def pTerm (t : ℝ) (j : ℕ) := b j / D j * t^j
def p (t : ℝ) := ∑' j, pTerm t j
def q (t : ℝ) := ∑' j, b j*t^j
lemma coeff_bound (j : ℕ) : b j ≤ 1/(j.factorial:ℝ) := by
  unfold b
  calc
    _ ≤ 1/((j+1).factorial:ℝ) := by gcongr; exact sub_le_self _ (by unfold beta; positivity)
    _ ≤ _ := by gcongr; omega
lemma pcoeff (j : ℕ) : 0 ≤ b j / D j ∧ b j / D j ≤ b j :=
  ⟨div_nonneg (b_nn _) (by linarith [D_one j]), div_le_self (b_nn _) (D_one j)⟩
lemma term_bound (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j ∧ c j ≤ 1/(j.factorial:ℝ))
    {t R : ℝ} (ht : |t| ≤ R) (j : ℕ) : ‖c j*t^j‖ ≤ R^j/j.factorial := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hc j).1,abs_pow,div_eq_inv_mul]
  exact mul_le_mul (by simpa using (hc j).2) (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity) (by positivity)
lemma q_sum (t : ℝ) : Summable (fun j ↦ b j*t^j) :=
  (Real.summable_pow_div_factorial |t|).of_norm_bounded (term_bound b (fun j ↦ ⟨b_nn j,coeff_bound j⟩) le_rfl)
lemma p_sum (t : ℝ) : Summable (pTerm t) :=
  (Real.summable_pow_div_factorial |t|).of_norm_bounded
    (term_bound _ (fun j ↦ ⟨(pcoeff j).1,(pcoeff j).2.trans (coeff_bound j)⟩) le_rfl)
lemma p_cont : Continuous p := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let R := |x|+1
  let clamp := fun t : ℝ ↦ max (-R) (min t R)
  have hcl (t) : |clamp t| ≤ R := abs_le.mpr ⟨le_max_left ..,max_le (by dsimp [R]; linarith [abs_nonneg x]) (min_le_right ..)⟩
  have h := continuous_tsum (f := fun j t ↦ pTerm (clamp t) j)
    (fun j ↦ by unfold pTerm clamp; fun_prop) (Real.summable_pow_div_factorial R)
    (fun j t ↦ term_bound _ (fun i ↦ ⟨(pcoeff i).1,(pcoeff i).2.trans (coeff_bound i)⟩) (hcl t) j)
  apply h.continuousAt.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (a := -R) (b := R) (by dsimp [R]; linarith [(abs_le.mp (le_refl |x|)).1]) (by dsimp [R]; linarith [le_abs_self x])] with y hy
  simp [p,clamp,min_eq_left hy.2.le,max_eq_right hy.1.le]
lemma p_pos {t : ℝ} (ht : 0≤t) : 0 < p t := by
  apply lt_of_lt_of_le _ ((p_sum t).le_tsum (i:=0) (fun i _ ↦ mul_nonneg (pcoeff i).1 (pow_nonneg ht i)))
  dsimp [pTerm,b,beta]; have := D_one 0; positivity
set_option maxHeartbeats 1200000 in
lemma powers_density {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun k ↦ p (t/m k)/(m k)^2) (q t) := by
  let a := fun j k ↦ pTerm t j * weight j k
  have hs j : HasSum (a j) (b j*t^j) := by
    convert (weight_sum j).hasSum.mul_left (pTerm t j) using 1
    change b j*t^j = (b j / D j * t^j) * D j; field_simp [(show D j ≠ 0 by linarith [D_one j])]
  have hprod : Summable (fun jk : ℕ × ℕ ↦ a jk.1 jk.2) := by
    apply (summable_prod_of_nonneg (fun jk ↦ ?_)).mpr
    · exact ⟨fun j ↦ (hs j).summable, (q_sum t).congr (fun j ↦ (hs j).tsum_eq.symm)⟩
    · exact mul_nonneg (mul_nonneg (pcoeff _).1 (pow_nonneg ht _)) (by unfold weight; positivity [m_pos jk.2])
  have hk k : HasSum (fun j ↦ a j k) (p (t/m k)/(m k)^2) := by
    apply ((p_sum (t/m k)).hasSum.div_const ((m k)^2)).congr_fun
    intro j; dsimp [a,pTerm,weight]; rw [div_pow,pow_add]; ring
  have h := hprod.prod_symm.hasSum.prod_fiberwise hk
  have total : q t = ∑' k, p (t/m k)/(m k)^2 := calc
    q t = ∑' j, ∑' k, a j k := tsum_congr fun j ↦ (hs j).tsum_eq.symm
    _ = ∑' k, ∑' j, a j k := (Summable.tsum_comm (f := a) hprod).symm
    _ = _ := tsum_congr fun k ↦ (hk k).tsum_eq
  rw [total]; exact h.summable.hasSum
end B2
