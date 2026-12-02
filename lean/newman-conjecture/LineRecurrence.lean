import XiLine
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
open MeasureTheory Complex Real Set Filter
open scoped Topology
namespace Newman

theorem simultaneous_return (a : ℕ → ℝ) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
      ∀ n, Tendsto (fun j => Complex.exp ((T j*a n : ℝ)*I)) atTop (𝓝 1) := by
  let f (j n : ℕ) := Circle.exp ((j:ℝ)*a n)
  obtain ⟨p,k,hk,hlim⟩ := CompactSpace.tendsto_subseq f
  let T (j : ℕ) : ℝ := (k (j+j):ℝ) - k j
  have hn (i j : ℕ) : k i + j ≤ k (i+j) := by
    induction j with
    | zero => simp
    | succ j h => exact Nat.succ_le_of_lt (h.trans_lt (hk (by omega)))
  have ht : Tendsto T atTop atTop := by
    apply tendsto_atTop_mono (f := fun j : ℕ => (j:ℝ)) _ tendsto_natCast_atTop_atTop
    intro j
    dsimp [T]
    have h : (k j:ℝ)+j ≤ k (j+j) := by exact_mod_cast hn j j
    linarith
  refine ⟨T,ht,fun n => ?_⟩
  have ha := (tendsto_pi_nhds.mp hlim n)
  have hj : Tendsto (fun j : ℕ => j+j) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun j => Nat.le_add_right _ _) tendsto_id
  have hquot := ((ha.comp hj).div' ha)
  have hc : Tendsto (fun j => Circle.exp (T j*a n)) atTop (𝓝 1) := by
    simpa [T,sub_mul,Circle.exp_sub,f,Function.comp_def] using hquot
  exact_mod_cast (continuous_subtype_val.tendsto (1:Circle)).comp hc

def linePoint (T : ℝ) : ℂ := 2+I*T

private theorem term_split (n : ℕ) (v T : ℝ) :
    1/((n:ℂ)+1)^(linePoint (T+v)) =
      (1/((n:ℂ)+1)^(linePoint v))*Complex.exp ((T*(-Real.log ((n:ℝ)+1)) : ℝ)*I) := by
  have hpos : 0<(n:ℝ)+1 := by positivity
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast hpos.ne'
  have hlog : Complex.log ((n:ℂ)+1) = (Real.log ((n:ℝ)+1):ℂ) := by
    simpa only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] using (Complex.ofReal_log hpos.le).symm
  simp only [cpow_def_of_ne_zero hn,one_div,← Complex.exp_neg,← Complex.exp_add,hlog,linePoint]
  congr 1
  push_cast
  ring

theorem zeta_line_return : ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
    ∀ v : ℝ, Tendsto (fun j => riemannZeta (linePoint (T j+v))) atTop
      (𝓝 (riemannZeta (linePoint v))) := by
  obtain ⟨T,hT,h⟩ := simultaneous_return (fun n => -Real.log ((n:ℝ)+1))
  refine ⟨T,hT,fun v => ?_⟩
  have hr (t : ℝ) : 1<(linePoint t).re := by norm_num [linePoint]
  simp_rw [zeta_eq_tsum_one_div_nat_add_one_cpow (hr _)]
  apply tendsto_tsum_of_dominated_convergence (bound := fun n : ℕ => 1/((n:ℝ)+1)^(2:ℝ))
  · apply ((Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)).congr
    intro n
    rw [abs_of_nonneg (by positivity : (0:ℝ)≤n+1)]
  · intro n
    simp_rw [term_split n v]
    simpa using (h n).const_mul (1/((n:ℂ)+1)^(linePoint v))
  · filter_upwards with j n
    simp only [norm_div,← Complex.ofReal_natCast n,← Complex.ofReal_one,← Complex.ofReal_add,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0<(n:ℝ)+1)]
    simp [linePoint]

end Newman
