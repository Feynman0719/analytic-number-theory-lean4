import Gram
import Mathlib.NumberTheory.Chebyshev

noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory
namespace MR2016

def recip (u : ℝ) (n : ℕ) : ℂ := coeff n / n * phase u n
def prefixSum (N : ℕ) (u t : ℝ) := ∑ n ∈ Finset.range N,
    if Real.log n ≤ t then recip u n else 0
def sharp (N : ℕ) (u a b : ℝ) := prefixSum N u b-prefixSum N u a
def cheb := Real.log 4 + 4
lemma cheb_pos : 0<cheb := by unfold cheb; positivity
lemma phase_norm (u : ℝ) (n : ℕ) : ‖phase u n‖=1 := by
  rw [phase,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.mul_im, Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]; ring_nf; simp
lemma recip_norm (u : ℝ) (n : ℕ) :
    ‖recip u n‖=ArithmeticFunction.vonMangoldt n / n := by
  simp [recip,coeff,phase_norm,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

private lemma prefix_change (N : ℕ) (u a b : ℝ) (hab : a≤b) :
    ‖prefixSum N u b-prefixSum N u a‖ ≤ cheb*Real.exp (b-a) := by
  let T := (Finset.range N).filter fun n : ℕ => a<Real.log n ∧ Real.log n≤b
  have e : prefixSum N u b-prefixSum N u a = ∑ n ∈ T, recip u n := by
    simp only [prefixSum,←Finset.sum_sub_distrib,T,Finset.sum_filter]
    apply Finset.sum_congr rfl; intro n _
    by_cases ha : Real.log n≤a
    · simp [ha,ha.trans hab,not_lt.mpr ha]
    · simp [ha,lt_of_not_ge ha]
  have subset : T ⊆ Finset.Icc 0 ⌊Real.exp b⌋₊ := by
    intro n hn
    refine Finset.mem_Icc.mpr ⟨by omega,Nat.le_floor ?_⟩
    by_cases nz : n=0
    · simpa only [nz,Nat.cast_zero] using (Real.exp_pos b).le
    have h := (Finset.mem_filter.mp hn).2.2
    rwa [←Real.exp_log (by positivity : 0<(n:ℝ)),Real.exp_le_exp]
  have sum_bd := (Finset.sum_le_sum_of_subset_of_nonneg subset
    (fun i _ _ => ArithmeticFunction.vonMangoldt_nonneg (n := i))).trans
    ((Chebyshev.psi_eq_sum_Icc _).symm.le.trans (Chebyshev.psi_le_const_mul_self (Real.exp_pos b).le))
  rw [e]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ n ∈ T, Real.exp (-a)*ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [recip_norm]
      by_cases hz : n=0
      · simp [hz]
      have hn0 : 0<(n:ℝ) := by positivity
      have hα := (Finset.mem_filter.mp hn).2.1
      have hl := Real.exp_lt_exp.mpr hα
      rw [Real.exp_log hn0] at hl
      rw [div_le_iff₀ hn0,Real.exp_neg]
      calc
        _ ≤ ArithmeticFunction.vonMangoldt n*((Real.exp a)⁻¹*(n:ℝ)) :=
          le_mul_of_one_le_right ArithmeticFunction.vonMangoldt_nonneg
            (by rw [← div_eq_inv_mul]; exact (one_le_div (Real.exp_pos a)).mpr hl.le)
        _ = _ := by ring
    _ = Real.exp (-a)*∑ n ∈ T, ArithmeticFunction.vonMangoldt n := (Finset.mul_sum ..).symm
    _ ≤ Real.exp (-a)*(cheb*Real.exp b) := mul_le_mul_of_nonneg_left sum_bd (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_sub,Real.exp_neg]; ring

theorem endpoint_change (N : ℕ) (u t w : ℝ) :
    ‖prefixSum N u (t-w)-prefixSum N u t‖ ≤ cheb*Real.exp |w| := by
  rcases le_total 0 w with hw|hw
  · rw [norm_sub_rev,abs_of_nonneg hw]
    simpa only [show t-(t-w)=w by ring] using prefix_change N u (t-w) t (by linarith)
  · rw [abs_of_nonpos hw]
    simpa only [show (t-w)-t= -w by ring] using prefix_change N u t (t-w) (by linarith)

theorem window_change (N : ℕ) (u a b w : ℝ) :
    ‖sharp N u (a-w) (b-w)-sharp N u a b‖ ≤ 2*cheb*Real.exp |w| := by
  unfold sharp
  rw [show ∀ x y z q : ℂ, x-y-(z-q)=(x-z)-(y-q) by intros; ring]
  exact (norm_sub_le _ _).trans (by linarith [endpoint_change N u a w,endpoint_change N u b w])

end MR2016
