import MR4IntegerMean
import MR4Exceptional

noncomputable section
set_option autoImplicit false
open Finset Filter Complex
namespace MR2016

/-- The small-value contribution on p. 1042. S is an arbitrary separated subset
of the exceptional class. Its size and the dyadic cofactor mean are proved bounds. -/
theorem section_eight_three_small_values {η : ℝ} (ep : 0<η) (eu : η<1/6) : ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop,
    let L := Real.log X
    let H := L^((1:ℝ)/48)
    ∀ b p q h j : ℝ, b≤L/Real.log L → 0<p → p≤q → 2≤h → 1≤j →
    (8/η)*Real.log L≤Real.log p-1 → Real.log q≤Real.sqrt L → h≤Real.exp (Real.sqrt L) →
    ∀ (F : Finset ℕ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (lo hi : ℝ), PositiveMultiplicative f →
    ∀ S : Finset ℝ, (∀ t ∈ S, 0≤t ∧ t≤X ∧ ‖dirBlock F (fun p => (f p:ℂ)) t‖≤L^(-(100:ℝ))) →
    (∀ t ∈ S, ∀ v ∈ S, t≠v → 1≤|t-v|) →
    (∀ t ∈ S, ∃ r ∈ binSet p q h, Real.exp (-(mrAlpha η j)*((r:ℝ)/h))≤‖binPoly p q h f r t‖) →
    (H*L)^2*(∑ t ∈ S, ‖dirBlock F (fun p => (f p:ℂ)) t*cofactorPoly (X/Real.exp b) lo hi t B f‖^2) ≤ C*L^(-(1/50):ℝ) := by
  refine ⟨6*9240,by norm_num,?_⟩
  filter_upwards [exceptional_sample_card ep eu,Real.tendsto_log_atTop.eventually_ge_atTop 6,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (4/η),eventually_ge_atTop (1:ℝ)] with X card l6 llog x1
  intro L H b p q h j bu pp pq h2 j1 low high hmax F B f lo hi hf S range sep fail
  change 6≤L at l6
  change 4/η≤Real.log L at llog
  have xp := zero_lt_one.trans_le x1
  have lp : 0<L := by linarith
  have L1 : 1≤L := by linarith
  have Llog : 0<Real.log L := (Real.log_pos (by linarith : 1<L))
  have bη : b≤η*L/4 := bu.trans (by rw [div_le_iff₀ Llog]; nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ ep).mp llog) lp.le])
  let x := X/Real.exp b
  have xx : 0<x := div_pos xp (Real.exp_pos _)
  have logx : Real.log x=L-b := by rw [Real.log_div xp.ne' (Real.exp_pos _).ne',Real.log_exp]
  have x3 : 3≤x := by
    have v := Real.add_one_le_exp (Real.log x); rw [Real.exp_log xx,logx] at v
    nlinarith only [v,bη,mul_le_mul_of_nonneg_right eu.le lp.le,l6]
  have size := card p q h j pp pq h2 j1 low high hmax f hf S (fun t ht => by rw [abs_of_nonneg (range t ht).1]; exact (range t ht).2.1) sep fail
  have sqx : Real.sqrt X=Real.exp (L/2) := by rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos xp]; congr 1; ring
  have bound : (S.card:ℝ)*(1+Real.sqrt X)/x≤2 := by
    have s1 := (Real.le_sqrt (by norm_num) xp.le).mpr (by linarith : (1:ℝ)^2≤X)
    have decl : Real.exp ((1/2-η/2)*L)*Real.sqrt X≤x := by
      rw [sqx,←Real.exp_add]; apply (Real.le_log_iff_exp_le xx).mp; rw [logx]; nlinarith only [bη,mul_nonneg ep.le lp.le]
    rw [div_le_iff₀ xx]; nlinarith only [decl,mul_le_mul size (by linarith : 1+Real.sqrt X≤2*Real.sqrt X) (by positivity : 0≤1+Real.sqrt X) (Real.exp_pos _).le]
  have diameter (t : ℝ) (ht : t∈S) (v : ℝ) (hv : v∈S) : |t-v|≤X := abs_le.mpr ⟨by linarith [(range t ht).1,(range v hv).2.1],by linarith [(range v hv).1,(range t ht).2.1]⟩
  have E := dyadic_spaced_mean x X x3 xp.le S diameter sep (cofactorCoeff B f lo hi) (fun n hn =>
    cofactor_bounded B f hf lo hi (Nat.cast_pos.mp (xx.trans_le ((mem_dyadic _ xx.le n).mp hn).1)))
  have lx : Real.log (1+X) ≤ 1+L := calc
    _ ≤ Real.log (2*X) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2+L := by rw [Real.log_mul (by norm_num) xp.ne']
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have R : (∑ t ∈ S, ‖cofactorPoly x lo hi t B f‖^2) ≤ 9240*(6*L) := by
    simp_rw [cofactor_eq]; exact E.trans (by linarith only [lx,bound,l6])
  have work : (∑ t ∈ S, ‖dirBlock F (fun p => (f p:ℂ)) t*cofactorPoly x lo hi t B f‖^2) ≤ (L^(-(100:ℝ)))^2*(9240*(6*L)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left R (sq_nonneg _)); rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_; rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (range t ht).2.2 2) (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left work (sq_nonneg (H*L))).trans
  have id : (H*L)^2*((L^(-(100:ℝ)))^2*(9240*(6*L))) = (6*9240)*L^(2*((1:ℝ)/48)+3-200) := by
    rw [mul_pow,show L^(2*((1:ℝ)/48)+3-200)=L^(2*((1:ℝ)/48))*L^(3:ℝ)*L^(-(200:ℝ)) by rw [sub_eq_add_neg,Real.rpow_add lp,Real.rpow_add lp]]
    rw [show L^(2*((1:ℝ)/48))=H^2 by dsimp [H]; rw [←Real.rpow_mul_natCast lp.le]; congr 1; norm_num,show (L^(-(100:ℝ)))^2=L^(-(200:ℝ)) by rw [←Real.rpow_mul_natCast lp.le]; norm_num,show L^(3:ℝ)=L^(3:ℕ) by norm_cast]; ring
  rw [id]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)) (by norm_num)
end MR2016
