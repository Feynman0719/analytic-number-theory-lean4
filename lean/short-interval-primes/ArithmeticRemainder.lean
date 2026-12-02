import FarEndpoint
open Real Salt.MR ArithmeticFunction
open scoped BigOperators
noncomputable section
namespace ShortPrimes

private theorem all_endpoint (S : Finset ℕ) {x u T U : ℝ} (ht : 2≤T) (htx : T≤x)
    (hU : T≤U) (cap : U≤2*T) (hx : x≤u) (hu : u≤2*x) :
    ∑ n ∈ S, endpointNorm u (1+1/log x) U n ≤
    (1152+16*exp 2/Real.log 2+4*(‖scale‖+96))*x*(log (x*T))^2/T := by
  let L := log (x*T)
  let c := 1+1/log x
  let P := fun n : ℕ => 1 ≤ |(n:ℝ)-u|
  let A := S.filter P
  let B := S.filter (fun n => ¬P n)
  have ⟨hs,hf⟩ := far_endpoint ht htx hU hx hu
  have off : ∑ n ∈ A, endpointNorm u c U n ≤ (1152+16*exp 2/Real.log 2)*x*L^2/T := by
    apply le_trans _ hf
    calc _ = ∑ n ∈ A, farTerm u c U n := Finset.sum_congr rfl fun n hn => by
               simp [farTerm,show 1 ≤ |(n:ℝ)-u| from (Finset.mem_filter.mp hn).2]
         _ ≤ _ := hs.sum_le_tsum A fun n _ => by unfold farTerm endpointNorm; split_ifs <;> positivity
  have xp : 0<x := by linarith
  have tp : 0<T := by linarith
  have up : 0<u := by linarith
  have lt' := log_le_log (by norm_num : (0:ℝ)<2) ht
  have lx := log_le_log (by norm_num : (0:ℝ)<2) (ht.trans htx)
  have l2 := log_two_gt_d9
  have lp : 0<log x := by linarith
  have c₁ : 1≤c := by dsimp [c]; linarith [one_div_pos.mpr lp]
  have c₃ : c≤3 := by dsimp [c]; have : 1/log x≤2 := (div_le_iff₀ lp).mpr (by linarith); linarith
  have L1 : 1≤L := by dsimp [L]; rw [log_mul xp.ne' tp.ne']; linarith
  have b := nearest_terms (by linarith : 2≤u) c₁ c₃ (by linarith) (by linarith : U≤2*u) B
    (fun n hn => lt_of_not_ge (Finset.mem_filter.mp hn).2)
  have a₂ : log (2*u)≤2*L := by
    have H := log_le_log up hu
    dsimp [L]; rw [log_mul xp.ne' tp.ne', log_mul (by norm_num) up.ne']
    rw [log_mul (by norm_num) xp.ne'] at H
    linarith
  have a₃ : log (1+2*u)≤3*L := by
    have ub : 1+2*u≤(2*x)*4 := by linarith
    have H := log_le_log (by positivity) ub
    rw [log_mul (by positivity) (by norm_num),log_mul (by norm_num) xp.ne',
      show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)] at H
    dsimp [L]; rw [log_mul xp.ne' tp.ne']; linarith
  have near : ∑ n ∈ B, endpointNorm u c U n ≤ 4*(‖scale‖+96)*L^2 := by
    apply b.trans
    calc _ ≤ (2*(2*L))*((‖scale‖+96)*L) := by
              apply mul_le_mul (by linarith) _ (by have := log_nonneg (show 1≤1+2*u by linarith); positivity) (by positivity)
              nlinarith [mul_nonneg (norm_nonneg scale) (sub_nonneg.mpr L1)]
         _ = _ := by ring
  have t := mul_le_mul_of_nonneg_left htx (show 0≤4*(‖scale‖+96)*L^2 by positivity)
  change ∑ n ∈ S, endpointNorm u c U n ≤ _ 
  rw [← Finset.sum_filter_add_sum_filter_not S P]
  apply (add_le_add off near).trans
  change _ ≤ _*x*L^2/T
  rw [le_div_iff₀ tp,add_mul,div_mul_cancel₀ _ tp.ne']
  linarith only [t]

/-- All arithmetic errors in the previously verified common-height explicit formula. -/
theorem arithmetic_remainder_bound : ∃ C : ℝ, 0<C ∧ ∀ x h T U : ℝ,
    2≤T → T≤x → 0<h → h≤x → T≤U → U≤2*T →
    let c := 1+1/log x
    Summable (fun n => ‖perronRemainderTerm x (x+h) c U n‖) ∧
      (∑' n, ‖perronRemainderTerm x (x+h) c U n‖) ≤ C*x*(log (x*T))^2/T := by
  let K := 1152+16*exp 2/Real.log 2+4*(‖scale‖+96)
  refine ⟨2*K,by dsimp [K]; positivity,?_⟩
  intro x h T U ht htx hh hx hU cap c
  have bound (S : Finset ℕ) :
      ∑ n ∈ S, ‖perronRemainderTerm x (x+h) c U n‖ ≤ 2*K*x*(log (x*T))^2/T := by
    have diff (n : ℕ) : ‖perronRemainderTerm x (x+h) c U n‖ ≤
        endpointNorm (x+h) c U n + endpointNorm x c U n := by
      unfold perronRemainderTerm endpointNorm
      rw [show ∀ a b d e f g : ℂ, a*(b-d)-e*(f-g)=(a*b-e*f)-(a*d-e*g) by intros; ring]
      exact norm_sub_le .. 
    apply (Finset.sum_le_sum (fun n _ => diff n)).trans
    rw [Finset.sum_add_distrib]
    apply (add_le_add (all_endpoint S ht htx hU cap (u := x+h) (by linarith) (by linarith))
      (all_endpoint S ht htx hU cap le_rfl (by linarith))).trans_eq
    dsimp [K]; ring
  exact ⟨summable_of_sum_le (fun n => norm_nonneg _) bound,Real.tsum_le_of_sum_le (fun n => norm_nonneg _) bound⟩
end ShortPrimes
