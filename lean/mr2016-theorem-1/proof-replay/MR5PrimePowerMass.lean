import MR5Mobius
import Mathlib.NumberTheory.Chebyshev

noncomputable section
set_option autoImplicit false
open Finset ArithmeticFunction
namespace MR2016

def primePowerLog (d : ℕ) : ℝ := if IsPrimePow d then Real.log d else 0

lemma primePowerLog_nonneg (d : ℕ) : 0≤primePowerLog d := by
  unfold primePowerLog; split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  exact le_rfl

/-- Weighting each prime power by log(p^k), including its multiplicity k,
still gives a linear Chebyshev bound. -/
theorem prime_power_log_sum : ∃ B : ℝ, 0<B ∧ ∀ N : ℕ,
    ∑ d ∈ Ioc 0 N,primePowerLog d≤B*N := by
  let B := Real.log 4+32/Real.log 2
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro N
  obtain rfl|np := Nat.eq_zero_or_pos N
  · simp
  have one : 1≤(N:ℝ) := by exact_mod_cast np
  have rp := zero_lt_one.trans_le one
  let L := Real.log N
  have ln : 0≤L := Real.log_nonneg one
  let W := Finset.Ioc 0 N
  let v := fun d : ℕ => if d.Prime then Real.log d else 0
  have th : (∑ d ∈ W,v d)=Chebyshev.theta N := by simp [W,v,Chebyshev.theta,sum_filter]
  have ps : (∑ d ∈ W,vonMangoldt d)=Chebyshev.psi N := by simp [W,Chebyshev.psi]
  have bd (d : ℕ) (hd : d∈W) : primePowerLog d≤v d+(L/Real.log 2)*(vonMangoldt d-v d) := by
    by_cases pp : d.Prime
    · simp [primePowerLog,pp.prime.isPrimePow,v,pp,vonMangoldt_apply_prime pp]
    by_cases pw : IsPrimePow d
    · have ml : Real.log 2≤Real.log d.minFac := Real.log_le_log (by norm_num) (by exact_mod_cast (Nat.minFac_prime pw.one_lt.ne').two_le)
      have ub : Real.log d≤L := Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Ioc.mp hd).1) (by exact_mod_cast (Finset.mem_Ioc.mp hd).2)
      simp only [primePowerLog,ite_eq_left pw,v,ite_eq_right pp,vonMangoldt_apply,sub_zero,zero_add]
      apply ub.trans
      calc
        L = (L/Real.log 2)*Real.log 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left ml (div_nonneg ln lp.le)
    · simp [primePowerLog,v,pp,pw,vonMangoldt_apply]
  have s := Finset.sum_le_sum bd
  rw [sum_add_distrib,←Finset.mul_sum,sum_sub_distrib,th,ps] at s
  have extra := Chebyshev.psi_sub_theta_le one
  have sq : L^2≤16*Real.sqrt N := by
    have e := Real.add_one_le_exp (L/4)
    have b : L≤4*Real.exp (L/4) := by linarith
    have b2 := pow_le_pow_left₀ ln b 2
    have id : Real.exp (L/4)^2=Real.sqrt N := by
      rw [pow_two,←Real.exp_add,Real.sqrt_eq_rpow,Real.rpow_def_of_pos rp]
      dsimp only [L]; congr 1; ring
    nlinarith only [b2,id]
  have factor : L/Real.log 2*(2*Real.sqrt N*L) ≤ (32/Real.log 2)*N := by
    calc
      _ = (2/Real.log 2)*(Real.sqrt N*L^2) := by ring
      _ ≤ (2/Real.log 2)*(Real.sqrt N*(16*Real.sqrt N)) := by gcongr
      _ = _ := by have ss := Real.sq_sqrt rp.le; linear_combination (32/Real.log 2)*ss
  apply s.trans
  have b := mul_le_mul_of_nonneg_left extra (div_nonneg ln lp.le)
  dsimp only [B,L] at *; linarith only [b,factor,Chebyshev.theta_le_log4_mul_x rp.le]
end MR2016
