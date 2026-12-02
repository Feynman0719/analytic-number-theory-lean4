import FarMass
import DistanceSum
import KernelEstimate
open Real ArithmeticFunction
open scoped BigOperators
noncomputable section
namespace ShortPrimes

theorem inner_zone (S : Finset ℕ) {x u T U : ℝ} (ht : 2≤T) (htx : T≤x)
    (hU : T≤U) (hxu : x≤u) (hux : u≤2*x)
    (zone : ∀ n∈S, u/2≤n ∧ (n:ℝ)≤2*u ∧ 1≤|(n:ℝ)-u|) :
    ∑ n ∈ S, endpointNorm u (1+1/log x) U n ≤ 1152*x*(log (x*T))^2/T := by
  let L := log (x*T)
  have hp : 0<T := by linarith
  have UP : 0<U := by linarith
  have xp : 0<x := by linarith
  have up : 0<u := by linarith
  have lx := (log_le_log (by norm_num : (0:ℝ)<2) (ht.trans htx))
  have lt' := log_le_log (by norm_num : (0:ℝ)<2) ht
  have two := log_two_gt_d9
  have L1 : 1≤L := by dsimp [L]; rw [log_mul xp.ne' hp.ne']; linarith
  have lu : log (2*u) ≤ 2*L := by
    have H := log_le_log up hux
    rw [log_mul (by norm_num) xp.ne'] at H
    dsimp [L]; rw [log_mul (by norm_num) up.ne',log_mul xp.ne' hp.ne']; linarith
  let c := 1+1/log x
  have lp : 0<log x := by linarith
  have cp : 0<c := by dsimp [c]; positivity
  have c3 : c≤3 := by dsimp [c]; have : 1/log x≤2 := (div_le_iff₀ lp).mpr (by linarith); linarith
  let k := 128*x*L/T
  have kp : 0≤k := by dsimp [k]; positivity
  calc _ ≤ ∑ n ∈ S, k*|(n:ℝ)-u|⁻¹ := by
          apply Finset.sum_le_sum; intro n hn
          obtain ⟨lo,hi,gap⟩ := zone n hn
          have np : 0<(n:ℝ) := by linarith
          have pw : (u/n)^c ≤ 8 := calc
            _ ≤ (2:ℝ)^c := rpow_le_rpow (by positivity) ((div_le_iff₀ np).mpr (by linarith)) cp.le
            _ ≤ (2:ℝ)^(3:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) c3
            _ = 8 := by norm_num
          have l := vonMangoldt_le_log.trans ((log_le_log np hi).trans lu)
          have dist := log_distance up np hi
          have lg : 0 < |log (u/n)| := by
            by_contra! H
            have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤2*u) H
            linarith
          have dp : 0 < |(n:ℝ)-u| := by linarith
          have rat : 1/(U*|log (u/n)|) ≤ (4*x/T)*|(n:ℝ)-u|⁻¹ := by
            rw [←div_eq_mul_inv,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
            calc _ ≤ T*(2*u*|log (u/n)|) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left dist hp.le
                 _ ≤ _ := by
                   have := mul_le_mul (show 2*u≤4*x by linarith) hU hp.le (by positivity)
                   nlinarith [mul_le_mul_of_nonneg_right this (abs_nonneg (log (u/n)))]
          apply (endpoint_kernel up cp (by linarith) (by exact_mod_cast np) gap).trans
          change vonMangoldt n * (2*((u/n)^c / _)) ≤ _
          calc _ = (vonMangoldt n * (2*(u/n)^c))*(1/(U*|log (u/n)|)) := by ring
               _ ≤ (2*L*(2*8))*((4*x/T)*|(n:ℝ)-u|⁻¹) := by gcongr
               _ = _ := by dsimp [k]; ring
       _ = k * ∑ n ∈ S, |(n:ℝ)-u|⁻¹ := (Finset.mul_sum ..).symm
       _ ≤ k*(3*(1+log (2*u))) := mul_le_mul_of_nonneg_left
          (distance_sum S (by linarith) (fun n hn => (zone n hn).2)) kp
       _ ≤ k*(9*L) := mul_le_mul_of_nonneg_left (by linarith) kp
       _ = _ := by dsimp [k,L]; ring

theorem outer_zone (S : Finset ℕ) {x u T U : ℝ} (ht : 2≤T) (htx : T≤x)
    (hU : T≤U) (hxu : x≤u) (hux : u≤2*x)
    (zone : ∀ n∈S, ¬(u/2≤n ∧ (n:ℝ)≤2*u) ∧ 1≤|(n:ℝ)-u|) :
    ∑ n ∈ S, endpointNorm u (1+1/log x) U n ≤
      (16*exp 2/Real.log 2)*x*(log (x*T))^2/T := by
  let e := 1/(2*log x)
  let c := 1+1/log x
  have tp : 0<T := by linarith
  have xp : 0<x := by linarith
  have up : 0<u := by linarith
  have lp := log_pos (by linarith : 1<x)
  have ep : 0<e := by dsimp [e]; positivity
  have cp : 0<c := by dsimp [c]; positivity
  have id : 1+2*e=c := by dsimp [c,e]; ring
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  let k := (4*exp 2*x)/(T*Real.log 2)
  have kp : 0≤k := by dsimp [k]; positivity
  calc _ ≤ ∑ n ∈ S, k*(vonMangoldt n/(n:ℝ)^c) := by
          apply Finset.sum_le_sum; intro n hn
          by_cases z : n=0
          · subst n; simp [endpointNorm,cutoffTerm]
          have np : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
          obtain ⟨oz,gap⟩ := zone n hn
          have lg := outside_log up np oz
          have num := upper_power (ht.trans htx) hxu hux
          have bound : 2*u^c/(U*|log (u/n)|) ≤ k := by
            dsimp [k]
            apply div_le_div₀ (by positivity) (by dsimp [c]; linarith) (by positivity)
            exact mul_le_mul hU lg l2.le (by linarith)
          apply (endpoint_kernel up cp (by linarith) (Nat.pos_of_ne_zero z) gap).trans
          change vonMangoldt n*(2*((u/n)^c/_)) ≤ _
          rw [div_rpow up.le np.le]
          calc _ = (2*u^c/(U*|log (u/n)|))*(vonMangoldt n/(n:ℝ)^c) := by ring
               _ ≤ _ := mul_le_mul_of_nonneg_right bound (by positivity)
       _ = k* ∑ n ∈ S, vonMangoldt n/(n:ℝ)^c := (Finset.mul_sum ..).symm
       _ ≤ k*(1/e^2) := mul_le_mul_of_nonneg_left (id ▸ dirichlet_mass S ep) kp
       _ = (16*exp 2/Real.log 2)*x*(log x)^2/T := by dsimp [k,e]; field_simp; ring
       _ ≤ _ := by
          have H := log_nonneg (by linarith : 1≤T)
          rw [log_mul xp.ne' tp.ne']
          gcongr; linarith
end ShortPrimes
