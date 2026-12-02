import MR5Hyperbola

noncomputable section
set_option autoImplicit false
open Finset Filter
namespace MR2016

theorem mobius_log_mass : ∃ B : ℝ, 0<B ∧ ∀ N : ℕ, ∀ f : ℕ → ℝ,
    RealMultiplicative f → (∀ n, |f n|≤1) →
    (∑ n ∈ Ioc 0 N,|mobiusDifference f n| *Real.log n) ≤
      B*N*∑ n ∈ Ioc 0 N,mobiusWeight f n := by
  obtain ⟨B,bp,bound⟩ := prime_power_log_sum
  refine ⟨2*B,by positivity,?_⟩
  intro N f fm hf
  apply (Finset.sum_le_sum (fun n h => mobius_log_term f fm hf (Finset.mem_Ioc.mp h).1)).trans
  rw [divisor_hyperbola N (fun m d => 2*|mobiusDifference f m| *primePowerLog d),Finset.mul_sum]
  apply Finset.sum_le_sum; intro m hm
  have mp := (Finset.mem_Ioc.mp hm).1
  have rp : 0<(m:ℝ) := Nat.cast_pos.mpr mp
  have ub : ((N/m:ℕ):ℝ)≤N/(m:ℝ) := by rw [le_div_iff₀ rp]; exact_mod_cast Nat.div_mul_le_self N m
  rw [←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left ((bound (N/m)).trans (mul_le_mul_of_nonneg_left ub bp.le)) (by positivity)).trans_eq
  dsimp [mobiusWeight]; ring

/-- Absolute mean of the Möbius coefficients, uniform in f. -/
theorem mobius_mean_bound : ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℝ,
    RealMultiplicative f → (∀ n, |f n|≤1) →
    (∑ n ∈ Ioc 0 N,|mobiusDifference f n|) ≤
      C*N*Real.exp (primeDistance N f 0)/Real.log N := by
  obtain ⟨A,ap,M⟩ := mobius_log_mass
  obtain ⟨B,bp,E⟩ := mobius_reciprocal_bound
  refine ⟨(1+2*A)*B,by positivity,?_⟩
  have slow := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually slow,eventually_ge_atTop (2:ℕ)] with N small N2
  intro f fm hf
  have np : 0<N := by omega
  have one : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have lp := Real.log_pos one
  let S := Finset.Ioc 0 N
  let W := ∑ n ∈ S,mobiusWeight f n
  let L := Real.log N
  have Wn : 0≤W := Finset.sum_nonneg (fun n _ => by dsimp [mobiusWeight]; positivity)
  have smallLog : L≤Real.sqrt N := by
    simpa only [L,one_mul,Real.norm_of_nonneg lp.le,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),←Real.sqrt_eq_rpow,Real.norm_of_nonneg (Real.sqrt_nonneg _)] using small
  have peak (n : ℕ) (hn : n∈S) :
      |mobiusDifference f n| *L ≤ (N:ℝ)*mobiusWeight f n+2*(|mobiusDifference f n| *Real.log n) := by
    have nm := (mem_Ioc.mp hn).1
    have nr : 0<(n:ℝ) := Nat.cast_pos.mpr nm
    have ln := Real.log_nonneg (by exact_mod_cast nm : 1≤(n:ℝ))
    by_cases b : (n:ℝ)≤Real.sqrt N
    · have u : L*n≤N := (mul_le_mul smallLog b nr.le (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg _))
      have norm : L≤(N:ℝ)/n := (le_div_iff₀ nr).mpr u
      have scale : |mobiusDifference f n| *((N:ℝ)/n)=(N:ℝ)*mobiusWeight f n := by dsimp [mobiusWeight]; ring
      linarith only [mul_le_mul_of_nonneg_left norm (abs_nonneg (mobiusDifference f n)),scale,mul_nonneg (abs_nonneg (mobiusDifference f n)) ln]
    · have a := Real.log_le_log (Real.sqrt_pos.mpr (by positivity : 0<(N:ℝ))) (le_of_not_ge b)
      rw [Real.log_sqrt (Nat.cast_nonneg _)] at a
      have w : 0≤(N:ℝ)*mobiusWeight f n := by dsimp [mobiusWeight]; positivity
      dsimp only [L]; linarith only [w,mul_le_mul_of_nonneg_left (show Real.log N≤2*Real.log n by linarith) (abs_nonneg (mobiusDifference f n))]
  have sum := Finset.sum_le_sum peak
  rw [←Finset.sum_mul,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at sum
  change (∑ n ∈ S,|mobiusDifference f n|)*L≤N*W+2*_ at sum
  have m := M N f fm hf
  change _≤A*N*W at m
  apply (le_div_iff₀ lp).mpr
  calc
    _ ≤ (1+2*A)*N*W := by linarith [show (1+2*A)*N*W=N*W+2*(A*N*W) by ring]
    _ ≤ (1+2*A)*N*(B*Real.exp (primeDistance N f 0)) := mul_le_mul_of_nonneg_left (E N np f fm hf) (by positivity)
    _ = _ := by ring
end MR2016
