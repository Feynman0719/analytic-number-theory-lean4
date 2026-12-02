import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Real Filter Chebyshev
open scoped Topology
namespace ShortPrimes

theorem prime_in_interval {x y : ℝ} (hx : 0≤x) (xy : x≤y) (inc : theta x<theta y) :
    ∃ p : ℕ, p.Prime ∧ x<p ∧ (p:ℝ)≤y := by
  by_contra! h
  have eq : Nat.primesLE ⌊y⌋₊ = Nat.primesLE ⌊x⌋₊ := by
    ext p
    simp only [Nat.mem_primesLE,Nat.le_floor_iff (hx.trans xy),Nat.le_floor_iff hx]
    exact ⟨fun ⟨py,hp⟩ => ⟨le_of_not_gt (fun px => (h p hp px).not_ge py),hp⟩,
      fun ⟨px,hp⟩ => ⟨px.trans xy,hp⟩⟩
  simp [theta_eq_sum_primesLE,eq] at inc

theorem primes_of_psi_limit {b : ℝ} (hb : 1/2<b) (hb' : b≤1)
    (H : Tendsto (fun x : ℝ => (psi (x+x^b)-psi x)/x^b) atTop (𝓝 1)) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x<p ∧ (p:ℝ)≤x+x^b := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  have grow := (tendsto_rpow_atTop (by linarith : 0<b-1/2)).eventually_gt_atTop (4*(|C|+1))
  filter_upwards [grow,eventually_ge_atTop (1:ℝ),H.eventually_const_lt (by norm_num : (1/2:ℝ)<1)] with x h hx hpsi
  have xp : 0<x := by linarith
  have hp := rpow_pos_of_pos xp b
  have dom : x^b≤x := by simpa using rpow_le_rpow_of_exponent_le hx hb'
  have sq : √(x+x^b)≤2*√x := by
    nlinarith [Real.sq_sqrt (show 0≤x+x^b by linarith),Real.sq_sqrt xp.le,
      Real.sqrt_nonneg (x+x^b),Real.sqrt_nonneg x,sq_nonneg (√(x+x^b)-2*√x)]
  have cut := mul_lt_mul_of_pos_left h (Real.sqrt_pos.mpr xp)
  rw [sqrt_eq_rpow,← rpow_add xp,show 1/2+(b-1/2)=b by ring] at cut
  rw [← sqrt_eq_rpow] at cut
  have upper := (hC (x+x^b)).trans (mul_le_mul (le_abs_self C) sq (sqrt_nonneg _) (abs_nonneg _))
  apply prime_in_interval xp.le (by linarith)
  change 1/2 < (psi (x+x^b)-psi x)/x^b at hpsi
  have := (lt_div_iff₀ hp).mp hpsi
  nlinarith [theta_le_psi x, Real.sqrt_nonneg x]

theorem gap_from_short_intervals
    (H : ∀ b : ℝ, 5/8<b → b<1 → Tendsto
      (fun x : ℝ => (psi (x+x^b)-psi x)/x^b) atTop (𝓝 1)) :
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      (Nat.nth Nat.Prime (n+1):ℝ)-(Nat.nth Nat.Prime n:ℝ)
        ≤ C*(Nat.nth Nat.Prime n:ℝ)^(5/8+ε) := by
  intro ε he
  let b := 5/8+min (ε/2) (1/8)
  have lo : 5/8<b := by dsimp [b]; linarith [lt_min (by linarith : 0<ε/2) (by norm_num : (0:ℝ)<1/8)]
  have hi : b<1 := by dsimp [b]; linarith [min_le_right (ε/2) (1/8)]
  have ub : b≤5/8+ε := by dsimp [b]; linarith [min_le_left (ε/2) (1/8)]
  have top : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [top.eventually (primes_of_psi_limit (by linarith : 1/2<b) hi.le (H b lo hi)),
    top.eventually (eventually_ge_atTop (1:ℝ))] with n h hn
  obtain ⟨p,hp,lower,upper⟩ := h
  have bound : Nat.nth Nat.Prime (n+1)≤p := by
    by_contra! bad
    have notgt := Nat.le_nth_of_lt_nth_succ bad hp
    exact lower.not_ge (by exact_mod_cast notgt)
  have eb := Real.rpow_le_rpow_of_exponent_le hn ub
  have lifted : (Nat.nth Nat.Prime (n+1):ℝ)≤p := by exact_mod_cast bound
  linarith
end ShortPrimes
