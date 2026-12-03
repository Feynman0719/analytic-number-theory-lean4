import IntervalSieve
import ShellAggregate
open Finset
namespace Cubefree

private noncomputable abbrev ratDecay : ℝ := 9922/10000
private noncomputable abbrev lam : ℝ := 26/25

theorem triple_sum_geometric {x h H Z : ℝ} (hx : 0<x) (hs : h≤3*x^(2/3:ℝ))
    (hm : 4*h≤H) (hH : 1000≤H) (hZ : 0<Z) (hu : x≤2*H*Z^5) (J : ℕ) :
    (∑ j ∈ range J, ((shell x h (H*lam^j)).card:ℝ)) ≤
      2*J+(2/25)*Z/(1-ratDecay) := by
  have hp : 0<H := by linarith
  have one (j : ℕ) : ((shell x h (H*lam^j)).card:ℝ) ≤ 2+(2/25)*Z*ratDecay^j := by
    let M := H*lam^j
    let z := Z*ratDecay^j
    have zg : 0<z := by dsimp [z,ratDecay]; positivity
    have Mge : H≤M := le_mul_of_one_le_right hp.le (one_le_pow₀ (by norm_num : (1:ℝ)≤lam))
    have m := hp.trans_le Mge
    have nz := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=j) (by norm_num : 1≤lam*ratDecay^5))
      (show 0≤2*H*Z^5 by positivity)
    have eq : 2*H*Z^5*(lam*ratDecay^5)^j=2*M*z^5 := by
      dsimp [M,z]
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm 5 j]
      ring
    rw [eq,mul_one] at nz
    have X : x≤2*M*z^5 := hu.trans nz
    have Apos : 0<2*M-329/2500*h := by linarith
    have A : M/z ≤ gapFloor M h x := by
      apply le_of_pow_le_pow_left₀ (n:=5) (by decide)
        (Real.rpow_nonneg (by positivity) _)
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
      rw [div_pow]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have V : 15*x ≤ 16*(2*M-329/2500*h)*z^5 := by
        nlinarith only [X,mul_le_mul_of_nonneg_right
          (show 30*M≤16*(2*M-329/2500*h) by linarith) (pow_nonneg zg.le 5)]
      nlinarith only [mul_le_mul_of_nonneg_left V (pow_nonneg m.le 5)]
    have B := shell_triple_bound hx hs (hm.trans Mge) (hH.trans Mge)
    change ((shell x h M).card:ℝ) ≤ 2+2*(lam*M-M)/gapFloor M h x at B
    have pp := (div_pos m zg).trans_le A
    have Az := (div_le_iff₀ zg).1 A
    have S : 2*(lam*M-M)/gapFloor M h x≤(2/25)*z := by
      apply (div_le_iff₀ pp).2
      dsimp [lam]
      linarith only [Az]
    linarith only [B,S,show (2/25)*z=(2/25)*Z*ratDecay^j by dsimp [z]; ring]
  have T := sum_le_sum (s:=range J) (fun j _ => one j)
  rw [sum_add_distrib,←mul_sum] at T
  simp only [sum_const,card_range,nsmul_eq_mul] at T
  have g := geom_sum_mul_neg ratDecay J
  have P : (∑ j∈range J,ratDecay^j)≤1/(1-ratDecay) := by
    apply (le_div_iff₀ (by norm_num)).2
    rw [g]
    have : 0≤ratDecay^J := by dsimp [ratDecay]; positivity
    linarith
  have U := mul_le_mul_of_nonneg_left P (show 0≤(2/25)*Z by positivity)
  rw [mul_one_div] at U
  linarith only [T,U]
end Cubefree
