import TailSum
import IntervalSieve
set_option maxRecDepth 8192
namespace Cubefree
open Finset
local notation "λ₀" => (26/25:ℝ)

private theorem exponential_margin {t : ℝ} (ht : 650≤t) :
    1000000*t ≤ (Real.exp (t/210))^10 := by
  have e := Real.pow_div_factorial_le_exp (t/21) (show 0≤t/21 by linarith) 12
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤30)
    (show 30≤t/21 by linarith) 11) (show 0≤t/21 by linarith)
  rw [←Real.exp_nat_mul,show (10:ℕ)*(t/210)=t/21 by ring]
  apply le_trans _ e
  norm_num [Nat.factorial] at *
  rw [pow_succ]
  linarith only [b,ht]

theorem good_large {x : ℝ} (hx : 0<x) (ht : 650≤Real.log x) : Good (13/10) x := by
  let t := Real.log x
  let y := Real.exp (t/210)
  have tp : 0<t := by dsimp [t]; linarith
  have yp : 0<y := Real.exp_pos _
  have hy : 1≤y := Real.one_le_exp (by positivity)
  have ypows (k : ℕ) : Real.log (y^k)=(k:ℝ)*(t/210) := by rw [Real.log_pow,Real.log_exp]
  have ex : y^210=x := by
    apply Real.log_injOn_pos (pow_pos yp 210) hx
    change Real.log (y^210) = Real.log x
    rw [ypows]; dsimp [t]; ring
  let h := 13/10*t*y^30
  let H := 10*h
  have hp : 0<h := by dsimp [h]; positivity
  have hy10 := exponential_margin ht
  change 1000000*t≤y^10 at hy10
  have y30 := pow_le_pow_right₀ hy (by decide : 10≤30)
  have ym : y^30≤h := le_mul_of_one_le_left (by positivity) (by change 1≤13/10*t; change 650≤t at ht; linarith)
  have mg := hy10.trans (y30.trans ym)
  change 650≤t at ht
  have Hbig : 16384≤H := by dsimp [H]; linarith
  have Hp : 0<H := by linarith
  have hump : h≤2*y^40 := by
    have V := mul_le_mul_of_nonneg_right hy10 (show 0≤y^30 by positivity)
    dsimp [h]; nlinarith only [V,mul_nonneg tp.le (pow_nonneg yp.le 30)]
  have hs : h≤3*(y^210)^(2/3:ℝ) := by
    rw [←Real.rpow_natCast_mul yp.le]; norm_num
    have Q := pow_le_pow_right₀ hy (by decide : 40≤140)
    linarith only [hump,Q,show 0≤y^140 by positivity]
  let J := ⌈10*t⌉₊
  let K := ⌈4*t⌉₊
  have KJ : K≤J := Nat.ceil_mono (by linarith)
  have loglam : 1/26 ≤ Real.log λ₀ := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : 0<λ₀) using 1; norm_num
  have powgate {k j : ℕ} (gate : (k:ℝ)*(t/210)*26≤j) : y^k≤λ₀^j := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).1
    rw [ypows,Real.log_pow]
    linarith only [gate,mul_le_mul_of_nonneg_left loglam (Nat.cast_nonneg j : (0:ℝ)≤j)]
  have Kgate : y^30≤λ₀^K := powgate (by linarith only [Nat.le_ceil (4*t),tp.le])
  have Jgate : y^70≤λ₀^J := powgate (by linarith only [Nat.le_ceil (10*t),tp.le])
  have hH : y^30≤H := by dsimp [H]; linarith
  have possible : ∃ j : ℕ, y^60≤H*λ₀^j := ⟨K,by
    have V := mul_le_mul hH Kgate (by positivity) Hp.le
    nlinarith only [V]⟩
  classical
  let n := Nat.find possible
  have nK : n≤K := Nat.find_min' possible (by
    have V := mul_le_mul hH Kgate (by positivity) Hp.le
    nlinarith only [V])
  have nJ := nK.trans KJ
  have ns : (n:ℝ)≤4*t+1 := (Nat.cast_le.mpr nK).trans (Nat.ceil_lt_add_one (by positivity : 0≤4*t)).le
  have js : (J:ℝ)≤10*t+1 := (Nat.ceil_lt_add_one (by positivity : 0≤10*t)).le
  have near (j : ℕ) (hj : j<n) : H*λ₀^j≤y^60 := le_of_lt (lt_of_not_ge (Nat.find_min possible hj))
  have far : y^60≤H*λ₀^n := Nat.find_spec possible
  have S := tail_sum ht hy hy10 (rfl : h=_) hs nJ ns js
    near far
  have hc : h≤H^3 := by
    have V := pow_le_pow_right₀ (show 1≤H by linarith) (by decide : 1≤3)
    dsimp only [H] at V ⊢; simp only [pow_one] at V; linarith only [V,hp.le]
  have cover : y^210+h≤(H*λ₀^J)^3 := by
    have V := mul_le_mul (show (2:ℝ)≤H by linarith) Jgate (by positivity) Hp.le
    have W := pow_le_pow_left₀ (by positivity) V 3
    have Q := pow_le_pow_right₀ hy (by decide : 40≤210)
    nlinarith only [W,hump,Q,show 0≤y^210 by positivity]
  have lh : 90≤Real.log H := by
    have B := Real.log_le_log (pow_pos yp 30) hH
    rw [ypows] at B
    linarith
  have B := div_le_div_of_nonneg_left (show 0≤113/100*H by positivity) (by norm_num : (0:ℝ)<90) lh
  have D := div_le_div_of_nonneg_left (show 0≤113/100*(13/10)*H by positivity)
    (by norm_num : (0:ℝ)<90^2) (pow_le_pow_left₀ (by norm_num) lh 2)
  have witness := free_of_shell_sum (J:=J) (by positivity : 0≤y^210) hp.le Hbig hc cover (by
    change (∑ j∈range J, ((shell (y^210) h (H*λ₀^j)).card:ℝ)) ≤ _ at S
    dsimp only [H] at B D S ⊢
    linarith only [B,D,S,mg,ht])
  have eh : h=(13/10)*scale x := by
    unfold scale
    rw [←ex,←Real.rpow_natCast_mul yp.le]
    norm_num
    rw [show Real.log y=t/210 by exact Real.log_exp _]
    dsimp only [h]; ring
  rw [ex,eh] at witness
  exact witness
theorem large_at_optimal {x C : ℝ} (hx : 2≤x) (ht : 650≤Real.log x)
    (hc : optimal≤C) : Good C x := by
  have e : (2:ℝ)^(1/7:ℝ)≤1105/1000 := by
    apply le_of_pow_le_pow_left₀ (n:=7) (by decide) (by norm_num)
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    norm_num
  have lc := mul_le_mul e Real.log_two_lt_d9.le (Real.log_pos (by norm_num : (1:ℝ)<2)).le (by norm_num)
  have c : (13/10:ℝ)≤optimal := by
    unfold optimal
    apply (le_div_iff₀ (scale_pos (by norm_num : (1:ℝ)<2))).2
    unfold scale
    linarith only [lc]
  obtain ⟨n,hf,hl,hu⟩ := good_large (by linarith) ht
  exact ⟨n,hf,hl,hu.trans (add_le_add_right (mul_le_mul_of_nonneg_right (c.trans hc)
    (scale_pos (by linarith : 1<x)).le) _)⟩
end Cubefree
