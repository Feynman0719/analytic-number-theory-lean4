import Budget
import TailBlocks
import IntervalSieve
set_option maxRecDepth 8192
namespace Cubefree.Improved
open Finset
local notation "λ₀" => (26/25:ℝ)

theorem good_horizon {s : Setup} (valid : s.valid=true) {x : ℝ} (xp : 0<x)
    (ht : (s.t:ℝ) ≤ Real.log x)
    (margin : (s.margin:ℝ)*Real.log x ≤ (Real.exp (Real.log x/210))^10) : Good s.c x := by
  obtain ⟨cc,c2,tt,mm,p1,mg,ll,aa,nn,cut,_⟩ := s.core_valid valid
  let t := Real.log x
  let y := Real.exp (t/210)
  let p := (s.c:ℝ)*t
  let h := p*y^30
  let H := (s.m:ℝ)*h
  have t0 : 300 ≤ t := (show (300:ℝ) ≤ s.t by exact_mod_cast tt).trans ht
  have tp : 0<t := by linarith
  have yp : 0<y := Real.exp_pos _
  have hy : 1 ≤ y := Real.one_le_exp (by positivity)
  have Pp : 1 ≤ (s.P:ℝ) := by exact_mod_cast p1
  have py : (s.P:ℝ) ≤ p := by unfold Setup.P p; push_cast; exact mul_le_mul_of_nonneg_left ht (by exact_mod_cast cc.le)
  have pp : 0<p := by linarith
  have cp : 0<(s.c:ℝ) := by exact_mod_cast cc
  have hp : 0<h := mul_pos pp (pow_pos yp 30)
  have mp : (8:ℝ) ≤ s.m := by exact_mod_cast mm
  have Ybig := horizon_y t0
  change 1000000000000*t ≤ y^30 at Ybig
  have yl : y^30 ≤ h := le_mul_of_one_le_left (by positivity) (Pp.trans py)
  have Hbig : 16384 ≤ H := by
    dsimp [H]; nlinarith only [mul_le_mul_of_nonneg_right mp hp.le,yl,Ybig,t0]
  have Hpos : 0<H := by linarith
  have powlog (k : ℕ) : Real.log (y^k)=(k:ℝ)*(t/210) := by rw [Real.log_pow,Real.log_exp]
  have ex : y^210=x := by
    apply Real.log_injOn_pos (pow_pos yp 210) xp
    change Real.log (y^210)=Real.log x; rw [powlog]; dsimp [t]; ring
  have pm : p ≤ 2*t := mul_le_mul_of_nonneg_right (by exact_mod_cast c2 : (s.c:ℝ) ≤ 2) tp.le
  have hm : h ≤ 2*y^60 := by
    dsimp [h]; nlinarith only [mul_le_mul_of_nonneg_right
      (show p ≤ 2*y^30 by linarith) (pow_nonneg yp.le 30)]
  have hs : h ≤ 3*(y^210)^(2/3:ℝ) := by
    rw [←Real.rpow_natCast_mul yp.le]; norm_num
    linarith only [hm,pow_le_pow_right₀ hy (by decide : 60≤140),show 0 ≤ y^140 by positivity]
  have loglam : (2/51:ℝ) ≤ Real.log λ₀ := by
    convert Real.le_log_one_add_of_nonneg (by norm_num : (0:ℝ) ≤ 1/25) using 1 <;> norm_num
  let K := ⌈51*t/14⌉₊
  let J := ⌈10*t⌉₊
  have Kj : K ≤ J := Nat.ceil_mono (by linarith)
  have gate {k j : ℕ} (e : (k:ℝ)*(t/210) ≤ (j:ℝ)*(2/51)) : y^k ≤ λ₀^j := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).1
    rw [powlog,Real.log_pow]; exact e.trans (mul_le_mul_of_nonneg_left loglam (Nat.cast_nonneg j))
  have kGate : y^30 ≤ λ₀^K := gate (by linarith only [Nat.le_ceil (51*t/14)])
  have jGate : y^70 ≤ λ₀^J := gate (by linarith only [Nat.le_ceil (10*t),tp.le])
  have hH : y^30 ≤ H := by dsimp [H]; nlinarith only [yl,mul_le_mul_of_nonneg_right mp hp.le,hp.le]
  have cK : y^60 ≤ H*λ₀^K := by nlinarith only [mul_le_mul hH kGate (by positivity) Hpos.le]
  classical
  let poss : ∃ j : ℕ, y^60 ≤ H*λ₀^j := ⟨K,cK⟩
  let n := Nat.find poss
  have nK : n ≤ K := Nat.find_min' poss cK
  have nJ := nK.trans Kj
  have nr : (n:ℝ) ≤ (s.N:ℝ)*t := by
    have B := (Nat.cast_le.mpr nK).trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ 51*t/14)).le
    have st : (0:ℝ)<s.t := by exact_mod_cast (show 0<s.t by omega)
    have V := (one_le_div st).2 ht
    change 1 ≤ t/(s.t:ℝ) at V
    unfold Setup.N; push_cast
    exact B.trans ((add_le_add_right V (51*t/14)).trans_eq (by ring))
  have js : (J:ℝ) ≤ 11*t := by
    have E := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10*t)).le
    dsimp only [J]; linarith only [E,t0]
  have near (j : ℕ) (hj : j<n) : H*λ₀^j ≤ y^60 :=
    (lt_of_not_ge (Nat.find_min poss hj)).le
  have far : y^60 ≤ H*λ₀^n := Nat.find_spec poss
  let b := s.step*s.ds.length
  have endLt : (s.q s.ds.length:ℝ)*h<y^60 := by
    have E : (s.c:ℝ)*(s.q s.ds.length:ℝ)<1000000000000 := by exact_mod_cast cut
    dsimp only [h,p]
    nlinarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right E tp) (pow_pos yp 30),
      mul_le_mul_of_nonneg_right Ybig (pow_nonneg yp.le 30)]
  have qb : (s.q s.ds.length:ℝ)*h=H*λ₀^b := by unfold Setup.q H b; push_cast; ring
  have bn : b ≤ n := by
    by_contra! less
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ λ₀) less.le) Hpos.le
    rw [←qb] at e; exact endLt.not_ge (far.trans e)
  have series := series_bound valid yp (by linarith : 0<(s.P:ℝ)) py (rfl : h=_) hs mm
    (by change 8000 ≤ H; linarith) (by linarith only [Ybig,ht]) (by omega) bn near endLt.le
  let g := J-n
  have eg : n+g=J := by dsimp [g]; omega
  let U := H*λ₀^n
  have Hu : H ≤ U := le_mul_of_one_le_right Hpos.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ λ₀))
  have hHH : h ≤ H := by dsimp [H]; exact le_mul_of_one_le_left hp.le (by linarith)
  have outer := outer_block (M:=U) g yp hs (hHH.trans Hu) (by linarith) far
  let f (j : ℕ) : ℝ := (shell (y^210) h (H*λ₀^j)).card
  have append : ∑ j∈range J,f j=∑ j∈range n,f j+∑ j∈range g,f (n+j) := eg ▸ sum_range_add f n g
  have seriesAll : ∑ j∈range J,f j ≤ (2+(s.a:ℝ)*y^30+20*h/y^10)*n+(s.mass:ℝ)*h+J+2*y^30 := by
    rw [append]
    change (∑ j∈range n,f j) ≤ _ at series
    have shift : (∑ j∈range g,f (n+j)) ≤ g+2*y^30 := by
      dsimp [f]; simp_rw [pow_add,←mul_assoc]; exact outer
    have gj : (g:ℝ) ≤ J := by exact_mod_cast Nat.sub_le J n
    linarith only [series,shift,gj]
  have lH : (s.logH:ℝ) ≤ Real.log H := by
    let a := ⌊(s.m:ℚ)*s.P⌋₊
    have fa := Nat.floor_le (show 0 ≤ (s.m:ℚ)*s.P by positivity)
    have ap : 0<a := Nat.floor_pos.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left p1 (Nat.cast_nonneg s.m : (0:ℚ) ≤ s.m), (show (8:ℚ) ≤ s.m by exact_mod_cast mm)])
    have powa := Nat.log2_self_le (n:=a) (by omega)
    have eqf : (a:ℝ) ≤ (s.m:ℝ)*s.P := by exact_mod_cast fa
    have X := (show (2:ℝ)^a.log2 ≤ a by exact_mod_cast powa).trans (eqf.trans (mul_le_mul_of_nonneg_left py (by positivity)))
    have hl := Real.log_le_log (show 0<(2:ℝ)^a.log2*y^30 by positivity) (show (2:ℝ)^a.log2*y^30 ≤ H by
      dsimp only [H,h]; linarith only [mul_le_mul_of_nonneg_right X (pow_nonneg yp.le 30)])
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,powlog] at hl
    have R := mul_le_mul_of_nonneg_left (show (69/100:ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
      (Nat.cast_nonneg a.log2 : (0:ℝ) ≤ a.log2)
    unfold Setup.logH; push_cast; change (s.t:ℝ)/7+69/100*(a.log2:ℝ) ≤ _
    linarith only [R,hl,ht]
  have cover : y^210+h ≤ (H*λ₀^J)^3 := by
    have V := mul_le_mul (show (2:ℝ) ≤ H by linarith) jGate (by positivity) Hpos.le
    nlinarith only [pow_le_pow_left₀ (by positivity) V 3,hm,pow_le_pow_right₀ hy (by decide : 60≤210),show 0 ≤ y^210 by positivity]
  have hcube : h ≤ H^3 := hHH.trans (by simpa using pow_le_pow_right₀ (show 1 ≤ H by linarith) (by decide : 1≤3))
  have B := total_budget valid ht tp (pow_pos yp 30) (rfl : h=_) (rfl : H=_) lH Ybig margin nr js
  have witness := free_of_shell_sum (J:=J) (by positivity : 0 ≤ y^210) hp.le Hbig hcube cover (by
    change _+(∑ j∈range J,f j)+2 ≤ _
    linarith only [B,seriesAll])
  have eh : h=(s.c:ℝ)*scale x := by
    unfold scale; rw [←ex,←Real.rpow_natCast_mul yp.le]; norm_num
    rw [show Real.log y=t/210 by exact Real.log_exp _]
    dsimp only [h,p]; ring
  rw [ex,eh] at witness
  exact witness
end Cubefree.Improved
