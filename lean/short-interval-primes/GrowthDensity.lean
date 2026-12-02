import CriticalMoment
import SquareInterpolation
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Real Gabriel Fourth Ingham InghamFinish Filter Set MeasureTheory
open scoped Topology
namespace ShortPrimes

theorem growth_density_interior {c : ℝ} (hc : 0≤c) (hc' : c≤1) (grow : CriticalGrowth c) :
    ∃ F : ℝ, 0<F ∧ ∀ σ T : ℝ, 8≤T → 1/2+2/log T≤σ → σ≤1 →
      (zeroCount σ T:ℝ) ≤ F*T^((2+4*c)*(1-σ))*(log T)^3 := by
  obtain ⟨A,hA,left⟩ := critical_left_mass hc hc' grow
  obtain ⟨C,hC,right⟩ := right_window (δ:=1) zero_lt_one
  let D := A+8*C
  have dp : 0<D := by dsimp [D];linarith
  let E := 2/log 2+1+(38/log (30/29)+3)*π*4
  have lpos : 0<log (30/29) := log_pos (by norm_num)
  have ep : 0<E := by dsimp [E];positivity
  let F := 2+3*(2*3^6:ℝ)^2*(Real.exp 18*D)+E
  refine ⟨F,by dsimp [F];positivity,?_⟩
  intro σ T ht hσ hs
  let l := log T
  let d := 1/l
  let X := ⌈T⌉₊-1
  let K := (X:ℝ)+1
  have tp : 0<T := by linarith
  have hceil : 2≤⌈T⌉₊ := by
    by_contra! h
    have t := Nat.le_ceil T
    have v : (⌈T⌉₊:ℝ)≤1 := by exact_mod_cast (show ⌈T⌉₊≤1 by omega)
    linarith
  have succ : X+1=⌈T⌉₊ := by dsimp [X];omega
  have kid : K=(⌈T⌉₊:ℝ) := by dsimp [K];exact_mod_cast succ
  have hk : T≤K := kid ▸ Nat.le_ceil T
  have hk' : K≤T+1 := by rw [kid];exact (Nat.ceil_lt_add_one tp.le).le
  have kp : 0<K := tp.trans_le hk
  have hl : 2≤l := log_large ht
  have lp : 0<l := by linarith
  have lk : l≤log K := log_le_log tp hk
  have dd : 0<d := one_div_pos.mpr lp
  let b := 1/log K
  let β := 1+b
  have bp : 0<b := one_div_pos.mpr (by linarith)
  have bd : b≤d := one_div_le_one_div_of_le lp lk
  have βlo : 1<β := by dsimp [β];linarith
  have βhi : β≤3/2 := by
    have u := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (hl.trans lk)
    dsimp [β,b];linarith
  have hh : 1/2+2*d≤σ := by simpa only [d,l,div_eq_mul_inv,one_mul] using hσ
  have ha : 1/2<σ-d := by linarith
  have ev := ingham_left_integral X ha.le (show σ-d≤σ by linarith) hs (show 2≤T by linarith)
  have win := (ev.and (eventually_left_edge ha)).and ((eventually_lt_nhds dd).filter_mono nhdsWithin_le_nhds)
  obtain ⟨e,⟨ct,he,he1,hx0⟩,hed⟩ := win.exists
  let x := σ-d-e
  have hx : x∈Icc (1/2) β := ⟨hx0,by dsimp [x];linarith⟩
  let w := weight β x
  have hw : w∈Icc 0 1 := strip_weight βlo hx
  let H := D*l^2
  have Hp : 0<H := by dsimp [H];positivity
  have leftM (z : ℂ) (hz : z.re=1/2) : moment (localized X (T+2)) z e (T+e) 2 ≤ T^(1+2*c)*H := by
    apply (left X T e ht hk hk' z hz).trans
    change T^(1+2*c)*(A*l^2) ≤ T^(1+2*c)*(D*l^2)
    gcongr;dsimp [D];linarith
  have rightM (z : ℂ) (hz : z.re=β) : moment (localized X (T+2)) z e (T+e) 2 ≤ H := by
    apply (right X (by omega) T e (by linarith) z hz).trans
    change C*(1+T/K)*log K^2≤D*l^2
    have kt := (div_le_one kp).mpr hk
    have kl := log_bound (by linarith : 2≤T) kp (by linarith : K≤2*T)
    calc
      _ ≤ C*2*(2*l)^2 := by gcongr <;> linarith
      _ = 8*C*l^2 := by ring
      _ ≤ _ := by gcongr;dsimp [D];linarith
  have inter := interpolate_squares (localized_diff X (by linarith : 0<T+2)) βlo hx tp.le
    (by positivity : 0≤T^(1+2*c)*H) Hp.le (localized_bound X (by linarith)) leftM rightM
  change _ ≤ (T^(1+2*c)*H)^(1-w)*H^w at inter
  rw [Real.mul_rpow (Real.rpow_nonneg tp.le _) Hp.le,mul_assoc,← Real.rpow_add Hp,
    sub_add_cancel,Real.rpow_one,← Real.rpow_mul tp.le] at inter
  have den : 0<β-1/2 := by linarith
  have wid : 1-w=(β-x)/(β-1/2) := by
    apply (eq_div_iff den.ne').mpr
    have hi : w*(β-1/2)=x-1/2 := div_mul_cancel₀ _ den.ne'
    linarith only [hi]
  have wd : 1-w≤2*(1-σ)+6*d := by
    rw [wid]; apply (div_le_iff₀ den).mpr
    dsimp [β,x]; nlinarith [mul_nonneg bp.le (show 0≤2*(1-σ)+6*d by linarith)]
  let k := (2+4*c)*(1-σ)
  have kn : 0≤k := mul_nonneg (by linarith) (by linarith)
  have powexp : (1+2*c)*(1-w) ≤ k+18*d := by
    dsimp [k]; nlinarith [mul_le_mul_of_nonneg_left wd (show 0≤1+2*c by linarith),
      mul_nonneg (show 0≤1-c by linarith) dd.le]
  have fixed : T^(18*d)=Real.exp 18 := by rw [rpow_def_of_pos tp];congr 1;dsimp [d,l];field_simp [(show log T≠0 from lp.ne')]
  have tm := Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤T) powexp
  rw [Real.rpow_add tp,fixed] at tm
  let P := T^k*l^2
  have P1 : 1≤P := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) kn) (by nlinarith)
  have lP : l≤P := (show l≤l^2 by nlinarith).trans (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow (by linarith) kn))
  have m := inter.trans (mul_le_mul_of_nonneg_right tm Hp.le)
  have mm : moment (localized X (T+2)) (x:ℂ) e (T+e) 2 ≤ (Real.exp 18*D)*P := m.trans_eq (by dsimp [P,H];ring)
  have lg := log_to_moment X hx.1 (hx.2.trans βhi) he he1 (show 2≤T by linarith) (by norm_num : (1:ℝ)≤2) (le_refl 2)
  simp only [Real.rpow_two,funext (line_eq _)] at lg
  have zb := ct.trans (add_le_add_left (add_le_add_left lg _) _)
  have bound := boundary_bound ht hk hk' he.le he1 hx.1
  change _ ≤ E*l at bound
  change 2*π*((σ-x)*(zeroCount σ T:ℝ)) ≤ (2+3*(2*3^6:ℝ)^2*moment (localized X (T+2)) (x:ℂ) e (T+e) 2)+
    (2/log 2+1)+(2*log (100*(10+(T+e))^6*(1+(X:ℝ))^2)/log (30/29)+3)*π*(4-x) at zb
  rw [show 1+(X:ℝ)=K by dsimp [K];ring] at zb
  have coeff : d≤2*π*(σ-x) := by
    apply (show d≤σ-x by dsimp [x];linarith).trans
    exact le_mul_of_one_le_left (by dsimp [x];linarith) (by linarith only [pi_gt_three])
  have low := mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg (α:=ℝ) (zeroCount σ T))
  have fin : d*(zeroCount σ T:ℝ) ≤ F*P := by
    have cb := bound.trans (mul_le_mul_of_nonneg_left lP ep.le)
    dsimp only [F]; rw [mul_assoc] at low
    linarith only [low,zb,cb,mm,P1]
  have key := mul_le_mul_of_nonneg_right fin lp.le
  have eq : d*(zeroCount σ T:ℝ)*l=(zeroCount σ T:ℝ) := by dsimp [d];field_simp
  rw [eq] at key
  apply key.trans_eq;dsimp [P,l,k];ring
end ShortPrimes
