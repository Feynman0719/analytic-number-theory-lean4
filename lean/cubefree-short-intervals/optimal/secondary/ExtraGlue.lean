import ExtraDefs
import GridGlue
import PrimeFive
namespace Cubefree.Improved
open _root_.Cubefree.Compact
private theorem small_budget {p z L D cost small : ℕ} {Y : ℝ}
    (lp : 0<L) (lo : (L:ℝ) ≤ Y) (zp : 0<z) (dp : 0<D)
    (lg : (D:ℝ)/100 ≤ Real.log (z*Y))
    (sp : small=ceilQ (16918*p*unit) 100000+ceilQ (2512*unit) L+
        ceilQ (113*z*unit) D+ceilQ (14690*z*unit) (D^2))
    (budget : small+cost ≤ p*unit) :
    (1748/10000-1/216-1/1000)*((p:ℝ)*Y)+2509+113/100*(z*Y)/Real.log (z*Y)+
      113/100*(13/10)*(z*Y)/(Real.log (z*Y))^2+(cost:ℝ)/unit*Y+3 ≤ p*Y := by
  have yp : 0<Y := lt_of_lt_of_le (by exact_mod_cast lp) lo
  have el : 0<(L:ℝ) := by exact_mod_cast lp
  have ed : 0<(D:ℝ) := by exact_mod_cast dp
  have ceilR (a b : ℕ) (hb : 0<b) : (a:ℝ)/(b:ℝ) ≤ (ceilQ a b:ℝ) :=
    (div_le_iff₀ (by exact_mod_cast hb)).2 (by exact_mod_cast ceilQ_bound a hb)
  have A := ceilR (16918*p*unit) 100000 (by decide)
  have B := ceilR (2512*unit) L lp
  have P := ceilR (113*z*unit) D dp
  have Q := ceilR (14690*z*unit) (D^2) (by positivity)
  rw [sp] at budget
  have T : ((ceilQ (16918*p*unit) 100000:ℕ):ℝ)+ceilQ (2512*unit) L+
      ceilQ (113*z*unit) D+ceilQ (14690*z*unit) (D^2)+cost ≤ (p:ℝ)*unit := by exact_mod_cast budget
  push_cast at A B P Q
  have R := div_le_div_of_nonneg_left (show 0 ≤ 113/100*((z:ℝ)*Y) by positivity)
    (show 0<(D:ℝ)/100 by positivity) lg
  have S := div_le_div_of_nonneg_left (show 0 ≤ 113/100*(13/10)*((z:ℝ)*Y) by positivity)
    (show 0<((D:ℝ)/100)^2 by positivity) (pow_le_pow_left₀ (by positivity) lg 2)
  have F := mul_le_mul_of_nonneg_right (show (16918*(p:ℝ)*unit)/100000+2512*unit/L+
      113*z*unit/D+14690*z*unit/(D:ℝ)^2+cost ≤ p*unit by linarith only [A,B,P,Q,T]) yp.le
  have V : 1 ≤ Y/(L:ℝ) := (one_le_div el).2 lo
  norm_num [unit] at F ⊢
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,mul_pow] at R S F V ⊢
  linarith only [R,S,F,V,mul_nonneg (Nat.cast_nonneg p) yp.le]

private theorem log_factor {u v : ℝ} (up : 0<u) (vp : 0<v) :
    (v-u)/v+Real.log u ≤ Real.log v := by
  have E := Real.one_sub_inv_le_log_of_pos (div_pos vp up)
  rw [Real.log_div vp.ne' up.ne'] at E
  have A : (v-u)/v=1-(v/u)⁻¹ := by field_simp
  linarith only [A,E]

private theorem logfloor {z L : ℕ} {Y : ℝ} (lo : (L:ℝ) ≤ Y) (lb : 16384 ≤ z*L)
    (powb : 2^(z*L).log2 ≤ z*L) : (logCut z L:ℝ)/100 ≤ Real.log (z*Y) := by
  let v := z*L
  let b := v.log2
  let a := 2^b
  have vp : 0<(v:ℝ) := by exact_mod_cast (show 0<v by dsimp [v]; omega)
  have ap : 0<(a:ℝ) := by dsimp [a]; positivity
  have E := log_factor ap vp
  rw [show (a:ℝ)=(2:ℝ)^b by exact_mod_cast rfl,Real.log_pow] at E
  have V := Real.log_le_log vp (show (v:ℝ) ≤ z*Y by dsimp [v]; push_cast; exact mul_le_mul_of_nonneg_left lo (by positivity))
  have c₁ : ((6931*b/100:ℕ):ℝ)*100 ≤ 6931*(b:ℝ) := by exact_mod_cast Nat.div_mul_le_self (6931*b) 100
  have c₂ : ((100*(v-a)/v:ℕ):ℝ)*(v:ℝ) ≤ 100*((v-a:ℕ):ℝ) := by exact_mod_cast Nat.div_mul_le_self (100*(v-a)) v
  rw [Nat.cast_sub powb] at c₂
  have C := (le_div_iff₀ vp).2 c₂
  have B := mul_le_mul_of_nonneg_left (show (6931/10000:ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
    (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  change ((6931*b/100+100*(v-a)/v:ℕ):ℝ)/100 ≤ _
  rw [Nat.cast_add]
  rw [←show (a:ℝ)=(2:ℝ)^b by exact_mod_cast rfl] at E
  simp only [div_eq_mul_inv] at C E ⊢
  linarith only [c₁,C,B,E,V]

private theorem len_extra {i d t p : ℕ} {x Y : ℝ} (ii : 160 ≤ i)
    (low : (X i:ℝ) ≤ x) (ht : (t:ℝ) ≤ Real.log x) (xp : 0<x) (eY : Y=x^(1/7:ℝ))
    (dp : 0<d) (H : d*p≤t ∨ d*p*1000000*(32+i%32)≤numerator i) :
    (p:ℝ)*Y ≤ 1/(d:ℝ)*scale x := by
  let k := i/32
  let a := i%32
  have k5 : k-5+5=k := by dsimp [k]; omega
  have e : (X i:ℝ)=(2:ℝ)^k*((32+a)/32) := by
    unfold X; push_cast
    rw [←k5,pow_add]; dsimp only [k,a]; ring
  have numlog : (d:ℝ)*p ≤ Real.log x := by
    rcases H with easy|strong
    · exact (show (d:ℝ)*p ≤ t by exact_mod_cast easy).trans ht
    have V := Real.log_le_log (show 0<(2:ℝ)^k*((32+a)/32) by positivity) (e ▸ low)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at V
    have E := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<(32+a)/32 by positivity)
    have A : 1-(((32+(a:ℝ))/32)⁻¹)=(a:ℝ)/(32+a) := by field_simp; ring
    rw [A] at E
    have N : (d:ℝ)*p*1000000*(32+a) ≤ (k:ℝ)*693147*(32+a)+1000000*a := by exact_mod_cast strong
    have nz : 0<(32:ℝ)+a := by positivity
    have hn : (d:ℝ)*p-(k:ℝ)*(693147/1000000) ≤ (a:ℝ)/(32+a) :=
      (le_div_iff₀ nz).2 (by linarith only [N])
    have B := mul_le_mul_of_nonneg_left (show (693147/1000000:ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
      (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    linarith only [hn,B,E,V]
  have P := mul_le_mul_of_nonneg_right numlog (show 0 ≤ Y by rw [eY]; positivity)
  have dpos : 0<(d:ℝ) := by exact_mod_cast dp
  unfold scale; rw [←eY,one_div,inv_mul_eq_div,le_div_iff₀ dpos]
  linarith only [P]

theorem row_of_grid {i j d t z total : ℕ} (ii : 160 ≤ i) (ch : extraCheck i j d t z total=true)
    (G : gridCost (lengthN i d t) (root (X i) 7) (root (X j) 7+1)
      (X j+lengthN i d t*(root (X j) 7+1)) (6*(j/32+10)) z ≤ total) : goodRow i j d t := by
  intro x lo hi ht
  let p := lengthN i d t
  let L := root (X i) 7
  let U := root (X j) 7+1
  let D := logCut z L
  let cost := gridCost p L U (X j+p*U) (6*(j/32+10)) z
  unfold extraCheck at ch
  simp only [decide_eq_true_eq] at ch
  obtain ⟨hp,dp,len,lp,el,eu,ph,pr,sp,dd,lg,tot⟩ := ch
  change 0<p at hp
  change 0<L at lp
  change 4*p≤z at pr
  change cost≤total at G
  change _+total≤p*unit at tot
  have xp := (show 0<(X i:ℝ) by dsimp [X]; positivity).trans_le lo
  let Y := x^(1/7:ℝ)
  have yp : 0<Y := Real.rpow_pos_of_pos xp _
  have ex : Y^7=x := by dsimp [Y]; rw [←Real.rpow_mul_natCast xp.le]; norm_num
  have l : (L:ℝ)≤Y := by
    apply le_of_pow_le_pow_left₀ (n:=7) (by decide) yp.le
    rw [ex]; exact (show (L:ℝ)^7≤X i by exact_mod_cast el).trans lo
  have u : Y≤(U:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=7) (by decide) (by positivity)
    rw [ex]; exact hi.trans (by exact_mod_cast eu)
  have Z : 16384≤(z:ℝ)*Y := (show (16384:ℝ)≤z*L by exact_mod_cast sp).trans (mul_le_mul_of_nonneg_left l (by positivity))
  have top : Y^7+(p:ℝ)*Y≤(X j+p*U:ℕ) := by
    push_cast; rw [ex]; exact add_le_add hi (mul_le_mul_of_nonneg_left u (by positivity))
  have H := grid_cert (by omega : 1≤L) l u hp ((show (p:ℝ)≤L by exact_mod_cast ph).trans l) top
    (6*(j/32+10)) z Z pr (show cost≤p*unit by omega)
  have B := small_budget (cost:=total) lp l (by omega : 0<z) dd (logfloor l sp lg) rfl tot
  have lenH := len_extra (p:=p) (Y:=Y) ii lo ht xp rfl dp len
  apply good_of_bad_five xp.le (by positivity : (0:ℝ)≤p*Y) Z lenH
  rw [ex] at H
  change _≤(cost:ℝ)/unit*Y at H
  have eg := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast G : (cost:ℝ)≤total) (by positivity : 0≤(unit:ℝ))) yp.le
  linarith only [H,B,eg]

theorem extra_join {a b c d t : ℕ} (l : goodRow a b d t) (r : goodRow b c d t) : goodRow a c d t := by
  intro x hl hu ht
  by_cases small : x≤X b
  · exact l x hl small ht
  · exact r x (lt_of_not_ge small).le hu ht
end Cubefree.Improved
