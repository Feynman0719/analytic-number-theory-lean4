import GridGlue
import GeometricInterval
namespace Cubefree.Compact

private theorem length_ok {x Y C : ℝ} {p k : ℕ} (xp : 0<x) (yr : Y=x^(1/7:ℝ))
    (xl : (2:ℝ)^k ≤ x) (chk : 2*p^7 ≤ k^7) (hc : optimal ≤ C) : (p:ℝ)*Y ≤ C*scale x := by
  have h := Real.rpow_le_rpow (show 0 ≤ (2:ℝ)*p^7 by positivity)
    (show (2:ℝ)*p^7 ≤ (k:ℝ)^7 by exact_mod_cast chk) (by norm_num : 0 ≤ (1/7:ℝ))
  rw [Real.mul_rpow (by norm_num) (by positivity),
      ←Real.rpow_natCast_mul (by positivity : 0 ≤ (p:ℝ)),←Real.rpow_natCast_mul (by positivity : 0 ≤ (k:ℝ))] at h
  norm_num at h
  have L := Real.log_le_log (by positivity) xl
  rw [Real.log_pow] at L
  have lp := (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have E := (mul_le_mul_of_nonneg_right h lp).trans L
  have yp : 0<Y := yr ▸ Real.rpow_pos_of_pos xp _
  have H := mul_le_mul_of_nonneg_left E yp.le
  have n : 0 ≤ scale x := by
    unfold scale
    exact mul_nonneg (Real.rpow_nonneg xp.le _) (Real.log_nonneg ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans xl))
  apply le_trans _ (mul_le_mul_of_nonneg_right hc n)
  unfold optimal
  rw [one_div,inv_mul_eq_div]
  apply (le_div_iff₀ (scale_pos (by norm_num : (1:ℝ)<2))).2
  unfold scale
  rw [←yr]
  linarith only [H]

private theorem small_budget {p z L D cost small : ℕ} {Y : ℝ}
    (lp : 0<L) (lo : (L:ℝ) ≤ Y) (zp : 0<z) (dp : 0<D)
    (lg : (D:ℝ)/100 ≤ Real.log (z*Y))
    (sp : small=ceilQ (171*p*unit) 1000+ceilQ (2511*unit) L+
        ceilQ (113*z*unit) D+ceilQ (14690*z*unit) (D^2))
    (budget : small+cost ≤ p*unit) :
    (1748/10000-1/216)*((p:ℝ)*Y)+2509+113/100*(z*Y)/Real.log (z*Y)+
      113/100*(13/10)*(z*Y)/(Real.log (z*Y))^2+(cost:ℝ)/unit*Y+2 ≤ p*Y := by
  have yp : 0<Y := lt_of_lt_of_le (by exact_mod_cast lp) lo
  have el : 0<(L:ℝ) := by exact_mod_cast lp
  have ed : 0<(D:ℝ) := by exact_mod_cast dp
  have ceilR (a b : ℕ) (hb : 0<b) : (a:ℝ)/(b:ℝ) ≤ (ceilQ a b:ℝ) :=
    (div_le_iff₀ (by exact_mod_cast hb)).2 (by exact_mod_cast ceilQ_bound a hb)
  have A := ceilR (171*p*unit) 1000 (by decide)
  have B := ceilR (2511*unit) L lp
  have P := ceilR (113*z*unit) D dp
  have Q := ceilR (14690*z*unit) (D^2) (by positivity)
  rw [sp] at budget
  have T : ((ceilQ (171*p*unit) 1000:ℕ):ℝ)+ceilQ (2511*unit) L+
      ceilQ (113*z*unit) D+ceilQ (14690*z*unit) (D^2)+cost ≤ (p:ℝ)*unit := by exact_mod_cast budget
  push_cast at A B P Q
  have R := div_le_div_of_nonneg_left (show 0 ≤ 113/100*((z:ℝ)*Y) by positivity)
    (show 0<(D:ℝ)/100 by positivity) lg
  have S := div_le_div_of_nonneg_left (show 0 ≤ 113/100*(13/10)*((z:ℝ)*Y) by positivity)
    (show 0<((D:ℝ)/100)^2 by positivity) (pow_le_pow_left₀ (by positivity) lg 2)
  have F := mul_le_mul_of_nonneg_right (show (171*(p:ℝ)*unit)/1000+2511*unit/L+
      113*z*unit/D+14690*z*unit/(D:ℝ)^2+cost ≤ p*unit by linarith only [A,B,P,Q,T]) yp.le
  have V : 1 ≤ Y/(L:ℝ) := (one_le_div el).2 lo
  norm_num [unit] at F ⊢
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,mul_pow] at R S F V ⊢
  linarith only [R,S,F,V,mul_nonneg (Nat.cast_nonneg p) yp.le]

theorem cell_good {i j m : ℕ} {x C : ℝ} (hl : 764 ≤ i) (lo : (edge i:ℝ) ≤ x) (hi : x ≤ edge j)
    (hc : optimal ≤ C) (h : cell i j m=true) : Good C x := by
  let k := i/4
  let p := cut i
  let L := root (edge i) 7
  let U := root (edge j) 7+1
  let z := m*p/4
  let D := 69*(z*L).log2
  let cost := gridCost p L U (edge j+p*U) (6*(j/4+10)) z
  unfold cell at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hp,hpow,lp,el,eu,ph,pr,sp,dp,lg,tot⟩ := h
  change 0<p at hp
  change 4*p ≤ z at pr
  change 0<L at lp
  change _+cost ≤ p*unit at tot
  have pla : 2^k ≤ edge i := by
    change 2^k ≤ (4+i%4)*2^(k-2)
    have e : k=k-2+2 := by dsimp [k]; omega
    calc
      _ = 2^(k-2)*4 := by
        conv_lhs => rw [e,pow_add]
        rfl
      _  ≤  _ := by nlinarith only [Nat.mul_le_mul_right (2^(k-2)) (show 4 ≤ 4+i%4 by omega)]
  have xl : (2:ℝ)^k ≤ x := (show (2:ℝ)^k ≤ edge i by exact_mod_cast pla).trans lo
  have xp := (show (0:ℝ)<2^k by positivity).trans_le xl
  let Y := x^(1/7:ℝ)
  have yp : 0<Y := Real.rpow_pos_of_pos xp _
  have ex : Y^7=x := by dsimp [Y]; rw [←Real.rpow_mul_natCast xp.le]; norm_num
  have l : (L:ℝ) ≤ Y := by
    apply le_of_pow_le_pow_left₀ (n:=7) (by decide) yp.le
    rw [ex]; exact (show (L:ℝ)^7 ≤ edge i by exact_mod_cast el).trans lo
  have u : Y ≤ (U:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=7) (by decide) (by positivity)
    rw [ex]; exact hi.trans (by exact_mod_cast eu)
  have big := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg z : (0:ℝ) ≤ z)
  have Z : 16384 ≤ (z:ℝ)*Y := (show (16384:ℝ) ≤ z*L by exact_mod_cast sp).trans big
  have top : Y^7+(p:ℝ)*Y ≤ (edge j+p*U:ℕ) := by
    push_cast; rw [ex]; exact add_le_add hi (mul_le_mul_of_nonneg_left u (by positivity))
  have H := grid_cert (by omega : 1 ≤ L) l u hp ((show (p:ℝ) ≤ L by exact_mod_cast ph).trans l) top
    (6*(j/4+10)) z Z pr ((Nat.le_add_left cost _).trans tot)
  have bound := Real.log_le_log (show (0:ℝ)<2^(z*L).log2 by positivity)
    ((show (2:ℝ)^(z*L).log2 ≤ z*L by exact_mod_cast lg).trans big)
  rw [Real.log_pow] at bound
  have ll := mul_le_mul_of_nonneg_left (show (69/100:ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
    (Nat.cast_nonneg (z*L).log2 : (0:ℝ) ≤ (z*L).log2)
  have logb : (D:ℝ)/100 ≤ Real.log (z*Y) := by dsimp [D]; push_cast; linarith only [ll,bound]
  have B := small_budget (cost:=cost) lp l (by omega : 0<z) dp logb rfl tot
  have len := length_ok (Y:=Y) xp rfl xl hpow hc
  apply good_of_bad xp.le (by positivity : (0:ℝ) ≤ p*Y) Z len
  rw [ex] at H
  change _ ≤ (cost:ℝ)/unit*Y at H
  linarith only [H,B]
end Cubefree.Compact
