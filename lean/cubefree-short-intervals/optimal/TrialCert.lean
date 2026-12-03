import FourScore
import NatBounds
namespace Cubefree.Compact

private theorem ceil_real (a : ℕ) {b : ℕ} (bpos : 0<b) :
    (a:ℝ)/(b:ℝ)≤(ceilQ a b:ℝ) := (div_le_iff₀ (by exact_mod_cast bpos)).2 (by exact_mod_cast ceilQ_bound a bpos)

private theorem iv_bound {L r d : ℕ} (lp : 0<L) :
    2*(d:ℝ)*min (677/10000:ℝ) ((1/6+1/(2*((r:ℝ)+1)))/(2*((r:ℝ)+1))^3)/L ≤ (invCost L r d:ℝ)/unit := by
  let v := 2*(r+1)
  have vpos : 0<v := by dsimp [v]; omega
  have vr : (v:ℝ)=2*((r:ℝ)+1) := by dsimp [v]; push_cast; ring
  let A : ℝ := 677/10000
  let B : ℝ := (1/6+1/(v:ℝ))/(v:ℝ)^3
  have el : 0<(L:ℝ) := by exact_mod_cast lp
  have ev : 0<(v:ℝ) := by exact_mod_cast vpos
  have ha := ceil_real (unit*2*d*677) (by positivity : 0<10000*L)
  have hb := ceil_real (unit*2*d*(v+6)) (by positivity : 0<6*v^4*L)
  rw [←vr]
  change 2*(d:ℝ)*min A B/L≤((min _ _:ℕ):ℝ)/unit
  rw [Nat.cast_min,←min_div_div_right (by norm_num [unit] : (0:ℝ)≤unit)]
  apply le_min
  · apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left A B)
      (by positivity : (0:ℝ)≤2*d)) el.le).trans
    push_cast at ha
    dsimp [A]; apply (le_div_iff₀ (by norm_num [unit])).2
    convert ha using 1; ring
  · apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right A B)
      (by positivity : (0:ℝ)≤2*d)) el.le).trans
    push_cast at hb
    dsimp [B]; apply (le_div_iff₀ (by norm_num [unit])).2
    convert hb using 1
    field_simp

theorem trial_cert {p L U z r d curr w : ℕ} {Y : ℝ}
    (yl : 1≤L) (lo : (L:ℝ)≤Y) (hi : Y≤U) (hp : 0<p) (ph : (p:ℝ)≤Y)
    (m : 8000≤(z:ℝ)*Y) (pr : 8*p≤z)
    (gap : (2*r)^5*(2500*15)*U < 16*(5000*z-329*p)*z^5)
    (dc : 350*p^3*z^11≤d^3)
    (prev : ((shell (Y^7) (p*Y) (z*Y)).card:ℝ)≤(curr:ℝ)/unit*Y) :
    ((shell (Y^7) (p*Y) (z*Y)).card:ℝ) ≤ (trial p L z r d (invCost L r d) curr w:ℝ)/unit*Y := by
  let B := w*z/100
  have lp : 0<L := by omega
  have zp : 0<z := by omega
  have yp : 0<Y := by linarith only [lo,show (0:ℝ)<L by exact_mod_cast lp]
  unfold trial
  dsimp only
  split
  next yes =>
    change 2*r<B at yes
    rw [Nat.cast_min,←min_div_div_right (by norm_num [unit] : (0:ℝ)≤unit), min_mul_of_nonneg _ _ yp.le]
    apply le_min prev
    have bp : 0<B := by omega
    have br : 0<(B:ℝ) := by exact_mod_cast bp
    have oz : 0<den p z := by unfold den; exact Nat.mul_pos (by omega) (pow_pos zp 5)
    have bz : 0<84*B*den p z := by positivity
    have castden : (den p z:ℝ)=(625*z-4056*p)*z^5 := by
      unfold den; rw [Nat.cast_mul,Nat.cast_sub (by omega : 4056*p≤625*z)]; push_cast; ring
    have v1 : (B-2*r:ℕ)=(B-2*r:ℕ) := rfl
    have cb : ((B-2*r:ℕ):ℝ)=(B:ℝ)-2*r := by rw [Nat.cast_sub yes.le]; push_cast; ring
    have c1 : ((3*B-2*(2*r+1):ℕ):ℝ)=3*(B:ℝ)-2*(2*r+1) := by
      rw [Nat.cast_sub (by omega : 2*(2*r+1)≤3*B)]; push_cast; ring
    have high5 : (B:ℝ)^7+28*B^5-7*(B-2*r)*(2*r)^6 ≤ five B (2*r) := by
      unfold five
      have h := Nat.le_add_of_sub_le (le_refl (B^7+28*B^5-7*(B-2*r)*(2*r)^6))
      have cr : (B:ℝ)^7+28*B^5≤(B^7+28*B^5-7*(B-2*r)*(2*r)^6:ℕ)+7*((B-2*r:ℕ):ℝ)*(2*r)^6 := by exact_mod_cast h
      rw [cb] at cr; linarith only [cr]
    have high1 : (B:ℝ)^3+12*B-4*r*(r+1)*(3*B-2*(2*r+1)) ≤ one B r := by
      unfold one
      have h := Nat.le_add_of_sub_le (le_refl (B^3+12*B-4*r*(r+1)*(3*B-2*(2*r+1))))
      have cr : (B:ℝ)^3+12*B≤(B^3+12*B-4*r*(r+1)*(3*B-2*(2*r+1)):ℕ)+4*r*(r+1)*((3*B-2*(2*r+1):ℕ):ℝ) := by exact_mod_cast h
      rw [c1] at cr; linarith only [cr]
    have Q0 := ceil_real unit lp
    have Qw := ceil_real (2*z*unit) (by omega : 0<25*B)
    have Qs := ceil_real (unit*(B-2*r)^2) (by positivity : 0<2*B*L)
    have Qp := ceil_real (150*unit*(five B (2*r)+7*d*one B r)) bz
    have I := iv_bound (r:=r) (d:=d) lp
    have sg : 329*p≤5000*z := by omega
    have gg : (2*(r:ℝ))^5*(2500*15)*U<16*((5000*z-329*p:ℕ):ℝ)*z^5 := by exact_mod_cast gap
    rw [Nat.cast_sub sg] at gg; push_cast at gg
    apply four_score (r:=r) (L:=L) (U:=U) (B:=B) (d:=d) (by exact_mod_cast yl) lo hi (by exact_mod_cast hp) ph m
      (by exact_mod_cast pr) br (by exact_mod_cast yes.le) gg (Nat.cast_nonneg _) (by exact_mod_cast dc) le_rfl
    change _≤((2*ceilQ unit L+ceilQ (2*z*unit) (25*B)+invCost L r d+ceilQ (unit*(B-2*r)^2) (2*B*L)+
      ceilQ (150*unit*(five B (2*r)+7*d*one B r)) (84*B*den p z):ℕ):ℝ)/unit
    push_cast at Qw Qs Qp ⊢
    rw [Nat.cast_sub yes.le] at Qs
    push_cast at Qs
    have K : 0 < (625*(z:ℝ)-4056*p)*z^5 := castden ▸ (show 0<(den p z:ℝ) by exact_mod_cast oz)
    have J := mul_le_mul_of_nonneg_left high1 (show 0≤7*(d:ℝ) by positivity)
    have E := mul_le_mul_of_nonneg_left (add_le_add high5 J)
      (show 0≤150/((84:ℝ)*B*((625*z-4056*p)*z^5)) by positivity)
    rw [castden] at Qp
    norm_num [unit] at Q0 Qw Qs Qp I ⊢
    simp only [div_eq_mul_inv,mul_inv_rev] at Q0 Qw Qs Qp E I ⊢
    linarith only [Q0,Qw,Qs,Qp,E,I]
  next => exact prev
end Cubefree.Compact
