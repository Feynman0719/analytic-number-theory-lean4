import ScaledShell
namespace Cubefree.Compact

theorem four_score {Y p z L U B d V A : ℝ} {r : ℕ}
    (yl : 1≤L) (lo : L≤Y) (hi : Y≤U) (pp : 0<p) (ph : p≤Y)
    (m : 8000≤z*Y) (pr : 8*p≤z) (bp : 0<B)
    (hr : 2*(r:ℝ)≤B)
    (gap : (2*(r:ℝ))^5*(2500*15)*U < 16*(5000*z-329*p)*z^5)
    (dpos : 0≤d) (cube : 350*p^3*z^11≤d^3)
    (iv : min (677/10000:ℝ) ((1/6+1/(2*((r:ℝ)+1)))/(2*((r:ℝ)+1))^3)≤V)
    (budget : (2+(B-2*r)^2/(2*B)+2*d*V)/L + 2*z/(25*B)+
      150/((625*z-4056*p)*z^5)*
        ((B^7/84+B^5/3-(B-2*r)*(2*r)^6/12)+
        d*(B^3/12+B-(r:ℝ)*(r+1)*(B-2*(2*r+1)/3)))/B ≤ A) :
    ((shell (Y^7) (p*Y) (z*Y)).card:ℝ) ≤ A*Y := by
  have yp : 0<Y := by linarith
  have lp : 0<L := by linarith
  have zp : 0<z := by linarith
  have ps : 0<625*z-4056*p := by linarith
  have ss : 0<2*(z*Y)-329/2500*(p*Y) := by nlinarith only [mul_pos (show 0<2*z-329/2500*p by linarith) yp]
  have gr : 2*(r:ℝ)<gapFloor (z*Y) (p*Y) (Y^7) := by
    apply lt_of_pow_lt_pow_left₀ (n:=5) (by unfold gapFloor; positivity)
    unfold gapFloor
    rw [←Real.rpow_mul_natCast (by positivity)]; norm_num
    apply (lt_div_iff₀ (by positivity)).2
    have gy : (2*(r:ℝ))^5*(2500*15)*Y < 16*(5000*z-329*p)*z^5 :=
      (mul_le_mul_of_nonneg_left hi (by positivity)).trans_lt gap
    nlinarith only [mul_lt_mul_of_pos_right gy (pow_pos yp 6)]
  let T := (664/10000*(z*Y)^7/Y^7)^(1/3:ℝ)
  have tp : 0<T := by dsimp [T]; positivity
  have et : T^3=664/10000*z^7 := by
    dsimp [T]; rw [←Real.rpow_mul_natCast (by positivity)]; norm_num; field_simp
  let D := coeffInv (z*Y) (p*Y) (Y^7)
  have dn : 0≤D := by dsimp [D,coeffInv]; positivity
  have dd : D≤d := by
    change 2*(26/25)^9*(p*Y)*(z*Y)^6/(Y^7*T)≤d
    apply (div_le_iff₀ (by positivity)).2
    have T0 : 2*(26/25)^9*p*z^6≤d*T := by
      apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
      rw [mul_pow d T,et]
      nlinarith only [mul_le_mul_of_nonneg_right cube (pow_nonneg zp.le 7),
        mul_nonneg (pow_nonneg pp.le 3) (pow_nonneg zp.le 18)]
    nlinarith only [mul_le_mul_of_nonneg_right T0 (pow_nonneg yp.le 7)]
  let K := 75/((625*z-4056*p)*z^5)
  have kn : 0≤K := by dsimp [K]; positivity
  have ck : coeffFive (z*Y) (p*Y) (Y^7)=K*Y := by
    unfold coeffFive K; field_simp; ring
  let S₁ := B^3/12+B-(r:ℝ)*(r+1)*(B-2*(2*r+1)/3)
  let S₅ := B^7/84+B^5/3-(B-2*r)*(2*r)^6/12
  have s₁ : 0≤S₁ := by
    let a := B-2*r
    have an : 0≤a := sub_nonneg.mpr hr
    have e : B=a+2*r := by dsimp [a]; ring
    dsimp [S₁]; rw [e]
    nlinarith only [mul_nonneg (Nat.cast_nonneg r : (0:ℝ)≤r) (sq_nonneg (a-1)),pow_nonneg an 3,an,Nat.cast_nonneg (α:=ℝ) r]
  let I := min (677/10000:ℝ) ((1/6+1/(2*((r:ℝ)+1)))/(2*((r:ℝ)+1))^3)
  have ip : 0≤I := by dsimp [I]; positivity
  have vp : 0≤V := ip.trans iv
  have X := shell_trimmed_envelope (r:=r) (by positivity : 0<Y^7)
    (shape yp (yl.trans lo) ph) (show 8*(p*Y)≤z*Y by linarith only [mul_le_mul_of_nonneg_right pr yp.le])
    m (by positivity) bp gr hr
  change _≤2+2*(26/25*(z*Y)-z*Y)/B+2*(((B-2*r)^2/4+_*S₅+_*D*S₁)/B+D*I) at X
  rw [ck] at X
  have DI := mul_le_mul dd iv ip dpos
  have DS := mul_le_mul_of_nonneg_right dd s₁
  have term := mul_le_mul_of_nonneg_left DS (show 0≤K*Y/B by positivity)
  have cpos : 0≤2+(B-2*r)^2/(2*B)+2*d*V := by positivity
  have small := mul_le_mul_of_nonneg_left (show 1≤Y/L by exact (one_le_div lp).2 lo) cpos
  change (2+(B-2*r)^2/(2*B)+2*d*V)/L+2*z/(25*B)+150/((625*z-4056*p)*z^5)*(S₅+d*S₁)/B≤A at budget
  rw [show 150/((625*z-4056*p)*z^5)=2*K by dsimp [K]; ring] at budget
  have big := mul_le_mul_of_nonneg_right budget yp.le
  change D*I≤d*V at DI
  simp only [div_eq_mul_inv,mul_inv_rev] at X term small big
  linarith only [X,DI,term,small,big]
end Cubefree.Compact
