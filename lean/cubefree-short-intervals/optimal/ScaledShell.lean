import PrefixBridge
namespace Cubefree.Compact
theorem shape {Y p : ℝ} (y : 0<Y) (hy : 1≤Y) (ph : p≤Y) :
    p*Y≤3*(Y^7)^(2/3:ℝ) := by
  rw [←Real.rpow_natCast_mul y.le]
  have E := Real.rpow_le_rpow_of_exponent_le hy (show (2:ℝ)≤(7:ℕ)*(2/3:ℝ) by norm_num)
  rw [Real.rpow_two] at E
  nlinarith only [E,mul_le_mul_of_nonneg_right ph y.le,sq_nonneg Y]

theorem pair_score {Y p z u b a : ℝ} (y : 1≤Y) (pp : 0<p) (ph : p≤Y) (m : 1000≤z*Y)
    (pr : 4*p≤z) (cap : Y≤u) (ub : 1≤b*Y) (eq : 400*u^3≤3333*z^3*a) :
    ((shell (Y^7) (p*Y) (z*Y)).card:ℝ) ≤ (b+a)*Y := by
  have yp : 0<Y := by linarith
  have zp : 0<z := by linarith
  have sh := shell_pair_bound (by positivity : 0<Y^7) (shape yp y ph) m
    (mul_le_mul_of_nonneg_right (by linarith : p≤z) yp.le)
  have E : (26/25*(z*Y)-z*Y)/(3333/10000*(z*Y)^4/Y^7) = 400*Y^3/(3333*z^3)*Y := by field_simp; ring
  rw [E] at sh
  have A : 400*Y^3/(3333*z^3)≤a := (div_le_iff₀ (by positivity)).2 (by
    nlinarith only [pow_le_pow_left₀ yp.le cap 3,eq])
  linarith only [sh,ub,mul_le_mul_of_nonneg_right A yp.le]

theorem two_score {Y p z u b a : ℝ} (y : 1≤Y) (pp : 0<p) (ph : p≤Y) (m : 1000≤z*Y)
    (pr : 4*p≤z) (cap : Y≤u) (ub : 1≤b*Y) (ap : 0≤a)
    (eq : 10000*u^2≤4995*(25*a)^3*z^2) :
    ((shell (Y^7) (p*Y) (z*Y)).card:ℝ) ≤ (b+a)*Y := by
  have yp : 0<Y := by linarith
  have zp : 0<z := by linarith
  let T := (4995/10000*(z*Y)^5/Y^7)^(1/3:ℝ)
  have tp : 0<T := by dsimp [T]; positivity
  have e : T^3=4995/10000*(z*Y)^5/Y^7 := by
    dsimp [T]; rw [←Real.rpow_mul_natCast (by positivity)]; norm_num
  have E : z≤25*a*T := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    rw [mul_pow (25*a) T,e]
    field_simp
    have U := pow_le_pow_left₀ yp.le cap 2
    have A : 10000*Y^2≤4995*(25*a)^3*z^2 := by linarith only [eq,U]
    nlinarith only [A]
  have sh := shell_two_point_bound (by positivity : 0<Y^7) (shape yp y ph)
    (show 4*(p*Y)≤z*Y by linarith only [mul_le_mul_of_nonneg_right pr yp.le]) m
  change _≤1+(26/25*(z*Y)-z*Y)/T at sh
  have D : (26/25*(z*Y)-z*Y)/T ≤ a*Y := (div_le_iff₀ tp).2 (by
    linarith only [mul_le_mul_of_nonneg_right E yp.le])
  linarith only [sh,D,ub]
  
theorem triple_score {Y p z u b a : ℝ} (y : 1≤Y) (pp : 0<p) (ph : p≤Y) (m : 1000≤z*Y)
    (pr : 4*p≤z) (cap : Y≤u) (ub : 1≤b*Y) (ap : 0≤a)
    (eq : 32*2500*15*u≤(25*a)^5*16*(5000*z-329*p)) :
    ((shell (Y^7) (p*Y) (z*Y)).card:ℝ) ≤ (2*b+a)*Y := by
  have yp : 0<Y := by linarith
  have zp : 0<z := by linarith
  let T := gapFloor (z*Y) (p*Y) (Y^7)
  have s : 0<2*(z*Y)-329/2500*(p*Y) := by
    nlinarith only [mul_pos (show 0<2*z-329/2500*p by linarith) yp]
  have tp : 0<T := by dsimp [T,gapFloor]; positivity
  have e : T^5=16*(2*(z*Y)-329/2500*(p*Y))*(z*Y)^5/(15*Y^7) := by
    dsimp [T,gapFloor]; rw [←Real.rpow_mul_natCast (by positivity)]; norm_num
  have E : 2*z≤25*a*T := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by positivity)
    rw [mul_pow (25*a) T,e]
    field_simp
    have A : 32*2500*15*Y≤(25*a)^5*16*(5000*z-329*p) := by linarith only [eq,cap]
    nlinarith only [A]
  have sh := shell_triple_bound (by positivity : 0<Y^7) (shape yp y ph)
    (show 4*(p*Y)≤z*Y by linarith only [mul_le_mul_of_nonneg_right pr yp.le]) m
  change _≤2+2*(26/25*(z*Y)-z*Y)/T at sh
  have D : 2*(26/25*(z*Y)-z*Y)/T ≤ a*Y := (div_le_iff₀ tp).2 (by
    linarith only [mul_le_mul_of_nonneg_right E yp.le])
  linarith only [sh,D,ub]
end Cubefree.Compact
