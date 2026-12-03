import ClosedShell
namespace Cubefree.Improved

private theorem inv_coeff {y v h : ℝ} (hy : 0<y) (hv : 0<v) (hh : 0≤h) :
    coeffInv (v^15) h (y^210) ≤ 8*h*v^55/y^140 := by
  let T := ((664/10000*(v^15)^7/y^210)^(1/3:ℝ))
  have L : 2/5*v^35/y^70≤T := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by dsimp [T]; positivity)
    dsimp [T]
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
    field_simp
    norm_num
  have Tp : 0<T := by dsimp [T]; positivity
  change 2*(26/25)^9*h*(v^15)^6/(y^210*T)≤_
  apply (div_le_iff₀ (by positivity)).2
  have E := mul_le_mul_of_nonneg_left L (show 0≤8*h*v^55/y^140*y^210 by positivity)
  have eq : 8*h*v^55/y^140*y^210*(2/5*v^35/y^70)=16/5*h*(v^15)^6 := by field_simp; ring
  rw [eq] at E
  nlinarith only [E,show 0≤h*(v^15)^6 by positivity]

private theorem inv_sharp {y v h : ℝ} (hy : 0<y) (hv : 0<v) (hh : 0≤h) :
    coeffInv (v^15) h (y^210) ≤ (71/10)*h*v^55/y^140 := by
  let T := ((664/10000*(v^15)^7/y^210)^(1/3:ℝ))
  have L : (404/1000)*v^35/y^70≤T := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by dsimp [T]; positivity)
    dsimp [T]
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
    field_simp
    norm_num
  have Tp : 0<T := by dsimp [T]; positivity
  change 2*(26/25)^9*h*(v^15)^6/(y^210*T)≤_
  apply (div_le_iff₀ (by positivity)).2
  have E := mul_le_mul_of_nonneg_left L (show 0≤(71/10)*h*v^55/y^140*y^210 by positivity)
  have eq : (71/10)*h*v^55/y^140*y^210*((404/1000)*v^35/y^70)=(71/10)*(404/1000)*h*(v^15)^6 := by field_simp
  rw [eq] at E
  nlinarith only [E,show 0≤h*(v^15)^6 by positivity]

private theorem inv_uniform {y v h : ℝ} (hy : 0<y) (hv : 0<v) (hh : 0≤h) (hvu : v≤y^4) :
    let A := v^18/y^42
    coeffInv (v^15) h (y^210)*min (677/10000) ((1/6+1/A)/A^3) ≤ 10*h/y^10 := by
  let A := v^18/y^42
  have hA : 0<A := by dsimp [A]; positivity
  have di := inv_coeff hy hv hh
  have dn : 0≤coeffInv (v^15) h (y^210) := by unfold coeffInv; positivity
  dsimp only
  change _*min _ ((1/6+1/A)/A^3)≤_
  by_cases large : 1≤A
  · have e : 1/A≤1 := (div_le_one hA).2 large
    have bound : min (677/10000:ℝ) ((1/6+1/A)/A^3)≤(7/6)/A^3 :=
      (min_le_right ..).trans (div_le_div_of_nonneg_right (by linarith only [e]) (by positivity))
    apply (mul_le_mul_of_nonneg_left bound dn).trans
    apply (mul_le_mul_of_nonneg_right di (by positivity : 0≤(7/6)/A^3)).trans
    have eq : 8*h*v^55/y^140*((7/6)/A^3)=(28/3)*h*v/y^14 := by dsimp [A]; field_simp; ring
    rw [eq]
    apply (div_le_iff₀ (by positivity)).2
    rw [show 10*h/y^10*y^14=10*h*y^4 by field_simp]
    nlinarith only [mul_le_mul_of_nonneg_left hvu hh,show 0≤h*y^4 by positivity]
  · have q := (div_le_one (pow_pos hy 42)).1 (le_of_not_ge large)
    have ee := mul_le_mul (pow_le_pow_left₀ (by positivity) q 3) hvu hv.le (by positivity)
    have vol : v^55≤y^130 := by convert ee using 1 <;> ring
    have b := (mul_le_mul_of_nonneg_left (min_le_left (677/10000:ℝ) ((1/6+1/A)/A^3)) dn).trans
      (mul_le_mul_of_nonneg_right di (by norm_num : (0:ℝ)≤677/10000))
    apply b.trans
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    rw [show 10*h/y^10*y^140=10*h*y^130 by field_simp]
    nlinarith only [mul_le_mul_of_nonneg_left vol hh,show 0≤h*y^130 by positivity]

theorem near_sharp {y v h δ K : ℝ} (hy : 0<y) (hv : 0<v) (hh : 0≤h)
    (hs : h≤3*(y^210)^(2/3:ℝ)) (hm : 8*h≤v^15) (hM : 8000≤v^15) (hvu : v≤y^4)
    (hδ : 0<δ) (hK : 0≤K) (hB : 100≤δ*v^15/y^30)
    (hc : v^15/25 ≤ K*((v^15)/3-2*(26/25)^2*h)) :
    ((shell (y^210) h (v^15)).card:ℝ) ≤ 2+
      (2/(25*δ)+K*δ^6/(4185/100))*y^30 + δ*v^15/(2*y^30)+
      (119/100)*K*δ^2*h*y^10/v^5+20*h/y^10 := by
  let A := v^18/y^42
  let B := δ*v^15/y^30
  let c := coeffFive (v^15) h (y^210)
  let d := coeffInv (v^15) h (y^210)
  have hA : 0<A := by dsimp [A]; positivity
  have bp : 0<B := by dsimp [B]; positivity
  have V : 0<v^15 := by positivity
  have sh : 0<v^15/3-2*(26/25)^2*h := by linarith only [hm,V]
  have cc : c≤K*y^210/v^90 := by
    dsimp [c,coeffFive]
    apply (div_le_iff₀ (mul_pos sh (pow_pos V 6))).2
    have e : K*y^210/v^90*((v^15/3-2*(26/25)^2*h)*(v^15)^6)=K*(v^15/3-2*(26/25)^2*h)*y^210 := by field_simp
    rw [e]
    nlinarith only [mul_le_mul_of_nonneg_right hc (show 0≤y^210 by positivity)]
  have dd := inv_sharp hy hv hh
  have dn : 0≤d := by dsimp [d,coeffInv]; positivity
  have Ag : A≤gapFloor (v^15) h (y^210) := by
    have sp : 0<2*v^15-329/2500*h := by linarith
    unfold gapFloor
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
    dsimp [A]
    field_simp
    linarith only [hm,V]
  have T := shell_major (B:=B) (by positivity : 0<y^210) hs hm hM hh bp hA Ag
  change _ ≤ 2+2*(26/25*v^15-v^15)/B+2*(B/4+c*(B^6/84+B^4/3)+c*d*(B^2/12+1)+d*_) at T
  have b2 : 10000≤B^2 := by exact_mod_cast (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤100) hB 2)
  have s5 : B^6/84+B^4/3≤B^6/(837/10) := by
    nlinarith only [mul_le_mul_of_nonneg_right b2 (show 0≤B^4 by positivity),show 0≤B^4 by positivity]
  have s1 : B^2/12+1≤(119/1420)*B^2 := by linarith only [b2]
  have T5 := mul_le_mul cc s5 (by positivity) (by positivity)
  have T1 := mul_le_mul (mul_le_mul cc dd dn (by positivity)) s1 (by positivity) (by positivity)
  have Ti := inv_uniform hy hv hh hvu
  change d*min _ ((1/6+1/A)/A^3)≤_ at Ti
  have e₁ : K*y^210/v^90*(B^6/(837/10))=K*δ^6*y^30/(837/10) := by dsimp [B]; field_simp
  have e₂ : K*y^210/v^90*((71/10)*h*v^55/y^140)*((119/1420)*B^2)=(119/200)*K*δ^2*h*y^10/v^5 := by dsimp [B]; field_simp; ring
  rw [e₁] at T5
  rw [e₂] at T1
  have e₃ : 2*(26/25*v^15-v^15)/B=2/(25*δ)*y^30 := by dsimp [B]; field_simp; ring
  rw [e₃] at T
  have e₄ : 2*(B/4)=δ*v^15/(2*y^30) := by dsimp [B]; ring
  change c*d*(B^2/12+1)≤_ at T1
  calc
    _ ≤ _ := T
    _ ≤ 2+2/(25*δ)*y^30+2*(B/4+K*δ^6*y^30/(837/10)+(119/200)*K*δ^2*h*y^10/v^5+10*h/y^10) := by gcongr
    _ = _ := by dsimp [B]; ring
end Cubefree.Improved
