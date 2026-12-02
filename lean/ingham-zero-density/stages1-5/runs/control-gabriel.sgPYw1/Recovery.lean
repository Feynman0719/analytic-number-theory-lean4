import Windows
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex MeasureTheory Set Ingham Fourth
namespace Gabriel
def poleFactor (x e : ℝ) := ‖line x e‖/‖line x e-1‖
theorem pole_ratio {x e t : ℝ} (hx : 1/2≤x) (he : 0<e) (ht : e≤t) :
    ‖line x t‖/‖line x t-1‖≤poleFactor x e := by
  have nz (u : ℝ) (hu : 0<u) : 0<‖line x u-1‖ := by
    apply norm_pos_iff.mpr; intro h; have := congrArg im h; simp [line] at this;linarith
  apply (div_le_div_iff₀ (nz t (he.trans_le ht)) (nz e he)).mpr
  have sq (u : ℝ) : ‖line x u‖^2=x^2+u^2 := by rw [Complex.sq_norm]; simp [normSq_apply,line,pow_two]
  have sq' (u : ℝ) : ‖line x u-1‖^2=(x-1)^2+u^2 := by rw [Complex.sq_norm]; simp [normSq_apply,line,pow_two]
  have h : (‖line x t‖*‖line x e-1‖)^2≤(‖line x e‖*‖line x t-1‖)^2 := by
    rw [mul_pow,mul_pow,sq,sq,sq',sq']
    nlinarith only [mul_nonneg (show 0≤2*x-1 by linarith) (sub_nonneg.mpr (pow_le_pow_left₀ he.le ht 2))]
  nlinarith only [h,show 0≤‖line x e‖*‖line x t-1‖ by positivity]
theorem recover_point (X : ℕ) {x e t T : ℝ} (hx : 1/2≤x) (hx' : x≤3/2) (he : 0<e) (he' : e≤1)
    (hT : 2≤T) (ht : t∈Icc e (T+e)) :
    ‖remainderK X (line x t)‖ ≤ (3^6*poleFactor x e)*‖localized X (T+2) (line x t)‖ := by
  let s := line x t
  let V := T+2
  have vpos : 0<V := by dsimp [V];linarith
  have tpos := he.trans_le ht.1
  have nz : s≠1 := by intro eq; have := congrArg im eq; simp [s,line] at this;linarith
  have hs : 0<‖s‖ := by have := re_le_norm s;change x≤‖s‖ at this;linarith
  have hu : 0<‖s-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr nz)
  let D := ‖(V:ℂ)+s‖
  have vd : V≤D := (denom_bounds (z:=s) (show 0≤x by linarith) vpos.le).1
  have dp : 0<D := vpos.trans_le vd
  have db : D≤3*V := by
    have h := norm_add_le (x:ℂ) ((t:ℂ)*I)
    rw [norm_mul,norm_I,mul_one,norm_real,norm_real,Real.norm_of_nonneg tpos.le,Real.norm_of_nonneg (by linarith : 0≤x)] at h
    have g := norm_add_le (V:ℂ) s
    rw [norm_real,Real.norm_of_nonneg vpos.le] at g
    change ‖(V:ℂ)+s‖≤3*V
    rw [← line_eq] at h; dsimp [V,s] at g ⊢;linarith [ht.2]
  have qp : 0<V/D := div_pos vpos dp
  have lower : 1≤3*(V/D) := by rw [mul_div_assoc',le_div_iff₀ dp];linarith
  have lowerpow : 1≤(3:ℝ)^6*(V/D)^6 := by rw [← mul_pow];exact one_le_pow₀ lower
  have pole := pole_ratio hx he ht.1
  have gain : 1≤poleFactor x e*(‖s-1‖/‖s‖) := by
    rw [← mul_div_assoc,le_div_iff₀ hs];simpa using (div_le_iff₀ hu).mp pole
  have both := one_le_mul_of_one_le_of_one_le gain lowerpow
  have eq : ‖localized X V s‖=‖remainderK X s‖*(‖s-1‖/‖s‖)*(V/D)^6 := by
    simp only [localized_eq X V nz,norm_mul,norm_div,norm_pow,norm_real,Real.norm_of_nonneg vpos.le,D]
  change ‖remainderK X s‖≤(3^6*poleFactor x e)*‖localized X V s‖
  rw [eq]
  calc
    _ ≤ ‖remainderK X s‖*((poleFactor x e*(‖s-1‖/‖s‖))*(3^6*(V/D)^6)) := le_mul_of_one_le_right (norm_nonneg _) both
    _ = _ := by ring
theorem recover_moment (X : ℕ) {x e T p : ℝ} (hx : 1/2≤x) (hx' : x≤3/2) (he : 0<e) (he' : e≤1)
    (hT : 2≤T) (hp : 0≤p) :
    (∫ t in e..T+e, ‖remainderK X (line x t)‖^p) ≤ (3^6*poleFactor x e)^p*moment (localized X (T+2)) (x:ℂ) e (T+e) p := by
  have cont := slice_cont (localized_diff X (show 0<T+2 by linarith)) (z:=(x:ℂ)) (show 0<x by linarith)
  apply compare_moment (by linarith) (fun t => Real.rpow_nonneg (norm_nonneg _) _)
    ((cont.norm.rpow_const fun _ => Or.inr hp).intervalIntegrable _ _)
  intro t ht
  have h := Real.rpow_le_rpow (norm_nonneg _) (recover_point X hx hx' he he' hT ht) hp
  rw [Real.mul_rpow (by unfold poleFactor;positivity) (norm_nonneg _)] at h
  simpa only [shift_line,ofReal_re,ofReal_im,add_zero] using h
end Gabriel
