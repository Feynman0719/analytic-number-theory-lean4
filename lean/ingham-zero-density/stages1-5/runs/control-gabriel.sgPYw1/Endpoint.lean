import Windows
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Complex MeasureTheory Filter Set Ingham Fourth
namespace Gabriel
theorem translated_compare (X : ℕ) {V H U p q : ℝ} (hV : 0<V) (hHU : H≤U) (hp : 0≤p)
    (z : ℂ) (hx : 1/2≤z.re) (hn : z.re≠1) (hq : 0≤q)
    (decay : ∀ t∈Icc H U, V/‖(V:ℂ)+shift z t‖≤q) :
    moment (localized X V) z H U p ≤ (q^6)^p*
      (∫ t in H+z.im..U+z.im, ‖remainderK X (line z.re t)‖^p) := by
  let g (t : ℝ) := ‖remainderK X (line z.re t)‖^p
  have cg : Continuous g := (line_cont X hn).norm.rpow_const fun _ => Or.inr hp
  have tr := intervalIntegral.integral_comp_add_right (a:=H) (b:=U) g z.im
  change moment (localized X V) z H U p ≤ (q^6)^p*(∫ t in H+z.im..U+z.im,g t)
  rw [← tr]
  apply compare_moment (f:=fun t => ‖localized X V (shift z t)‖^p) (g:=fun t => g (t+z.im))
    hHU (fun t => Real.rpow_nonneg (norm_nonneg _) _) ((cg.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
  intro t ht
  have hz : shift z t≠1 := by intro eq; apply hn; simpa using congrArg re eq
  have h := localized_le X hV (by simpa using hx : 1/2≤(shift z t).re) hz
  have v : ‖localized X V (shift z t)‖ ≤ q^6*‖remainderK X (shift z t)‖ := by
    rw [mul_comm]; exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hV.le (norm_nonneg _)) (decay t ht) 6) (norm_nonneg _))
  have res := Real.rpow_le_rpow (norm_nonneg _) v hp
  rw [Real.mul_rpow (pow_nonneg hq 6) (norm_nonneg _),
    show remainderK X (shift z t)=remainderK X (line z.re (t+z.im)) from congrArg (remainderK X) (shift_line z t)] at res
  exact res
theorem right_window {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ (X : ℕ), 2≤X+1 → ∀ T e : ℝ, 2≤T →
    ∀ z : ℂ, z.re=1+δ/Real.log (X+1) →
    moment (localized X (T+2)) z e (T+e) 2 ≤ C*(1+T/(X+1))*Real.log (X+1)^2 := by
  obtain ⟨_,C,_,hc,means⟩ := rectangle_means δ hδ
  refine ⟨C,hc,?_⟩
  intro X hX T e hT z hz
  have hk : (2:ℝ)≤X+1 := by exact_mod_cast hX
  have hx : 1<z.re := by rw [hz]; have := div_pos hδ (Real.log_pos (by linarith : (1:ℝ)<X+1));linarith
  have take := translated_compare X (by linarith : 0<T+2) (by linarith : e≤T+e) (by norm_num : (0:ℝ)≤2)
    z (by linarith) hx.ne' (by norm_num : (0:ℝ)≤1) (fun t _ => by
      obtain ⟨h,_⟩ := denom_bounds (z:=shift z t) (by simp;linarith) (show 0≤T+2 by linarith)
      exact (div_le_one (by linarith)).mpr h)
  have m := (means X hX T (e+z.im) (by linarith)).2
  simp only [Real.rpow_two,one_pow,one_mul,hz,add_assoc,funext (line_eq _)] at take
  exact take.trans m
theorem left_window : ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ (X : ℕ), 2≤X+1 →
    ∀ T e : ℝ, 2≤T → 0≤e → e≤1 → ∀ z : ℂ, z.re=1/2 →
    moment (localized X (T+2)) z e (T+e) (4/3) ≤
      (2*3^8)*leftBudget A B (X+1) (T+2) := by
  obtain ⟨A,B,hA,hB,means⟩ := mollified_endpoint
  refine ⟨A,B,hA,hB,?_⟩
  intro X hX T e hT he he' z hz
  let V := T+2
  let S := V+|z.im|
  let r := S/V
  have hV : 1≤V := by dsimp [V];linarith
  have vpos : 0<V := by linarith
  have hS : 2≤S := by dsimp [S,V];linarith [abs_nonneg z.im]
  have hr : 1≤r := (one_le_div vpos).mpr (le_add_of_nonneg_right (abs_nonneg _))
  have rp : 0<r := by linarith
  have req : r*V=S := div_mul_cancel₀ S vpos.ne'
  have hk : (2:ℝ)≤X+1 := by exact_mod_cast hX
  have decay (t : ℝ) (ht : t∈Icc e (T+e)) : V/‖(V:ℂ)+shift z t‖≤3/r := by
    let D := ‖(V:ℂ)+shift z t‖
    have hd : V≤D := (denom_bounds (by simp [hz] : 0≤(shift z t).re) vpos.le).1
    have hi : |z.im+t|≤D := by simpa [D,shift] using abs_im_le_norm ((V:ℂ)+shift z t)
    have htime : |t|≤V := by rw [abs_of_nonneg (he.trans ht.1)];dsimp [V];linarith [ht.2]
    have hy : |z.im|≤D+V := by
      calc
        _ = |(z.im+t)-t| := by rw [add_sub_cancel_right]
        _ ≤ _ := (abs_sub ..).trans (add_le_add hi htime)
    apply (div_le_div_iff₀ (by dsimp [D] at hd;linarith) rp).mpr
    rw [mul_comm V r,req]; dsimp only [S];linarith
  have take := translated_compare X vpos (by linarith : e≤T+e) (by norm_num : (0:ℝ)≤4/3)
    z hz.ge (by rw [hz];norm_num) (div_nonneg (by norm_num) rp.le) decay
  let g (t : ℝ) := ‖remainderK X (line (1/2) t)‖^(4/3:ℝ)
  have sym := sym_window (g:=g) ((line_cont X (by norm_num : (1/2:ℝ)≠1)).norm.rpow_const fun _ => Or.inr (by norm_num))
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun t => even_left X t _)
    (u:=e+z.im) (v:=T+e+z.im) (S:=S) (by dsimp [S];linarith [neg_abs_le z.im])
    (by linarith) (by dsimp [S,V];linarith [le_abs_self z.im])
  have m := means X hX S 0 hS le_rfl (by norm_num)
  simp only [add_zero,← line_eq] at m
  have b := scale_budget hA hB (by linarith : (1:ℝ)≤X+1) hV hr
  rw [req] at b
  have total := sym.trans (mul_le_mul_of_nonneg_left (m.trans b) (by norm_num : (0:ℝ)≤2))
  rw [hz] at take
  have pow_id : ((3/r)^6)^(4/3:ℝ)=(3/r)^8 := by
    rw [← Real.rpow_natCast_mul (by positivity)];norm_num
  rw [pow_id] at take
  apply take.trans ((mul_le_mul_of_nonneg_left total (by positivity : 0≤(3/r)^8)).trans_eq ?_)
  field_simp; rfl
end Gabriel
