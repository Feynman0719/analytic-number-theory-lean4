import Closure
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Complex Set MeasureTheory Ingham Gabriel Fourth
namespace ShortPrimes

def CriticalGrowth (c : ℝ) : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, ‖riemannZeta (line (1/2) t)‖ ≤ M*(2+|t|)^c

theorem localized_critical_point {c M V : ℝ} (hc : 0≤c) (hc' : c≤1)
    (hM : 1≤M) (grow : ∀ t : ℝ, ‖riemannZeta (line (1/2) t)‖≤M*(2+|t|)^c)
    (hV : 2≤V) (X : ℕ) (s : ℂ) (hs : s.re=1/2) :
    ‖localized X V s‖ ≤ M*(2*V)^c*‖mollifier X s‖ + 1 := by
  let D := ‖(V:ℂ)+s‖
  let b := V/D
  have hd : V≤D := (denom_bounds (z:=s) (by linarith : 0 ≤ s.re) (by linarith)).1
  have dp : 0<D := by linarith
  have bp : 0≤b := div_nonneg (by linarith) dp.le
  have bu : b≤1 := (div_le_one dp).mpr hd
  have h6 : b^6 ≤ b^c := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos (by linarith) dp) bu (by norm_num1;linarith)
  have htime : |s.im|≤D := by simpa [D] using abs_im_le_norm ((V:ℂ)+s)
  have sc : (2+|s.im|)*b ≤ 2*V := by
    dsimp [b]; rw [← mul_div_assoc,div_le_iff₀ dp]
    nlinarith [mul_le_mul_of_nonneg_right (show 2+|s.im|≤2*D by linarith) (show 0≤V by linarith)]
  have damp : (2+|s.im|)^c*b^6 ≤ (2*V)^c := calc
    _ ≤ (2+|s.im|)^c*b^c := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := (Real.mul_rpow (by positivity) bp).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) sc hc
  have hζ := grow s.im
  rw [show line (1/2) s.im=s by exact Complex.ext hs.symm rfl] at hζ
  have hm := (norm_sub_le (riemannZeta s*mollifier X s) 1)
  rw [norm_mul,norm_one] at hm
  have nz : s≠1 := by intro eq; rw [eq] at hs; norm_num at hs
  apply (localized_le X (by linarith) hs.ge nz).trans
  change ‖remainderK X s‖*b^6 ≤ _
  have prod := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left damp (by linarith : 0≤M)) (norm_nonneg (mollifier X s))
  have rem := mul_le_mul_of_nonneg_right (hm.trans (add_le_add (mul_le_mul_of_nonneg_right hζ (norm_nonneg _)) le_rfl)) (pow_nonneg bp 6)
  have one : b^6 ≤ 1 := pow_le_one₀ bp bu
  unfold remainderK
  linarith only [rem,prod,one]

theorem critical_left_mass {c : ℝ} (hc : 0≤c) (hc' : c≤1) (hg : CriticalGrowth c) :
    ∃ D : ℝ, 1≤D ∧ ∀ (X : ℕ) (T e : ℝ), 8≤T → T≤(X:ℝ)+1 → (X:ℝ)+1≤T+1 →
      ∀ z : ℂ, z.re=1/2 →
      moment (localized X (T+2)) z e (T+e) 2 ≤ T^(1+2*c)*(D*(Real.log T)^2) := by
  obtain ⟨M,hM,gr⟩ := hg
  obtain ⟨A,_,hA,_,means⟩ := rectangle_means 1 zero_lt_one
  refine ⟨2*(4*M)^2*(6*A)+2+1,by nlinarith [mul_nonneg (sq_nonneg (4*M)) hA.le],?_⟩
  intro X T e ht hk hk' z hz
  have tp : 0<T := by linarith
  have lp : 2≤Real.log T := InghamFinish.log_large ht
  have hX : 2≤X+1 := by
    exact_mod_cast (show (2:ℝ)≤(X:ℝ)+1 by linarith)
  let f (u : ℝ) := ‖mollifier X (line (1/2) u)‖^2
  have cf : Continuous f := by
    have cm := continuous_iff_continuousAt.mpr (fun s : ℂ => (mollifier_analytic X s).continuousAt)
    dsimp [f]; apply Continuous.pow _ 2; apply Continuous.norm; apply cm.comp
    simp only [funext (line_eq _)];fun_prop
  let Q := M*(2*(T+2))^c
  have qpos : 0≤Q := by dsimp [Q];positivity
  have tq : Q ≤ (4*M)*T^c := calc
    _ ≤ M*(4*T)^c := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hc) (by linarith)
    _ = M*((4:ℝ)^c*T^c) := by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) tp.le]
    _ ≤ _ := by
      have hh : (4:ℝ)^c≤4 := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) hc'
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (show 0≤M by linarith)) (Real.rpow_nonneg tp.le c)]
  have hwin : e≤T+e := by linarith
  have ci : IntervalIntegrable (fun t : ℝ => f (t+z.im)) volume e (T+e) := (cf.comp (continuous_id.add (continuous_const (y:=z.im)))).intervalIntegrable (μ:=volume) e (T+e)
  have est := intervalIntegral.integral_mono_on hwin
    (((slice_cont (localized_diff X (show 0<T+2 by linarith)) (z:=z) (by linarith)).norm.pow 2).intervalIntegrable (μ:=volume) e (T+e))
    ((ci.const_mul (2*Q^2)).add (intervalIntegrable_const (c:=(2:ℝ)))) (fun t _ => by
      have hs : (shift z t).re=1/2 := by simpa using hz
      have h := localized_critical_point hc hc' hM gr (by linarith : 2≤T+2) X (shift z t) hs
      change ‖localized X (T+2) (shift z t)‖^2 ≤ 2*Q^2*f (t+z.im)+2
      dsimp only [f];rw [← hz,← shift_line]
      change ‖localized X (T+2) (shift z t)‖ ≤ Q*‖mollifier X (shift z t)‖+1 at h
      nlinarith only [sq_le_sq' (by linarith [norm_nonneg (localized X (T+2) (shift z t))]) h,
        sq_nonneg (Q*‖mollifier X (shift z t)‖-1)])
  change (∫ t in e..T+e, ‖localized X (T+2) (shift z t)‖^2) ≤
    ∫ t in e..T+e, 2*Q^2*f (t+z.im)+2 at est
  rw [intervalIntegral.integral_add (ci.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_const] at est
  simp only [add_sub_cancel_right,smul_eq_mul] at est
  have mean := (means X hX T (e+z.im) tp.le).1
  simp only [← line_eq] at mean
  change (∫ t in e+z.im..T+(e+z.im), f t) ≤ _ at mean
  rw [← add_assoc] at mean
  have kl := InghamFinish.log_bound (by linarith : 2≤T) (show 0<(X:ℝ)+1 by positivity) (by linarith : (X:ℝ)+1≤2*T)
  have lk0 := Real.log_nonneg (show (1:ℝ)≤X+1 by linarith)
  have mb : A*(T+(X+1))*Real.log (X+1) ≤ (6*A)*T*Real.log T := calc
    _ ≤ A*(3*T)*(2*Real.log T) := by gcongr ; linarith
    _ = _ := by ring
  have tp1 := Real.one_le_rpow (by linarith : 1≤T) hc
  have mass := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ qpos tq 2) (by norm_num : (0:ℝ)≤2)) (mean.trans mb)
    (intervalIntegral.integral_nonneg_of_forall (by linarith) fun t => sq_nonneg _) (by positivity)
  have fac : T^(1+2*c)=T*(T^c)^2 := by rw [Real.rpow_add tp,Real.rpow_one,← Real.rpow_mul_natCast tp.le];congr 2 ; ring
  rw [fac]
  simp only [moment,Real.rpow_two]
  have powers : 1 ≤ (T^c)^2*(Real.log T)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ tp1)
      (one_le_pow₀ (by linarith : 1 ≤ Real.log T))
  have big : T ≤ T*(T^c)^2*(Real.log T)^2 := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right tp.le powers
  have logs : Real.log T ≤ (Real.log T)^2 := by nlinarith
  have main := mul_le_mul_of_nonneg_left logs (show 0≤2*((4*M)*T^c)^2*((6*A)*T) by positivity)
  nlinarith only [est,mass,big,main,mul_nonneg (mul_nonneg tp.le (sq_nonneg (T^c))) (sq_nonneg (Real.log T))]
end ShortPrimes
