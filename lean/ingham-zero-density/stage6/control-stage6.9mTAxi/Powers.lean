import Mass
noncomputable section
set_option autoImplicit false
open Real Gabriel Set
namespace InghamFinish

theorem power_control {σ T K e : ℝ} (ht : 8≤T) (hk : T≤K) (hs : σ≤1)
    (he : 0≤e) (he' : e≤1/log T) (hx : 1/2≤σ-1/log T-e) :
    let β := 1+1/log K
    let w := weight β (σ-1/log T-e)
    w∈Icc 0 1 ∧ 0≤leftPower w ∧ 0≤rightPower w ∧ leftPower w+rightPower w=1 ∧
    order w≤2 ∧ T^(leftPower w)≤exp 9*T^(exponent σ) := by
  let d := 1/log T
  let b := 1/log K
  let x := σ-d-e
  let β := 1+b
  let w := weight β x
  have lt' := log_large ht
  have lk := log_le_log (by linarith : 0<T) hk
  have dp : 0<d := one_div_pos.mpr (by linarith)
  have bp : 0<b := one_div_pos.mpr (by linarith)
  have bd : b≤d := one_div_le_one_div_of_le (by linarith) lk
  have xlow : 1/2≤x := hx
  have xhigh : x≤σ := by dsimp [x];linarith
  have hb : 1<β := by dsimp [β];linarith
  have hw : w∈Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr xlow) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith)⟩
  have den : 0<3-w := by linarith [hw.2]
  have hu : 0≤leftPower w := div_nonneg (by nlinarith [hw.2]) den.le
  have hv : 0≤rightPower w := div_nonneg (by linarith [hw.1]) den.le
  have sum : leftPower w+rightPower w=1 := by dsimp [leftPower,rightPower];field_simp;ring
  have p : order w≤2 := (div_le_iff₀ den).mpr (by linarith [hw.2])
  refine ⟨hw,hu,hv,sum,p,?_⟩
  have denom : 0<3*β-1-x := by linarith
  have base : 0<2-σ := by linarith
  have id : leftPower w=3*(β-x)/(3*β-1-x) := by
    unfold leftPower
    apply (div_eq_div_iff den.ne' denom.ne').mpr
    have hwv : w*(β-1/2)=x-1/2 := div_mul_cancel₀ _ (by linarith)
    linear_combination -6*hwv
  have diff : leftPower w≤exponent σ+9*d := calc
    _ = _ := id
    _ ≤ 3*(1-σ+3*d)/(2-σ) := by
      apply div_le_div₀ (by linarith) _ base _
      · dsimp [β,x];linarith
      · dsimp [β,x];linarith
    _ ≤ _ := by
      unfold exponent; rw [div_add',div_le_div_iff_of_pos_right base] <;> try linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) dp.le]
  have tpos : 0<T := by linarith
  have fix : T^(9*d)=exp 9 := by
    rw [rpow_def_of_pos tpos];congr 1;dsimp [d];field_simp
  calc
    _ ≤ T^(exponent σ+9*d) := Real.rpow_le_rpow_of_exponent_le (by linarith) diff
    _ = _ := by rw [Real.rpow_add tpos,fix,mul_comm]

theorem boundary_bound {T K x e : ℝ} (ht : 8≤T) (hk : T≤K) (hk' : K≤T+1)
    (he : 0≤e) (he' : e≤1) (hx : 1/2≤x) :
    2/Real.log 2+1+(2*log (100*(10+(T+e))^6*K^2)/log (30/29)+3)*π*(4-x)
    ≤ (2/log 2+1+(38/log (30/29)+3)*π*4)*log T := by
  have tpos : 0<T := by linarith
  have lt' := log_large ht
  have pos : 0<log (30/29) := log_pos (by norm_num)
  have kp : 0<K := by linarith
  have arg : 0<100*(10+(T+e))^6*K^2 := by positivity
  have big : 100*(10+(T+e))^6*K^2≤T^19 := calc
    _ ≤ T^3*(T^2)^6*(T^2)^2 := by
      gcongr
      · nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) ht 3]
      · nlinarith [sq_nonneg (T-4)]
      · nlinarith [sq_nonneg (T-4)]
    _ = _ := by ring
  have lg := log_le_log arg big
  rw [Real.log_pow] at lg
  norm_num1 at lg
  have l0 : 0≤log (100*(10+(T+e))^6*K^2) := log_nonneg (by
    have : 1≤(10+(T+e))^6 := one_le_pow₀ (by linarith)
    have : 1≤K^2 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right ‹1≤(10+(T+e))^6› (sq_nonneg K)])
  have cpos : 0≤2/log 2+1 := by positivity
  have c : 2*log (100*(10+(T+e))^6*K^2)/log (30/29)+3 ≤ (38/log (30/29)+3)*log T := by
    rw [div_add',div_add'] <;> try positivity
    field_simp
    nlinarith [mul_nonneg pos.le (show 0≤log T-1 by linarith)]
  have posA : 0≤2*log (100*(10+(T+e))^6*K^2)/log (30/29)+3 := by positivity
  have v := (mul_le_mul_of_nonneg_left (show 4-x≤4 by linarith) (mul_nonneg posA pi_pos.le)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c pi_pos.le) (by norm_num : (0:ℝ)≤4))
  nlinarith [mul_le_mul_of_nonneg_left (show 1≤log T by linarith) cpos]
end InghamFinish
