import Stage6Check
noncomputable section
set_option autoImplicit false
open Real Gabriel
namespace InghamFinish

def exponent (σ : ℝ) := 3*(1-σ)/(2-σ)

theorem log_large {T : ℝ} (ht : 8≤T) : 2≤log T := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<8) ht
  rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow] at h
  norm_num1 at h
  linarith [Real.log_two_gt_d9]

theorem log_bound {T y : ℝ} (ht : 2≤T) (hy : 0<y) (hy' : y≤2*T) : log y≤2*log T := by
  have b := Real.log_le_log hy hy'
  rw [Real.log_mul (by norm_num) (by linarith)] at b
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) ht]

theorem mass_bounds {A B C : ℝ} (hA : 0<A) (hB : 0<B) (hC : 0<C) :
    ∃ D : ℝ, 1≤D ∧ ∀ K T : ℝ, 8≤T → T≤K → K≤T+1 →
    leftMass A B K T≤T*(D*(log T)^2) ∧ rightMass C K T≤D*(log T)^2 := by
  let d := 162*A+8*B+1
  have hd : 1≤d := by dsimp [d];linarith
  let Z : ℝ := 2*3^8*4
  refine ⟨Z*(d+2)+8*C+1,by dsimp [Z];linarith,?_⟩
  intro K T hT hK kT
  let l := log T
  have hl : 2≤l := log_large hT
  have tpos : 0<T := by linarith
  have kpos : 0<K := by linarith
  have vpos : 0<T+2 := by linarith
  have hlogV := log_bound (by linarith : 2≤T) vpos (by linarith)
  have hlogK := log_bound (by linarith : 2≤T) kpos (by linarith)
  have lv := log_nonneg (by linarith : 1≤T+2)
  have lk := log_nonneg (by linarith : 1≤K)
  have a : A*(T+2)*(1+log (T+2))^4≤(d*T)*l^4 := calc
    _ ≤ A*(2*T)*(3*l)^4 := by gcongr <;> dsimp [l] at * <;> linarith
    _ = (162*A*T)*l^4 := by ring
    _ ≤ _ := by gcongr; dsimp [d];linarith
  have b : B*(T+2+K)*log K≤(d*T)*l := calc
    _ ≤ B*(4*T)*(2*l) := by gcongr; linarith
    _ = (8*B*T)*l := by ring
    _ ≤ _ := by gcongr; dsimp [d];linarith
  have dl : 0<d*T := mul_pos (by linarith) tpos
  have lp : 0<l := by linarith
  have fac : ((d*T)*l^4)^(1/3:ℝ)*((d*T)*l)^(2/3:ℝ)=(d*T)*l^2 := by
    rw [Real.mul_rpow dl.le (by positivity),Real.mul_rpow dl.le lp.le,← Real.rpow_natCast_mul lp.le]
    calc
      _ = ((d*T)^(1/3:ℝ)*(d*T)^(2/3:ℝ))*(l^((4:ℝ)*(1/3))*l^(2/3:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add dl,← Real.rpow_add lp];norm_num
  have prod := mul_le_mul (Real.rpow_le_rpow (by positivity) a (by norm_num : (0:ℝ)≤1/3))
    (Real.rpow_le_rpow (by positivity) b (by norm_num : (0:ℝ)≤2/3)) (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (by positivity) _)
  rw [fac] at prod
  have big : T≤T*l^2 := le_mul_of_one_le_right tpos.le (by nlinarith)
  have extra : 0≤T*(8*C+1)*l^2 := by positivity
  constructor
  · change 2*3^8*(4*(_+ (T+2)))≤T*((Z*(d+2)+8*C+1)*l^2)
    dsimp [Z];nlinarith
  · have kt := (div_le_one kpos).mpr hK
    change C*(1+T/K)*log K^2≤(Z*(d+2)+8*C+1)*l^2
    calc
      _ ≤ C*2*(2*l)^2 := by gcongr; linarith
      _ = 8*C*l^2 := by ring
      _ ≤ _ := by gcongr; dsimp [Z];linarith
end InghamFinish
