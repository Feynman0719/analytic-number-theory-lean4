import TwoSided
import Interpolation
import Mathlib.Analysis.Fourier.FourierTransformDeriv
open Real Set MeasureTheory FourierTransform Complex
noncomputable section
namespace CMQR.Mesh
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
def T : ℝ := 13/25
def Q (t : ℝ) : ℂ := stair delta Staircase.vs 1 0 t
def positivePart : ℝ → ℂ := (Ioc 0 T).indicator Q
def K (t : ℝ) : ℂ := -2*(π:ℂ)*I*t
def momentF (n : ℕ) (t : ℝ) : ℂ := K t^n*positivePart t
def wave (x : ℝ) : ℂ := (2*(π:ℂ))*𝓕 Q x

theorem qInt : Integrable Q := (stairInt delta Staircase.vs 1 0).ofReal
private theorem supportStair (δ : ℝ) (hd : 0≤δ) (vs : List ℚ) (b : ℚ) (n : ℕ) (t : ℝ)
    (ht : (n+vs.length:ℕ)*δ<t) : stair δ vs b n t=0 := by
  induction vs generalizing n b with
  | nil => simp only [List.length_nil,Nat.add_zero] at ht
           simp [stair,cut,not_le.mpr ht]
  | cons v vs ih =>
    have hn : (n:ℝ)*δ<t := by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at ht
      nlinarith [mul_nonneg (Nat.cast_nonneg vs.length : (0:ℝ)≤vs.length) hd]
    simp only [stair,cut,indicator_of_notMem (show t∉Iic ((n:ℝ)*δ) from not_le.mpr hn),mul_zero,zero_add]
    apply ih
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

private theorem boxQ (t : ℝ) :
    if t≤0 then Q t=(weight t:ℝ) else -(1/2:ℝ)*weight t ≤ (Q t).re ∧ (Q t).re≤weight t := by
  have b := stairBox delta (by norm_num [delta]) Staircase.vs (1/2) (by norm_num)
    (by decide +kernel : ∀ v∈Staircase.vs, -(1/2:ℚ)≤v ∧ v≤1) t
  by_cases ht : t≤0
  · simp only [ht,ite_true] at b ⊢
    change ((stair delta Staircase.vs 1 0 t:ℝ):ℂ)=_
    exact_mod_cast b
  · simp only [ht,ite_false] at b ⊢
    simpa [Q] using b

theorem qSplit : Q=fun t => cutC 0 t+positivePart t := by
  funext t; by_cases h : t≤0
  · have e := boxQ t; simp [h] at e
    simp [cutC,cut,positivePart,h,not_lt.mpr h,e]
  · have hn := lt_of_not_ge h
    by_cases ht : t≤T
    · simp [cutC,cut,positivePart,h,hn,ht]
    · have ln : Staircase.vs.length=96 := by decide +kernel
      have endq := supportStair delta (by norm_num [delta]) Staircase.vs 1 0 t
        (by rw [ln]; norm_num [delta,T] at ht ⊢; linarith)
      simp [cutC,cut,h,positivePart,ht,Q,endq]

private theorem intMul (g : ℝ → ℂ) (hg : Continuous g) :
    Integrable (fun t => g t*positivePart t) := by
  have h := (IntegrableOn.continuousOn_mul_of_subset hg.continuousOn qInt.integrableOn
    (K:=Icc (0:ℝ) T) isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  convert h using 1; funext t
  by_cases ht : t∈Ioc (0:ℝ) T <;> simp [positivePart,ht]

private theorem posBound {t : ℝ} (ht : t ∈ Ioc 0 T) : ‖Q t‖≤6 := by
  have b := boxQ t
  simp only [not_le.mpr ht.1,ite_false] at b
  have et : weight t≤6 := by
    apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 pi_pos.le)).trans
    have e : π*T=96*(π*delta) := by unfold T delta; ring
    rw [e,show (96:ℝ)=(96:ℕ) by norm_num,Real.exp_nat_mul]
    apply (pow_le_pow_left₀ (exp_pos _).le radiusBox.2 96).trans
    norm_num [rHi]
  rw [Q,Complex.norm_real,Real.norm_eq_abs]
  change -(1/2:ℝ)*weight t≤stair delta Staircase.vs 1 0 t ∧ stair delta Staircase.vs 1 0 t ≤ weight t at b
  rw [abs_le]; constructor <;> linarith [b.1,b.2]

theorem mDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (𝓕 (momentF n)) (𝓕 (momentF (n+1)) x) x := by
  have hi := intMul (fun t => K t ^ n) (by unfold K; fun_prop)
  have hj := intMul (fun t => (t:ℂ)*K t^n) (by unfold K; fun_prop)
  have hi' : Integrable (fun t : ℝ => t • momentF n t) := by
    simpa only [momentF,Complex.real_smul,mul_assoc] using hj
  have d := Real.hasDerivAt_fourier hi hi' x
  have eq : momentF (n+1) = fun t : ℝ => (-2*(π:ℂ)*I*t) • (K t^n*positivePart t) := by
    funext t; simp [momentF,K,smul_eq_mul,pow_succ]; ring
  rw [eq]; exact d

theorem posAcc (x : ℝ) : 2*π*‖𝓕 (momentF 2) x‖≤73 := by
  have b := Real.norm_fourier_le_integral_norm (momentF 2) x
  let k := (2*π)^2*6
  have mono : (∫ t, ‖momentF 2 t‖) ≤ ∫ t, (Ioc (0:ℝ) T).indicator (fun y => k*y^2) t := by
    apply integral_mono (intMul (fun t => K t^2) (by unfold K; fun_prop)).norm
      (((show Continuous (fun y : ℝ => k*y^2) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self |>.integrable_indicator measurableSet_Ioc)
    intro t; by_cases ht : t∈Ioc (0:ℝ) T
    · simp only [positivePart,indicator_of_mem ht,norm_mul,norm_pow,K,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1.le,mul_one,norm_neg]
      norm_num [abs_of_pos pi_pos,k]
      nlinarith only [mul_le_mul_of_nonneg_left (posBound ht) (sq_nonneg (2*π*t))]
    · simp [positivePart,ht]
  have ev : (∫ t, (Ioc (0:ℝ) T).indicator (fun y => k*y^2) t)=k*T^3/3 := by
    rw [integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le (by norm_num [T] : 0≤T),intervalIntegral.integral_const_mul,integral_pow]
    norm_num; ring
  rw [ev] at mono
  apply (mul_le_mul_of_nonneg_left (b.trans mono) (by positivity : 0≤2*π)).trans
  dsimp [k,T]
  have h := pow_le_pow_left₀ pi_pos.le Real.pi_lt_d6.le 3
  nlinarith only [h]
end CMQR.Mesh
