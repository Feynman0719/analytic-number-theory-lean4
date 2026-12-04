import Endpoints
import Applications

noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory Filter
open scoped Topology
namespace MR2016

def moll (w : ℝ) := Real.exp (-w-w^2/4)
def mollMass := ∫ w : ℝ, moll w
def endpointCost := (2*cheb*Real.exp 8)*Real.sqrt (Real.pi/(1/8))
private lemma moll_shift (w : ℝ) : moll w = Real.exp 1*Real.exp (-(1/4:ℝ)*(w+2)^2) := by
  rw [moll,←Real.exp_add]; congr 1; ring
lemma moll_int : Integrable moll := by
  simpa only [funext moll_shift] using
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)).comp_add_right 2).const_mul (Real.exp 1)
lemma mollMass_pos : 0 < mollMass := by
  rw [mollMass,funext moll_shift,integral_const_mul,
    integral_add_right_eq_self (fun x : ℝ => Real.exp (-(1/4:ℝ)*x^2)) 2, integral_gaussian]
  positivity

private lemma shift_integral (N : ℕ) (u a b : ℝ) (hab : a≤b) :
    (∫ w : ℝ, (moll w : ℂ)*sharp N u (a-w) (b-w)) =
      ∫ s in a..b, ∑ n ∈ Finset.range N, (Real.exp (-s):ℂ)*(coeff n*weight s u n) := by
  let f := fun (n : ℕ) (w : ℝ) =>
    (Ioc (a-Real.log n) (b-Real.log n)).indicator (fun w => (moll w : ℂ)*recip u n) w
  have he (w : ℝ) : (moll w : ℂ)*sharp N u (a-w) (b-w) = ∑ n ∈ Finset.range N, f n w := by
    simp only [sharp,prefixSum,←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [f]
    by_cases h1 : Real.log n≤a-w
    · rw [ite_eq_left h1,ite_eq_left (by linarith : Real.log n≤b-w),sub_self,mul_zero,Set.indicator_of_notMem]
      exact fun h => by linarith [h.1]
    · rw [ite_eq_right h1,sub_zero]
      by_cases h2 : Real.log n≤b-w
      · rw [ite_eq_left h2,Set.indicator_of_mem (show w ∈ Ioc (a-Real.log n) (b-Real.log n) from
          ⟨by linarith,by linarith⟩)]
      · rw [ite_eq_right h2,mul_zero,Set.indicator_of_notMem]; exact fun h => by linarith [h.2]
  have hf (n : ℕ) : Integrable (f n) := (moll_int.ofReal.mul_const _).indicator measurableSet_Ioc
  have cont (n : ℕ) : Continuous (fun s : ℝ => (Real.exp (-s):ℂ)*(coeff n*weight s u n)) := by
    unfold weight; fun_prop
  simp_rw [he]
  rw [integral_finsetSum _ (fun n _ => hf n),
    intervalIntegral.integral_finsetSum (fun n _ => (cont n).intervalIntegrable a b)]
  apply Finset.sum_congr rfl
  intro n _
  rw [show (∫ w, f n w) = ∫ w in Ioc (a-Real.log n) (b-Real.log n), (moll w : ℂ)*recip u n from
    integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le (by linarith)]
  rw [←intervalIntegral.integral_comp_sub_right (fun w => (moll w:ℂ)*recip u n) (Real.log n)]
  apply intervalIntegral.integral_congr
  intro s _
  rcases eq_or_ne n 0 with rfl|hn
  · simp [recip,coeff]
  have nn : 0<(n:ℝ) := by positivity
  have en : ((n:ℝ):ℂ) = Complex.exp (Real.log n) := by rw [←Complex.ofReal_exp,Real.exp_log nn]
  change (moll (s-Real.log n):ℂ)*recip u n = (Real.exp (-s):ℂ)*(coeff n*weight s u n)
  simp only [recip,phase,weight,moll,Complex.ofReal_exp]
  rw [show (n:ℂ)=Complex.exp (Real.log n) from en,div_eq_mul_inv (coeff n) _,←Complex.exp_neg]
  push_cast
  simp only [mul_assoc,mul_left_comm _ (coeff n),←Complex.exp_add]
  ring_nf

private lemma shifted_int (N : ℕ) (u a b : ℝ) : Integrable (fun w : ℝ =>
    (moll w : ℂ)*sharp N u (a-w) (b-w)) := by
  have pre (q : ℝ) : Integrable (fun w : ℝ => (moll w : ℂ)*prefixSum N u (q-w)) := by
    simp only [prefixSum,Finset.mul_sum]
    apply integrable_finsetSum
    intro n _
    have e : (fun w : ℝ => (moll w:ℂ)*(if Real.log n≤q-w then recip u n else 0)) =
        (Iic (q-Real.log n)).indicator (fun w : ℝ => (moll w:ℂ)*recip u n) := by
      funext w
      simp only [indicator,Iic,mem_ofPred_eq]
      by_cases h : Real.log n≤q-w
      · rw [ite_eq_left h,ite_eq_left (by linarith : w≤q-Real.log n)]
      · rw [ite_eq_right h,ite_eq_right (by linarith : ¬w≤q-Real.log n),mul_zero]
    rw [e]; exact (moll_int.ofReal.mul_const _).indicator measurableSet_Iic
  simp only [sharp,mul_sub]
  exact (pre b).sub (pre a)

theorem unsmooth_finite (N : ℕ) (u a b : ℝ) (hab : a≤b) :
    ‖(∫ s in a..b, ∑ n ∈ Finset.range N, (Real.exp (-s):ℂ)*(coeff n*weight s u n))
      - (mollMass:ℂ)*sharp N u a b‖ ≤ endpointCost := by
  rw [←shift_integral N u a b hab,mollMass,←integral_complex_ofReal,←integral_mul_const]
  have constInt : Integrable (fun w => (moll w:ℂ)*sharp N u a b) := moll_int.ofReal.mul_const _
  rw [←integral_sub (shifted_int N u a b) constInt]
  let B := 2*cheb*Real.exp 8
  have hi := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/8)).const_mul B
  calc
    _ ≤ ∫ w : ℝ, B*Real.exp (-(1/8:ℝ)*w^2) :=
      MeasureTheory.norm_integral_le_of_norm_le hi (ae_of_all _ fun w => by
        rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < moll w from Real.exp_pos _)]
        have e := mul_le_mul_of_nonneg_left (window_change N u a b w) (Real.exp_pos (-w-w^2/4)).le
        apply e.trans
        dsimp [moll,B]
        rw [mul_left_comm _ (2*cheb),←Real.exp_add,mul_assoc (2*cheb) (Real.exp 8),←Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) cheb_pos.le)
        apply Real.exp_le_exp.mpr
        rcases le_total 0 w with h|h
        · rw [abs_of_nonneg h]; nlinarith [sq_nonneg w]
        · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (w+8)])
    _ = _ := by rw [integral_const_mul,integral_gaussian]; rfl

end MR2016
