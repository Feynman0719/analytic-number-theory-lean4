import MR5Interior
import MR5WindowLp

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Finset
namespace MR2016

lemma exp_window_bound {s : ℝ} (sp : 0<s) (su : s≤1) :
    1≤(Real.exp s-1)/s ∧ (Real.exp s-1)/s≤3 ∧ (Real.exp s-1)/s-1≤2*s := by
  have ub : ∀ t ∈ Set.Icc 0 s,Real.exp t≤Real.exp 1 := fun _ ht => Real.exp_le_exp.mpr (ht.2.trans su)
  have exp3 : Real.exp 1≤3 := by linarith [Real.exp_one_lt_d9]
  have lin {w : ℝ} (wn : 0≤w) (ws : w≤ s) : Real.exp w-1≤3*w := by
    have m := intervalIntegral.integral_mono_on (μ := volume) wn (Real.continuous_exp.intervalIntegrable ..)
      (g := fun _ => (3:ℝ)) intervalIntegrable_const (fun t ht => (ub t ⟨ht.1,ht.2.trans ws⟩).trans exp3)
    rw [integral_exp,Real.exp_zero,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at m; linarith
  have err := intervalIntegral.integral_mono_on (μ := volume) sp.le (Real.continuous_exp.intervalIntegrable ..)
    ((show Continuous (fun t : ℝ => 1+3*t) by fun_prop).intervalIntegrable ..)
    (fun t ht => by linarith [lin ht.1 ht.2])
  rw [integral_exp,Real.exp_zero,intervalIntegral.integral_add (f := fun _ => (1:ℝ)) (g := fun t => 3*t) intervalIntegrable_const
    ((show Continuous (fun t : ℝ => 3*t) by fun_prop).intervalIntegrable ..),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,integral_id,smul_eq_mul,sub_zero] at err
  refine ⟨(one_le_div sp).mpr (by linarith [Real.add_one_le_exp s]),
    (div_le_iff₀ sp).mpr (lin sp.le le_rfl),?_⟩
  apply sub_le_iff_le_add.mpr; rw [div_le_iff₀ sp]; nlinarith

def dyadicMean (X : ℝ) (f : ℕ → ℝ) := intervalSum f X (2*X)/X
def logGap (X : ℝ) (f : ℕ → ℝ) (s R z : ℝ) :=
  ‖logWindow (dyadicNaturals X) (fun n => (f n:ℂ)) s z-
      logWindow (dyadicNaturals X) (fun n => (f n:ℂ)) R z‖

lemma gap_real (X : ℝ) (f : ℕ → ℝ) (s R z : ℝ) :
    |realLogMean X f s z-realLogMean X f R z|=logGap X f s R z := by
  unfold logGap; rw [←realLogMean_cast,←realLogMean_cast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

/-- For one integer start away from the right endpoint, the additive average
is recovered using the relative-window gap and explicit endpoint losses. -/
theorem additive_deviation {X x h s R A E : ℝ} (x1 : 1≤X) (h1 : 1≤h)
    (xx : X≤x) (sp : 0<s) (sr : s≤R) (Ru : R≤1)
    (edge : (x+h)*Real.exp R≤2*X) (f : ℕ → ℝ) (fb : ∀ n : ℕ,0<n → |f n|≤1)
    (center : ∀ v y : ℝ, X≤v → v≤y → y≤4*X → |intervalSum f v y-(y-v)*A|≤E) :
    |deviation f X h x| ≤
      9*(X/h)*(∫ z in Real.log x..Real.log (x+h),logGap X f s R z) +
      (18*s*X+4)/h+3*((2*E+1)/(X*R))+4*s := by
  let D := dyadicMean X f
  let v := x+h
  let a := Real.log x
  let b := Real.log v
  let lam := (Real.exp s-1)/s
  have Xp := zero_lt_one.trans_le x1
  have xp := Xp.trans_le xx
  have hp : 0<h := by linarith
  have xv : x<v := by dsimp [v]; linarith
  have vp := xp.trans xv
  have RP := sp.trans_le sr
  have xy : v≤2*X := (le_mul_of_one_le_right vp.le (Real.one_le_exp RP.le)).trans edge
  have ab := Real.log_lt_log xp xv
  have expB := exp_window_bound sp (sr.trans Ru)
  have den := sub_pos.mpr (Real.one_lt_exp_iff.mpr sp)
  have ln : 1≤lam := expB.1
  have lu : lam≤3 := expB.2.1
  have lam_pos := zero_lt_one.trans_le ln
  have gx := log_window_gap_integrable (dyadicNaturals X) (fun n => (f n:ℂ)) sp RP
  have D2 : |D|≤2 := by
    dsimp [D,dyadicMean]; rw [abs_div,abs_of_pos Xp,div_le_iff₀ Xp]
    have s := window_sum_abs Xp x1 f fb; rw [←two_mul] at s; linarith
  let err := (2*E+1)/(X*R)
  have en := (abs_nonneg _).trans (center X X le_rfl le_rfl (by linarith))
  have errn : 0≤err := by dsimp [err]; positivity
  have sm := additive_log_smoothing (dyadicNaturals X) f
    (fun n m => Nat.cast_pos.mp (Xp.trans_le ((mem_dyadic X Xp.le n).mp m).1))
    (fun n m => fb n (Nat.cast_pos.mp (Xp.trans_le ((mem_dyadic X Xp.le n).mp m).1))) xp xv.le sp
  rw [dyadic_closed_sum Xp xx xv.le xy f] at sm
  let G := fun z => logGap X f s R z
  let F := fun z => logBlock (dyadicNaturals X) f s z/s - Real.exp z*D
  let V := fun z => 9*X*G z+(3*err+4*s)*Real.exp z
  have point (z : ℝ) (hz : z∈Set.Icc a b) : |F z|≤V z := by
    have zl : x≤Real.exp z := (Real.log_le_iff_le_exp xp).mp hz.1
    have zu : Real.exp z≤v := (Real.le_log_iff_exp_le vp).mp hz.2
    have large := log_mean_long_point x1 (xx.trans zl) RP Ru (z := z) (by
      rw [Real.exp_add]
      exact (mul_le_mul_of_nonneg_right zu (Real.exp_pos R).le).trans edge) f fb center
    change |realLogMean X f R z-D|≤err at large
    have smal := abs_sub (realLogMean X f s z-realLogMean X f R z) (D-realLogMean X f R z)
    rw [sub_sub_sub_cancel_right,gap_real,abs_sub_comm D] at smal
    have bound : |realLogMean X f s z-D|≤G z+err := by linarith
    have lin : F z=Real.exp z*(lam*(realLogMean X f s z-D)+(lam-1)*D) := by
      dsimp [F,lam,realLogMean]; rw [Real.exp_neg]; field_simp [den.ne']; ring
    rw [lin,abs_mul,abs_of_pos (Real.exp_pos z)]
    have m := abs_add_le (lam*(realLogMean X f s z-D)) ((lam-1)*D)
    rw [abs_mul,abs_mul,abs_of_pos lam_pos,abs_of_nonneg (sub_nonneg.mpr ln)] at m
    have first := mul_le_mul lu bound (abs_nonneg _) (by norm_num : (0:ℝ)≤3)
    have second := mul_le_mul expB.2.2 D2 (abs_nonneg D) (mul_nonneg (by norm_num) sp.le)
    apply (mul_le_mul_of_nonneg_left (m.trans (add_le_add first second)) (Real.exp_pos z).le).trans
    change _≤9*X*G z+(3*err+4*s)*Real.exp z
    nlinarith only [mul_le_mul_of_nonneg_right (zu.trans (xy.trans (by linarith : 2*X≤3*X))) (show 0≤G z from norm_nonneg _)]
  have bi : IntervalIntegrable (logBlock (dyadicNaturals X) f s) volume a b := by
    unfold logBlock; rw [intervalIntegrable_iff]; apply integrable_finsetSum; intro n _
    have id (z : ℝ) : (if z≤Real.log n ∧ Real.log n<z+s then f n else 0)=
      (Set.Ioc (Real.log n-s) (Real.log n)).indicator (fun _ => f n) z := by
      simp only [Set.indicator,Set.mem_Ioc]; split_ifs <;> grind
    simp_rw [id]; exact ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc).integrableOn
  have fi := (bi.div_const s).sub ((Real.continuous_exp.intervalIntegrable a b (μ := volume)).mul_const D)
  have vi := ((gx.1 a b).const_mul (9*X)).add ((Real.continuous_exp.intervalIntegrable a b (μ := volume)).const_mul (3*err+4*s))
  have ib := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := F) ab.le
  have mo := intervalIntegral.integral_mono_on (μ := volume) ab.le fi.norm vi point
  have eb : (∫ z in a..b,Real.exp z)=h := by rw [integral_exp,Real.exp_log vp,Real.exp_log xp]; dsimp [v]; ring
  change |∫ z in a..b,F z|≤_ at ib
  have int := ib.trans mo
  change |∫ z in a..b,logBlock (dyadicNaturals X) f s z/s-Real.exp z*D|≤
    ∫ z in a..b,9*X*G z+(3*err+4*s)*Real.exp z at int
  rw [intervalIntegral.integral_sub (bi.div_const s) ((Real.continuous_exp.intervalIntegrable a b).mul_const D),
    intervalIntegral.integral_div,intervalIntegral.integral_mul_const,eb,
    intervalIntegral.integral_add (f := fun z => 9*X*G z) (g := fun z => (3*err+4*s)*Real.exp z) ((gx.1 a b).const_mul (9*X)) ((Real.continuous_exp.intervalIntegrable a b).const_mul (3*err+4*s)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,eb] at int
  have t := abs_sub (intervalSum f x v-(∫ z in a..b,logBlock (dyadicNaturals X) f s z)/s)
    (h*D-(∫ z in a..b,logBlock (dyadicNaturals X) f s z)/s)
  rw [sub_sub_sub_cancel_right,abs_sub_comm (h*D)] at t
  have se : Real.exp s-1≤3*s := (div_le_iff₀ sp).mp lu
  have cost : 2*((Real.exp s-1)*v+2)≤18*s*X+4 := by
    nlinarith only [mul_le_mul se xy vp.le (by positivity : 0≤3*s),mul_nonneg sp.le Xp.le]
  change |intervalSum f x v/h-D|≤_
  rw [show intervalSum f x v/h-D=(intervalSum f x v-h*D)/h by field_simp,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  change _≤(9*(X/h)*(∫ z in a..b,G z)+(18*s*X+4)/h+3*err+4*s)*h
  field_simp [hp.ne']
  change |intervalSum f x v-(∫ z in a..b,logBlock (dyadicNaturals X) f s z)/s|≤_ at sm
  linarith only [t,sm,int,cost]
end MR2016
