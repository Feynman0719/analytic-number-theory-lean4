import NormalizedFormula
import DensityRange
import ConjugateCount
noncomputable section
set_option autoImplicit false
open Complex MeasureTheory Filter Set Ingham Salt.MR
open scoped Topology
namespace ShortPrimes

/-- Abel's upper bound, with the zero count evaluated only on the closed
interval [a,b]. The finite set may include either vertical boundary. -/
theorem truncated_density_sum {x a b U : ℝ} (hx : 1<x) (hab : a≤b) (S : Finset ℂ)
    (mem : ∀ p ∈ S, p∈zeroRegion a U ∧ p.re≤b) :
    (∑ p ∈ S, (analyticOrderNatAt riemannZeta p:ℝ)*x^p.re) ≤
      (zeroCount a U:ℝ)*x^a + Real.log x *
      ∫ v in a..b, (∑ p ∈ S, if v≤p.re then (analyticOrderNatAt riemannZeta p:ℝ) else 0)*x^v := by
  classical
  let m := fun p : ℂ => (analyticOrderNatAt riemannZeta p:ℝ)
  let f := fun p : ℂ => (Iic p.re).indicator (fun v : ℝ => m p*x^v)
  have xp : 0<x := by linarith
  have lp := Real.log_pos hx
  have intg (p : ℂ) : IntervalIntegrable (f p) volume a b := by
    have cont : Continuous (fun v : ℝ => m p*x^v) := by simp_rw [Real.rpow_def_of_pos xp]; fun_prop
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((cont.intervalIntegrable ..).1).indicator measurableSet_Iic
  have pt (p : ℂ) (hp : p∈S) :
      m p*x^p.re=m p*x^a + Real.log x*∫ v in a..b, f p v := by
    change _ = _ + _ * ∫ v in a..b, ({r : ℝ | r≤p.re}).indicator (fun t => m p*x^t) v
    rw [intervalIntegral.integral_indicator (show p.re ∈ Icc a b from ⟨(mem p hp).1.2.1,(mem p hp).2⟩),
      intervalIntegral.integral_const_mul,integral_rpow_base xp lp.ne']
    field_simp; ring
  have sums (v : ℝ) : ∑ p ∈ S, f p v = (∑ p ∈ S, if v≤p.re then m p else 0)*x^v := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p _
    by_cases h : v≤p.re <;> simp [f,h]
  change ∑ p ∈ S, m p*x^p.re ≤ _
  rw [Finset.sum_congr rfl pt,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    ← intervalIntegral.integral_finsetSum (fun p _ => intg p)]
  simp_rw [sums]
  exact add_le_add (mul_le_mul_of_nonneg_right ((zeroCount_le_iff a U _).mp le_rfl S (fun p hp => (mem p hp).1)) (Real.rpow_nonneg xp.le _)) le_rfl

theorem middle_mass_bound {q : ℝ} (hq : 0<q) (cut : q<3/8) :
    ∃ K : ℝ, 0<K ∧ ∀ x U : ℝ, 2≤x → 2≤U → U≤x^q →
    ∀ S : Finset ℂ, (∀ p ∈ S, p∈zeroRegion (1/2) U ∧ p.re≤7/8) →
    (∑ p ∈ S, (analyticOrderNatAt riemannZeta p:ℝ)*x^(p.re-1)) ≤
      K*(1+Real.log x)^4/x^((1-(8/3)*q)/8) := by
  classical
  obtain ⟨C,hC,density⟩ := density_below_seven_eighths
  refine ⟨2*C,by positivity,?_⟩
  intro x U hx hu cap S mem
  let k := (1-(8/3)*q)/8
  have x1 : 1≤x := by linarith
  have xp : 0<x := by linarith
  have up : 0<U := by linarith
  have lp := Real.log_pos (by linarith : 1<x)
  have lU := Real.log_nonneg (by linarith : 1≤U)
  have logU : Real.log U≤Real.log x := by
    apply Real.log_le_log up
    exact cap.trans (by simpa using Real.rpow_le_rpow_of_exponent_le x1 (by linarith : q≤1))
  let D := C*(Real.log x)^3*x^(1-k)
  have est (v : ℝ) (hv : v ∈ Icc (1/2:ℝ) (7/8)) : (zeroCount v U:ℝ)*x^v≤D := by
    have pos : 0≤(8/3)*(1-v) := by linarith [hv.2]
    have one := density v U hv.1 hv.2 hu
    have pow := Real.rpow_le_rpow up.le cap pos
    rw [← Real.rpow_mul xp.le] at pow
    have expb : q*(8/3*(1-v))+v≤1-k := by dsimp [k]; nlinarith [mul_nonneg (by linarith : 0≤1-(8/3)*q) (sub_nonneg.mpr hv.2)]
    apply (mul_le_mul_of_nonneg_right one (Real.rpow_nonneg xp.le _)).trans
    calc C*U^((8/3)*(1-v))*Real.log U^3*x^v ≤ C*x^(q*(8/3*(1-v)))*Real.log x^3*x^v := by gcongr
         _ = C*Real.log x^3*(x^(q*(8/3*(1-v)))*x^v) := by ring
         _ ≤ D := by rw [← Real.rpow_add xp]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le x1 expb) (by positivity)
  let F := fun v : ℝ => (∑ p ∈ S, if v≤p.re then (analyticOrderNatAt riemannZeta p:ℝ) else 0)*x^v
  have bound (v : ℝ) (hv : v∈Ioc (1/2:ℝ) (7/8)) : ‖F v‖≤D := by
    have cf : (∑ p ∈ S, if v≤p.re then (analyticOrderNatAt riemannZeta p:ℝ) else 0)≤zeroCount v U := by
      rw [← Finset.sum_filter]
      apply (zeroCount_le_iff v U _).mp le_rfl
      intro p hp
      obtain ⟨hs,r⟩ := Finset.mem_filter.mp hp
      obtain ⟨z,_,hi,ub⟩ := (mem p hs).1
      exact ⟨z,r,hi,ub⟩
    have nn : 0≤F v := by dsimp [F]; positivity
    rw [Real.norm_of_nonneg nn]
    exact (mul_le_mul_of_nonneg_right cf (Real.rpow_nonneg xp.le _)).trans (est v ⟨hv.1.le,hv.2⟩)
  have intB := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (1/2:ℝ)≤7/8)
    (ae_of_all _ bound) (intervalIntegrable_const (μ:=volume) (c:=D))
  simp only [intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs] at intB
  have Dp : 0≤D := by dsimp [D]; positivity
  have iB : (∫ v in (1/2:ℝ)..(7/8), F v)≤D := by linarith [le_abs_self (∫ v in (1/2:ℝ)..(7/8), F v)]
  have total := truncated_density_sum (by linarith : 1<x) (by norm_num : (1/2:ℝ)≤7/8) S mem
  change _≤_+_* (∫ v in (1/2:ℝ)..(7/8), F v) at total
  have t := total.trans (add_le_add (est _ ⟨le_rfl,by norm_num⟩) (mul_le_mul_of_nonneg_left iB lp.le))
  have norm (p : ℂ) : (analyticOrderNatAt riemannZeta p:ℝ)*x^(p.re-1) =
      ((analyticOrderNatAt riemannZeta p:ℝ)*x^p.re)/x := by rw [Real.rpow_sub xp,Real.rpow_one]; ring
  simp_rw [norm]; rw [← Finset.sum_div]
  change _≤2*C*(1+Real.log x)^4/x^k
  apply (div_le_div_of_nonneg_right t xp.le).trans
  dsimp [D]
  rw [Real.rpow_sub xp,Real.rpow_one]
  field_simp [xp.ne',(Real.rpow_pos_of_pos xp k).ne']
  nlinarith [lp.le,sq_nonneg (Real.log x),pow_nonneg lp.le 3,pow_nonneg lp.le 4]
end ShortPrimes
