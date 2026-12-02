import WeylDensity
import TargetReduction
noncomputable section
set_option autoImplicit false
open Complex MeasureTheory Filter Set Ingham Salt.MR
open scoped Topology
namespace ShortPrimes
theorem high_mass_bound {q η : ℝ} (hη : 0<η) (hq : q≤1) (cut : (8/3+η)*q<1) :
    ∃ K : ℝ, 0<K ∧ ∀ x U b : ℝ, 7/8≤b → b≤1 → 2≤x → 2≤U → U≤x^q →
    ∀ S : Finset ℂ, (∀ p ∈ S, p∈zeroRegion (7/8) U ∧ p.re≤b) →
    (∑ p ∈ S, (analyticOrderNatAt riemannZeta p:ℝ)*x^(p.re-1)) ≤
      K*(1+Real.log x)^4/x^((1-(8/3+η)*q)*(1-b)) := by
  classical
  obtain ⟨C,hC,density⟩ := weyl_zero_density η hη
  refine ⟨2*C,by positivity,?_⟩
  intro x U b hb hb1 hx hu cap S mem
  let k := (1-(8/3+η)*q)*(1-b)
  have x1 : 1≤x := by linarith
  have xp : 0<x := by linarith
  have up : 0<U := by linarith
  have lp := Real.log_pos (by linarith : 1<x)
  have lU := Real.log_nonneg (by linarith : 1≤U)
  have logU : Real.log U≤Real.log x := by
    apply Real.log_le_log up
    exact cap.trans (by simpa using Real.rpow_le_rpow_of_exponent_le x1 (by linarith : q≤1))
  let D := C*(Real.log x)^3*x^(1-k)
  have est (v : ℝ) (hv : v ∈ Icc (7/8:ℝ) b) : (zeroCount v U:ℝ)*x^v≤D := by
    have pos : 0≤(8/3+η)*(1-v) := mul_nonneg (by linarith) (by linarith [hv.2])
    have one := density v U (by linarith [hv.1]) (hv.2.trans hb1) hu
    have pow := Real.rpow_le_rpow up.le cap pos
    rw [← Real.rpow_mul xp.le] at pow
    have expb : q*((8/3+η)*(1-v))+v≤1-k := by dsimp [k]; nlinarith [mul_nonneg (by linarith : 0≤1-(8/3+η)*q) (sub_nonneg.mpr hv.2)]
    apply (mul_le_mul_of_nonneg_right one (Real.rpow_nonneg xp.le _)).trans
    calc C*U^((8/3+η)*(1-v))*Real.log U^3*x^v ≤ C*x^(q*((8/3+η)*(1-v)))*Real.log x^3*x^v := by gcongr
         _ = C*Real.log x^3*(x^(q*((8/3+η)*(1-v)))*x^v) := by ring
         _ ≤ D := by rw [← Real.rpow_add xp]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le x1 expb) (by positivity)
  let F := fun v : ℝ => (∑ p ∈ S, if v≤p.re then (analyticOrderNatAt riemannZeta p:ℝ) else 0)*x^v
  have bound (v : ℝ) (hv : v∈Ioc (7/8:ℝ) b) : ‖F v‖≤D := by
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
  have intB := intervalIntegral.norm_integral_le_of_norm_le hb
    (ae_of_all _ bound) (intervalIntegrable_const (μ:=volume) (c:=D))
  simp only [intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs] at intB
  have Dp : 0≤D := by dsimp [D]; positivity
  have iB : (∫ v in (7/8:ℝ)..b, F v)≤D := by nlinarith [le_abs_self (∫ v in (7/8:ℝ)..b, F v),mul_nonneg (show 0≤1-(b-7/8) by linarith) Dp]
  have total := truncated_density_sum (by linarith : 1<x) hb S mem
  change _≤_+_* (∫ v in (7/8:ℝ)..b, F v) at total
  have t := total.trans (add_le_add (est _ ⟨le_rfl,hb⟩) (mul_le_mul_of_nonneg_left iB lp.le))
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
