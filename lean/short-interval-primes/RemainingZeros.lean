import LowDensity
import PrimeGap
import LongIntervals
noncomputable section
set_option autoImplicit false
open Complex Filter Set
open scoped Topology
namespace ShortPrimes

def highZeroTerm (x y U : ℝ) : ℂ := ∑ p ∈ (stripZeros_finite U).toFinset.filter (fun p => 7/8<p.re),
    weight x y p*(analyticOrderNatAt riemannZeta p:ℂ)

private theorem omitted_bound {x h : ℝ} (hx : 0<x) (hh : 0<h) (U : ℝ) :
    ‖(zeroTerm x (x+h) U-highZeroTerm x (x+h) U)/(h:ℂ)‖ ≤
      mass x ((stripZeros_finite U).toFinset.filter (fun p => p.re≤7/8)) := by
  classical
  let Z := (stripZeros_finite U).toFinset
  let S := Z.filter (fun p => p.re≤7/8)
  let F := fun p => weight x (x+h) p*(analyticOrderNatAt riemannZeta p:ℂ)
  have eq : zeroTerm x (x+h) U-highZeroTerm x (x+h) U = ∑ p ∈ S, F p := by
    have f := Finset.sum_filter_add_sum_filter_not Z (fun p => 7/8<p.re) F
    simpa [zeroTerm,highZeroTerm,S,Z,F,not_lt] using (eq_sub_of_add_eq' f).symm
  rw [eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,div_le_iff₀ hh]
  unfold mass; rw [Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum; intro p hp
  have z := (stripZeros_finite U).mem_toFinset.mp (Finset.mem_filter.mp hp).1
  have nz : p≠0 := by intro e; have a := z.2.2.2; simp [e,riemannZeta_zero] at a
  dsimp only [F]; rw [norm_mul,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_right (weight_bound hx hh.le nz z.2.1) (Nat.cast_nonneg _)).trans_eq (by ring)

/-- At the same admissible height, the high-zero sum contains the full
remaining obstruction to the normalized short-interval asymptotic. -/
theorem short_interval_iff_high_zeros {b : ℝ} (lo : 5/8<b) (hi : b<1) :
    ∃ (a : ℝ) (U : ℝ→ℝ), 1-b<a ∧ a<3/8 ∧
      (∀ᶠ x in atTop, x^a≤U x ∧ U x≤2*x^a) ∧
      (Tendsto (fun x : ℝ => (Chebyshev.psi (x+x^b)-Chebyshev.psi x)/x^b) atTop (𝓝 1) ↔
      Tendsto (fun x : ℝ => highZeroTerm x (x+x^b) (U x)/((x^b:ℝ):ℂ)) atTop (𝓝 0)) := by
  let a := (1-b+3/8)/2
  let q := (a+3/8)/2
  have small : a<3/8 := by dsimp [a]; linarith
  have ab : 1-b<a := by dsimp [a]; linarith
  have ap : 0<a := by linarith
  have aq : a<q := by dsimp [q]; linarith
  have cut : q<3/8 := by dsimp [q]; linarith
  obtain ⟨U,he,H⟩ := power_height_explicit ap (by linarith)
  refine ⟨a,U,ab,small,he,?_⟩
  have ulim : ∀ᶠ x in atTop, 2≤U x ∧ U x≤x^q := by
    filter_upwards [he,(tendsto_rpow_atTop ap).eventually_ge_atTop 2,
      (tendsto_rpow_atTop (sub_pos.mpr aq)).eventually_ge_atTop 2,eventually_gt_atTop (0:ℝ)] with x c lower extra xp
    refine ⟨lower.trans c.1,c.2.trans ?_⟩
    have bound := mul_le_mul_of_nonneg_right extra (Real.rpow_nonneg xp.le a)
    rwa [← Real.rpow_add xp,sub_add_cancel] at bound
  have negligible := mass_below_seven_eighths (by linarith) cut U ulim
  let y := fun x : ℝ => x+x^b
  let den := fun x : ℝ => ((x^b:ℝ):ℂ)
  let low := fun x => (zeroTerm x (y x) (U x)-highZeroTerm x (y x) (U x))/den x
  have lowLim : Tendsto low atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ negligible
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp using omitted_bound xp (Real.rpow_pos_of_pos xp b) (U x)
  let P := fun x : ℝ => (Chebyshev.psi (y x)-Chebyshev.psi x)/x^b
  let S := fun x : ℝ => highZeroTerm x (y x) (U x)/den x
  have err : Tendsto (fun x : ℝ => ((P x:ℂ)-1)+S x) atTop (𝓝 0) := by
    have diff := (H b (by linarith) hi.le ab).sub lowLim
    rw [sub_zero] at diff
    apply diff.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
    have nz : den x≠0 := by dsimp [den]; exact_mod_cast (Real.rpow_pos_of_pos xp b).ne'
    change (_-(den x-_))/den x - (_-_)/den x = (_:ℂ)-1+_/den x
    dsimp only [P,S,y,den]; push_cast
    dsimp [den] at nz
    field_simp
    ring
  change Tendsto P atTop (𝓝 1) ↔ Tendsto S atTop (𝓝 0)
  constructor
  · intro h
    have p : Tendsto (fun x => (P x:ℂ)-1) atTop (𝓝 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp h).sub_const (1:ℂ)
    simpa using err.sub p
  · intro z
    have p := (err.sub z).add_const (1:ℂ)
    have t : Tendsto (fun x => (P x:ℂ)) atTop (𝓝 1) := by simpa using p
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto 1).comp t
end ShortPrimes
