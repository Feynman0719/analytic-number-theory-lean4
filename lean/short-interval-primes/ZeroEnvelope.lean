import ClassicalRegion
import TargetReduction
noncomputable section
set_option autoImplicit false
open Real Filter
open scoped Topology
namespace ShortPrimes

/-- A power improvement over the logarithmic zero-free region. -/
def PowerRegion : Prop :=
  ∃ c Y : ℝ, 0<c ∧ 3≤Y ∧ ∀ z : ℂ, riemannZeta z=0 → Y≤|z.im| →
    z.re ≤ 1-c/((log |z.im|)^(3/4:ℝ)*(log (log |z.im|))^3)

/-- Uniform in all ordinates up to x, including the bounded-height zeros. -/
theorem zero_envelope (region : PowerRegion) (A : ℝ) (a : 0<A) :
    ∀ᶠ x : ℝ in atTop,
      7/8 ≤ 1-A*log (log x)/log x ∧ 1-A*log (log x)/log x≤1 ∧
      ∀ z : ℂ, riemannZeta z=0 → |z.im|≤x → z.re≤1-A*log (log x)/log x := by
  obtain ⟨c,Y,cp,hY,H⟩ := region
  obtain ⟨d,dp,D⟩ := ClassicalRegion.classical_nonvanishing
  let V := max 8 Y
  let B := d/log (V+2)
  have v8 : 8≤V := le_max_left ..
  have bp : 0<B := div_pos dp (log_pos (by linarith))
  have ratio := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have small : Tendsto (fun x : ℝ => A*log (log x)/log x) atTop (𝓝 0) := by
    simpa [Function.comp_def,mul_div_assoc] using ratio.const_mul A
  have four := (isLittleO_log_rpow_rpow_atTop (4:ℝ) (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have four' : Tendsto (fun x : ℝ => A*(log (log x))^4/(log x)^(1/4:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def,mul_div_assoc] using four.const_mul A
  filter_upwards [small.eventually_le_const (by norm_num : (0:ℝ)<1/8),
    small.eventually_le_const bp,four'.eventually_le_const cp,
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with x slim sb sc xl
  have Lp : 0<log x := by linarith
  have lp : 0<log (log x) := log_pos (by linarith)
  refine ⟨by linarith only [slim], by have := div_nonneg (mul_nonneg a.le lp.le) Lp.le;linarith,?_⟩
  intro z zero zx
  by_cases high : V≤|z.im|
  · have t8 := v8.trans high
    have lt := InghamFinish.log_large t8
    have tp := log_pos (by linarith : 1 < |z.im|)
    have ltp := log_pos (by linarith : 1<log |z.im|)
    have ln := log_le_log (by linarith : 0 < |z.im|) zx
    have ln2 := log_le_log tp ln
    have den := mul_le_mul (Real.rpow_le_rpow tp.le ln (by norm_num : (0:ℝ)≤3/4))
      (pow_le_pow_left₀ ltp.le ln2 3) (by positivity) (by positivity)
    have pden : 0 < (log |z.im|)^(3/4:ℝ)*(log (log |z.im|))^3 := by positivity
    have e := (div_le_iff₀ (Real.rpow_pos_of_pos Lp (1/4:ℝ))).mp sc
    have key : A*log (log x)/log x ≤ c/((log x)^(3/4:ℝ)*(log (log x))^3) := by
      apply (div_le_div_iff₀ Lp (by positivity)).mpr
      have k := mul_le_mul_of_nonneg_right e (Real.rpow_nonneg Lp.le (3/4:ℝ))
      have id : (log x)^(1/4:ℝ)*(log x)^(3/4:ℝ)=log x := by rw [← Real.rpow_add Lp];norm_num
      nlinarith only [k,congrArg (fun v : ℝ => c*v) id]
    have all := key.trans (div_le_div_of_nonneg_left cp.le pden den)
    linarith only [all,H z zero ((le_max_right ..).trans high)]
  · have lt := lt_of_not_ge high
    have ll := log_le_log (by linarith [abs_nonneg z.im] : 0 < |z.im|+2) (by linarith : |z.im|+2≤V+2)
    have lpz := log_pos (by linarith [abs_nonneg z.im] : 1 < |z.im|+2)
    have cmp : B≤d/log (|z.im|+2) := div_le_div_of_nonneg_left dp.le lpz ll
    have left : z.re<1-d/log (|z.im|+2) := lt_of_not_ge (fun h => D z h zero)
    linarith only [left,cmp,sb]
end ShortPrimes
