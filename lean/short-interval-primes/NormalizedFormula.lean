import QuantitativeFormula
import ZeroWeights
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
set_option autoImplicit false
open Complex Filter Real Set
open scoped Topology
namespace ShortPrimes

theorem perron_error_vanishes {a b : ℝ} (hb : 0<b) (ha : 1-b<a) :
    Tendsto (fun x : ℝ => (x*(Real.log (x*x^a))^2/x^a+(Real.log x)^2)/x^b)
      atTop (𝓝 0) := by
  have dec (u : ℝ) (pos : 0<u) : Tendsto (fun x : ℝ => (Real.log x)^2/x^u) atTop (𝓝 0) := by
    simpa only [← Real.rpow_natCast (Real.log _) 2,Nat.cast_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (2:ℝ) pos).tendsto_div_nhds_zero
  have H := ((dec (a+b-1) (by linarith)).const_mul ((1+a)^2)).add (dec b hb)
  simp only [mul_zero,add_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
  have ep : x^(a+b-1)=(x^a*x^b)/x := by rw [Real.rpow_sub xp,Real.rpow_add xp,Real.rpow_one]
  change (1+a)^2*((Real.log x)^2/x^(a+b-1))+(Real.log x)^2/x^b=_
  rw [ep,Real.log_mul xp.ne' (Real.rpow_pos_of_pos xp a).ne',Real.log_rpow xp]
  field_simp

/-- Normalized explicit formula at a power cutoff. One height function works
for all admissible interval exponents b. -/
theorem power_height_explicit {a : ℝ} (apos : 0<a) (a1 : a≤1) :
    ∃ U : ℝ → ℝ, (∀ᶠ x in atTop, x^a≤U x ∧ U x≤2*x^a) ∧
    ∀ b : ℝ, 0<b → b≤1 → 1-b<a →
    Tendsto (fun x : ℝ => (((Chebyshev.psi (x+x^b)-Chebyshev.psi x:ℝ):ℂ) -
      (((x^b:ℝ):ℂ)-zeroTerm x (x+x^b) (U x)))/((x^b:ℝ):ℂ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,H⟩ := truncated_explicit_formula
  have sel (x : ℝ) := H (max 2 (x^a)) (le_max_left ..)
  choose U mem _ bound using sel
  have large := (tendsto_rpow_atTop apos).eventually_ge_atTop 2
  refine ⟨U,?_,?_⟩
  · filter_upwards [large] with x hx
    simpa [max_eq_right hx] using mem x
  intro b hb b1 ab
  have lim := (perron_error_vanishes hb ab).const_mul C
  simp only [mul_zero] at lim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [large,eventually_ge_atTop (1:ℝ)] with x ht hx
  have xp : 0<x := by linarith
  have bp := Real.rpow_pos_of_pos xp b
  have ap : x^a≤x := by simpa using Real.rpow_le_rpow_of_exponent_le hx a1
  have br : x^b≤x := by simpa using Real.rpow_le_rpow_of_exponent_le hx b1
  have G := bound x x (x^b) (by rwa [max_eq_right ht]) bp br
  rw [max_eq_right ht] at G
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos bp]
  exact (div_le_div_of_nonneg_right G bp.le).trans_eq (by ring)

end ShortPrimes
