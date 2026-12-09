import PadicGauss
import LatticeSplit
import LatticeIsometry
import LatticeMass

/-! Integration over all p-adic coefficients by the finite-index ideal stratification theorem. -/

open MeasureTheory Set
open scoped ENNReal
namespace PadicMass
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem character_on_integers (x : ℤ_[p]) : character (x : ℚ_[p]) = 1 := by
  have h := standard_fraction (p := p) 0 x
  have z : modPow p 0 x = 0 := by
    have : Subsingleton (ZMod (p^0)) := by simp only [pow_zero];infer_instance
    exact Subsingleton.elim _ _
  unfold residueChar at h
  rw [z,AddChar.map_zero_eq_one,pow_zero,div_one] at h
  exact h

theorem character_continuous : Continuous (character (p := p)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply continuousAt_const.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0:ℝ) < 1)] with y hy
  have h : ‖y-x‖ ≤ 1 := (by simpa [Metric.mem_ball,dist_eq_norm] using hy : ‖y-x‖ < 1).le
  have e := character_on_integers (⟨y-x,h⟩ : ℤ_[p])
  change character (y-x) = 1 at e
  conv_lhs => rw [← sub_add_cancel y x, AddChar.map_add_eq_mul,e,one_mul]

theorem all_depths (k : ℕ) : depth ((p:ℚ_[p])^(-(k:ℤ))) = k := by
  have e := Padic.norm_p_zpow (p := p) (-(k:ℤ))
  simp only [neg_neg,zpow_natCast] at e
  have bound := depth_bound ((p:ℚ_[p])^(-(k:ℤ)))
  rw [e] at bound
  exact le_antisymm (depth_le e.le)
    ((pow_right_strictMono₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1:ℝ)<p)).le_iff_le.mp bound)

theorem domain_volume (p n : ℕ) [Fact p.Prime] :
    Measure.pi (fun _ : Fin n ↦ intHaar p) Set.univ = 1 := measure_univ

theorem lintegral_padic_gauss_le_idealZeta (hp : Odd p) {μ : ℝ} (hμ : 0 < μ)
    (n : ℕ) (hn : 2*(μ+1) ≤ n) :
    ∫⁻ b : ℚ_[p], ENNReal.ofReal ‖gauss b n‖ ∂fieldHaar p ≤ SiegelMass.idealZeta ℤ_[p] μ := by
  let f (b : ℚ_[p]) := ENNReal.ofReal ‖gauss b n‖
  have val (b : ℚ_[p]) : f b = ((p^depth b : ℕ) : ℝ≥0∞)^(-(n:ℝ)/2) := by
    dsimp only [f]
    rw [norm_gauss hp,← ENNReal.ofReal_rpow_of_pos (by exact_mod_cast pow_pos (Fact.out : p.Prime).pos _)]
    simp
  have measurable_f : Measurable f := by
    simp_rw [funext val]
    exact (measurable_of_countable (fun k : ℕ ↦ ((p^k : ℕ) : ℝ≥0∞)^(-(n:ℝ)/2))).comp depth_measurable
  have estimate (b : ℚ_[p]) : ∃ I, b ∈ shell p I ∧
      (SiegelMass.index ℤ_[p] I : ℝ≥0∞)^μ * f b * fieldHaar p (shell p I) ≤ 1 := by
    let k := depth b
    let q : ℝ≥0∞ := (p^k : ℕ)
    have hq : 1 ≤ q := by change (1:ℝ≥0∞) ≤ ((p^k : ℕ) : ℝ≥0∞);exact_mod_cast (Nat.one_le_pow k p (Fact.out : p.Prime).pos)
    have h0 : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le hq)
    have ht : q ≠ ⊤ := ENNReal.natCast_ne_top _
    refine ⟨ideals p k,?_,?_⟩
    · simp [shell,k]
    · rw [show shell p (ideals p k) = depth ⁻¹' {k} by simp [shell],val]
      rw [show SiegelMass.index ℤ_[p] (ideals p k) = p^k from index_layer p k]
      change q^μ * q^(-(n:ℝ)/2) * fieldHaar p (depth ⁻¹' {k}) ≤ 1
      calc
        _ ≤ q^μ * q^(-(n:ℝ)/2) * q := by
          gcongr; simpa only [q,Nat.cast_pow] using shell_bound (p := p) k
        _ = q^(μ + -(n:ℝ)/2 + 1) := by rw [ENNReal.rpow_add _ _ h0 ht,ENNReal.rpow_add _ _ h0 ht,ENNReal.rpow_one]
        _ ≤ q^(0:ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hq (by linarith)
        _ = 1 := ENNReal.rpow_zero
  simpa only [mul_one,f] using SiegelMass.lintegral_le_idealZeta_mul ℤ_[p] (fieldHaar p) μ (idealZeta_ne_top p hμ)
    f measurable_f (shell p) (fun I ↦ depth_measurable (measurableSet_singleton _)) 1
    (Filter.Eventually.of_forall estimate)

theorem lintegral_padic_gauss_le (hp : Odd p) {μ : ℝ} (hμ : 0 < μ) (n : ℕ)
    (hn : 2*(μ+1) ≤ n) :
    ∫⁻ b : ℚ_[p], ENNReal.ofReal ‖gauss b n‖ ∂fieldHaar p ≤ (1-(p:ℝ≥0∞)^(-μ))⁻¹ := by
  rw [← idealZeta_eq]
  exact lintegral_padic_gauss_le_idealZeta hp hμ n hn
end
end PadicMass

open Lean Elab Command in
run_cmd do
  let decl ← getConstInfo ``PadicMass.lintegral_padic_gauss_le_idealZeta
  unless (decl.value? true).any (fun proof ↦ proof.getUsedConstants.contains
      ``SiegelMass.lintegral_le_idealZeta_mul) do
    throwError "Missing direct dependency on the ideal stratification theorem"
  logInfo "Direct proof dependency verified: SiegelMass.lintegral_le_idealZeta_mul"
#print axioms PadicMass.idealZeta_eq
#print axioms PadicMass.idealZeta_ne_top
#print axioms PadicMass.fieldHaar_unit
#print axioms PadicMass.intHaar_ideal
#print axioms PadicMass.haar_average
#print axioms PadicMass.character_continuous
#print axioms PadicMass.conductor
#print axioms PadicMass.all_depths
#print axioms PadicMass.shell_bound
#print axioms PadicMass.norm_gauss
#print axioms PadicMass.domain_volume
#print axioms PadicMass.lintegral_padic_gauss_le_idealZeta
#print axioms PadicMass.lintegral_padic_gauss_le
