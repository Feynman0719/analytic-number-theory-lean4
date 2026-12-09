import PadicHaar

/-! The denominator exponent of a p-adic coefficient and a cover of each shell by unit balls. -/

open MeasureTheory Set
open scoped ENNReal
namespace PadicMass
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def depth (b : ℚ_[p]) : ℕ := (-b.valuation).toNat
private theorem p_gt : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem zero_depth (b : ℚ_[p]) : depth b = 0 ↔ ‖b‖ ≤ 1 := by
  rw [Padic.norm_le_one_iff_val_nonneg]
  unfold depth
  omega
theorem norm_at_depth {b : ℚ_[p]} (h : depth b ≠ 0) : ‖b‖ = (p : ℝ)^depth b := by
  have hb : b ≠ 0 := fun e ↦ h ((zero_depth b).mpr (by simp [e]))
  have E : (depth b : ℤ) = -b.valuation := by unfold depth at *;omega
  rw [Padic.norm_eq_zpow_neg_valuation hb,← E,zpow_natCast]
theorem depth_bound (b : ℚ_[p]) : ‖b‖ ≤ (p : ℝ)^depth b := by
  by_cases h : depth b = 0
  · simpa [h] using (zero_depth b).mp h
  · exact (norm_at_depth h).le
theorem depth_measurable : Measurable (depth (p := p)) := by
  apply measurable_to_countable'
  intro k
  by_cases hk : k = 0
  · subst k
    have E : depth ⁻¹' {0} = {b : ℚ_[p] | ‖b‖ ≤ 1} := Set.ext fun b ↦ zero_depth b
    rw [E];exact measurableSet_le (by fun_prop) measurable_const
  · have E : depth ⁻¹' {k} = {b : ℚ_[p] | ‖b‖ = (p:ℝ)^k} := by
      ext b
      change depth b = k ↔ ‖b‖ = _
      constructor
      · rintro rfl;exact norm_at_depth hk
      · intro h
        by_cases e : depth b = 0
        · have A := (zero_depth b).mp e
          have B := one_lt_pow₀ (p_gt (p := p)) hk
          linarith
        · rw [norm_at_depth e] at h
          exact (pow_right_strictMono₀ p_gt).injective h
    rw [E];exact measurableSet_eq_fun (by fun_prop) measurable_const

def numerator (b : ℚ_[p]) : ℤ_[p] := ⟨(p:ℚ_[p])^depth b * b,by
  change ‖(p:ℚ_[p])^depth b * b‖ ≤ 1
  have hp := (p_gt (p := p)).trans' zero_lt_one
  rw [norm_mul,norm_pow,Padic.norm_p,inv_pow,inv_mul_le_one₀ (by positivity)]
  exact depth_bound b⟩
theorem numerator_unit {b : ℚ_[p]} (h : depth b ≠ 0) : IsUnit (numerator b) := by
  have hp : (0:ℝ) < p := zero_lt_one.trans p_gt
  rw [PadicInt.isUnit_iff]
  change ‖(p:ℚ_[p])^depth b * b‖ = 1
  rw [norm_mul,norm_pow,Padic.norm_p,inv_pow,norm_at_depth h,inv_mul_cancel₀ (by positivity)]

def shell (p : ℕ) [Fact p.Prime] (I : SiegelMass.FiniteIdeal ℤ_[p]) : Set ℚ_[p] :=
  depth ⁻¹' {(ideals p).symm I}

theorem shell_bound (k : ℕ) :
    fieldHaar p (depth ⁻¹' {k}) ≤ (p^k : ℝ≥0∞) := by
  let lift (a : ZMod (p^k)) := (a.val : ℚ_[p]) / (p : ℚ_[p])^k
  let balls (a : ZMod (p^k)) := (fun b : ℚ_[p] ↦ b + (-lift a)) ⁻¹' Metric.closedBall 0 1
  have cover : depth ⁻¹' {k} ⊆ ⋃ a, balls a := by
    intro b hb
    change depth b = k at hb
    subst k
    let y := numerator b
    let a := modPow p (depth b) y
    refine mem_iUnion.mpr ⟨a,?_⟩
    have E : y - (a.val : ℤ_[p]) ∈ RingHom.ker (modPow p (depth b)) := by
      rw [RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at E
    change ‖(p:ℚ_[p])^depth b * b - (a.val : ℚ_[p])‖ ≤ _ at E
    have hp : (p : ℚ_[p])^depth b ≠ 0 := by exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have id : b + -lift a = ((p:ℚ_[p])^depth b * b - (a.val : ℚ_[p])) / (p:ℚ_[p])^depth b := by
      dsimp [lift];field_simp;ring
    change dist (b + -lift a) 0 ≤ 1
    rw [dist_zero_right,id,norm_div,div_le_one (norm_pos_iff.mpr hp),Padic.norm_p_pow]
    exact E
  calc
    _ ≤ fieldHaar p (⋃ a, balls a) := measure_mono cover
    _ ≤ ∑' a, fieldHaar p (balls a) := measure_iUnion_le _
    _ = _ := by
      have H a : fieldHaar p (balls a) = 1 := (measure_preimage_add_right _ _ _).trans (fieldHaar_unit p)
      simp [H,tsum_fintype]
end
end PadicMass
