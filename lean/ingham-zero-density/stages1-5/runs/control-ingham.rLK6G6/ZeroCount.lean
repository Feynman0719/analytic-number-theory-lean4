import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Analysis.Analytic.Order

set_option autoImplicit false
open Set
open scoped BigOperators

namespace Ingham

def zeroRegion (σ T : ℝ) : Set ℂ :=
  {ρ | riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ 0 < ρ.im ∧ ρ.im ≤ T}

theorem zeroRegion_finite (σ T : ℝ) : (zeroRegion σ T).Finite := by
  have hc := (isCompact_Icc (a := σ) (b := 1)).reProdIm
    (isCompact_Icc (a := (0 : ℝ)) (b := T))
  apply hc.inter_riemannZetaZeros_finite.subset
  intro ρ h
  obtain ⟨hz, hσ, hpos, hT⟩ := h
  have hlt : ρ.re < 1 := lt_of_not_ge fun hge => riemannZeta_ne_zero_of_one_le_re hge hz
  exact ⟨⟨⟨hσ, hlt.le⟩, hpos.le, hT⟩, hz⟩

theorem multiplicity_spec {ρ : ℂ} (hz : riemannZeta ρ = 0) :
    0 < analyticOrderNatAt riemannZeta ρ ∧
    (analyticOrderNatAt riemannZeta ρ : ℕ∞) = analyticOrderAt riemannZeta ρ := by
  have hρ : ρ ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ hz)
  have hfin : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    apply AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (x := (2 : ℂ)) analyticOn_riemannZeta
      (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected (by simp) hρ
    rw [analyticOrderAt_eq_zero.mpr (.inr (riemannZeta_ne_zero_of_one_le_re (by norm_num)))]
    exact ENat.zero_ne_top
  have hcast := Nat.cast_analyticOrderNatAt hfin
  refine ⟨Nat.pos_of_ne_zero fun h => ?_, hcast⟩
  exact ((analyticOn_riemannZeta ρ hρ).analyticOrderAt_ne_zero.mpr hz)
    (by simpa [h] using hcast.symm)

noncomputable def zeroCount (σ T : ℝ) : ℕ :=
  ∑ ρ ∈ (zeroRegion_finite σ T).toFinset, analyticOrderNatAt riemannZeta ρ

theorem zeroCount_le_iff (σ T B : ℝ) :
    (zeroCount σ T : ℝ) ≤ B ↔
    ∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧
      0 < ρ.im ∧ ρ.im ≤ T) →
      (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ B := by
  classical
  let Z := (zeroRegion_finite σ T).toFinset
  have hsum : (zeroCount σ T : ℝ) =
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) := by simp [zeroCount, Z]
  rw [hsum]
  constructor
  · intro h S hS
    apply le_trans _ h
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun ρ hρ => (zeroRegion_finite σ T).mem_toFinset.mpr (hS ρ hρ)
    · intros
      positivity
  · intro h
    exact h Z fun ρ hρ => (zeroRegion_finite σ T).mem_toFinset.mp hρ

end Ingham

#print axioms Ingham.zeroRegion_finite
#print axioms Ingham.multiplicity_spec
#print axioms Ingham.zeroCount_le_iff
