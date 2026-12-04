import MRApplications
import MRMinorant

noncomputable section
set_option autoImplicit false
open Filter
namespace MR2016

/-- The quantitative real-coefficient distance estimate with its ordinary prime
reciprocal mass left explicit. No hypothesis on either twisted prime sum. -/
theorem section_three_distance : ∃ K : ℝ, 0<K ∧ ∀ A : ℝ, 0≤A → ∀ᶠ X : ℝ in atTop,
    ∀ α : ℝ, 1≤|α| → |α|≤X^A → ∀ f : ℕ → ℝ,
      let L := Real.log X
      let lo := L^((49:ℝ)/64)
      let P := primes (cutoff L) lo L
      (∀ p ∈ P, |f p|≤1) →
      (19/64:ℝ)*(∑ p ∈ P, (p:ℝ)⁻¹)-(21/64:ℝ)*(K/lo) ≤
        ∑ p ∈ P, (p:ℝ)⁻¹*(1-f p*Real.cos (α*Real.log p)) := by
  obtain ⟨K,hK,est⟩ := section_three
  refine ⟨K,hK,?_⟩
  intro A hA
  filter_upwards [est A hA] with X hx
  intro α hl hh f
  dsimp only
  intro hf
  let L := Real.log X
  let lo := L^((49:ℝ)/64)
  let P := primes (cutoff L) lo L
  have h := distance_block P f (fun p => α*Real.log p) hf
  have e (k : ℝ) : (∑ p ∈ P, (p:ℝ)⁻¹*Real.cos (k*(α*Real.log p))) = harmonic lo L (k*α) := by
    simp only [harmonic,div_eq_inv_mul,mul_assoc,P]
  rw [e 2,e 4] at h
  obtain ⟨h2,h4⟩ := hx α hl hh
  change |harmonic lo L (2*α)|≤K/lo at h2
  change |harmonic lo L (4*α)|≤K/lo at h4
  apply le_trans _ h
  linarith [(abs_le.mp h2).2,(abs_le.mp h4).1]

end MR2016
