import PrimeCounts

open QuadraticAlgebra
namespace KroneckerClass

private noncomputable def equivPrimeFibers {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (p : ℕ) [Fact p.Prime] :
    {I : Ideal S // Nat.card (S ⧸ I) = p} ≃ {I : Ideal R // Nat.card (R ⧸ I) = p} :=
  (primeIndexIdealsEquiv S p).symm.trans
    ((show (S →+* ZMod p) ≃ (R →+* ZMod p) from
      ⟨fun f ↦ f.comp e.toRingHom,fun f ↦ f.comp e.symm.toRingHom,
       fun f ↦ by ext x; simp,fun f ↦ by ext x; simp⟩).trans (primeIndexIdealsEquiv R p))

/-- Prime-index ideals in the full integral closure, including the prime two. -/
theorem fundamental_prime_index {Δ : ℤ} (hΔ : Int.IsFundamentalDiscr Δ)
    (p : ℕ) [Fact p.Prime] :
    let O := integralClosure ℤ (QuadraticAlgebra ℚ ((Δ/4 : ℤ):ℚ) ((Δ%4 : ℤ):ℚ))
    (Nat.card {I : Ideal O // Nat.card (O ⧸ I) = p} : ℤ) =
      (if p = 2 then ZMod.χ₈ (Δ : ZMod 8) else legendreSym p Δ) + 1 := by
  let a := Δ/4
  let b := Δ%4
  have hD : discr a b = Δ := discr_ediv_emod hΔ.emod_four_eq_zero_or_one
  let e := QuadraticAlgebra.Int.algEquivIntegralClosure (hD.symm ▸ hΔ)
  dsimp only
  rw [Nat.card_congr (equivPrimeFibers e.toRingEquiv p),primeIndex_count]
  split_ifs with hp
  · subst p; exact hD ▸ two_generator_roots a b
  · exact hD ▸ odd_generator_roots p hp a b
end KroneckerClass
