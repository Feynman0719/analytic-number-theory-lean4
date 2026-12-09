import PrimeErrorPolar
open Complex Filter DirichletCharacter QuadTwistFinal
open scoped Topology
namespace OneSided
noncomputable section

theorem LFunction_ne_zero_of_primeRemainder_le {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {β : ℝ} (hβ : 1/2 < β)
    (hbound : ∀ d : Nat.Primes, 2 < d.val → (d.val : ZMod q) = a →
      ∀ᶠ x : ℝ in atTop, primeRemainder d q x ≤ x^(β-1))
    (ψ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : ρ ≠ 1) (hσ : β < ρ.re) :
    ψ.LFunction ρ ≠ 0 := by
  classical
  obtain ⟨d,hd,ha',hbox⟩ := QuadTwistPrimeExist.exists_prime_quadTwist_ne_zero q a ha
    |ρ.im| β (abs_nonneg _) hβ
  have hc := (ZMod.isUnit_iff_coprime d.val q).mp (ha' ▸ ha)
  have hp := isPolar_primeRemainder d q hd hc
  have htw (χ : DirichletCharacter ℂ q) {z : ℂ} (hs : β ≤ z.re) (hi : |z.im| ≤ |ρ.im|) :
      zeroOrder (quadTwist χ d.val) z = 0 := by
    apply (order_zero_iff ..).mpr
    by_cases hz : z=1
    · exact hz ▸ entireL_ne_one_point _
    · exact (entireL_ne_iff _ hz).mpr (hbox χ z hs hi)
  have num {z : ℂ} (hs : β ≤ z.re) (hi : |z.im|≤|ρ.im|) :
      residueNumerator d q z = ((∑ χ : DirichletCharacter ℂ q, zeroOrder χ z : ℕ):ℂ) := by
    unfold residueNumerator
    simp [htw _ hs hi]
  have hr (x : ℝ) (hx : β<x) : 0 ≤ (primeResidue d q x).re := by
    have H := num (z := (x:ℂ)) hx.le (by simp)
    rw [primeResidue,H]
    by_cases hl : x<1
    · have eq (n : ℕ) : ((n:ℂ)/((q.totient:ℂ)*(x:ℂ)*(1-(x:ℂ)))).re =
          (n:ℝ)/((q.totient:ℝ)*x*(1-x)) := by norm_cast
      rw [eq]
      have : 0 < x := by linarith
      exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) this.le) (sub_nonneg.mpr hl.le))
    · have H0 (χ : DirichletCharacter ℂ q) : zeroOrder χ x = 0 := by
        apply (order_zero_iff ..).mpr
        by_cases he : (x:ℂ)=1
        · exact he ▸ entireL_ne_one_point _
        · exact (entireL_ne_iff _ he).mpr (χ.LFunction_ne_zero_of_one_le_re (.inr he) (le_of_not_gt hl))
      simp [H0]
  have H := hp.landau (by linarith : 0<β) (by
    filter_upwards [Real.tendsto_exp_atTop.eventually (hbound d hd ha')] with v hv
    simpa [Real.exp_mul,mul_comm] using hv) hr hσ
  rw [primeResidue,num hσ.le le_rfl] at H
  have nz : (q.totient:ℂ)*(ρ:ℂ)*(1-ρ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne') ?_)
      (sub_ne_zero.mpr hρ.symm)
    intro e; rw [e,zero_re] at hσ; linarith
  have hsum : (∑ χ : DirichletCharacter ℂ q, zeroOrder χ ρ) = 0 := by
    exact_mod_cast (div_eq_zero_iff.mp H).resolve_right nz
  have hψ := Finset.single_le_sum (f := fun χ : DirichletCharacter ℂ q ↦ zeroOrder χ ρ)
    (fun χ _ ↦ Nat.zero_le _) (Finset.mem_univ ψ)
  rw [hsum] at hψ
  exact (entireL_ne_iff ψ hρ).mp ((order_zero_iff ψ ρ).mp (Nat.eq_zero_of_le_zero hψ))
end
end OneSided

#print axioms OneSided.integrableExp_of_taylor
#print axioms OneSided.measure_landau
#print axioms OneSided.IsPolar.landau
#print axioms OneSided.transform_far
#print axioms OneSided.isPolar_primeRemainder
#print axioms OneSided.LFunction_ne_zero_of_primeRemainder_le
