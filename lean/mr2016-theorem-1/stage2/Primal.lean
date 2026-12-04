import Applications

noncomputable section
set_option autoImplicit false
open Complex
open scoped ComplexConjugate
namespace MR2016

def primePoly (P : Finset ℕ) (z : ℕ → ℂ) (t : ℝ) := ∑ p ∈ P, z p * phase t p
/-- Primal prime-supported Halász estimate. For primes in a dyadic block, the
inverse weight is bounded by a constant divided by the logarithm of its scale. -/
theorem prime_halasz : ∃ a C : ℝ, 0<a ∧ a≤1/8 ∧ 0<C ∧
    ∀ (U b : ℝ), 1≤U → 0≤b → ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
    ∀ (S : Finset ℝ), (∀ t ∈ S, ∀ v ∈ S, |t-v|≤U/2) →
    (∀ t ∈ S, ∀ v ∈ S, t≠v → 1≤|t-v|) → ∀ z : ℕ → ℂ,
    ∑ t ∈ S, ‖primePoly P z t‖^2 ≤
      (∑ p ∈ P, ‖z p‖^2/(Real.log p*Real.exp (-(b-Real.log p)^2/4)))*
        (poleSize b*rowConst+S.card*vkError a C U b) := by
  obtain ⟨a,C,ha,h8,hC,H⟩ := prime_halasz_dual
  refine ⟨a,C,ha,h8,hC,?_⟩
  intro U b hU hb P hp S diam sep z
  let c := fun t => conj (primePoly P z t)
  let w := fun p : ℕ => Real.log p*Real.exp (-(b-Real.log p)^2/4)
  let V := ∑ t ∈ S, ‖primePoly P z t‖^2
  let A := ∑ p ∈ P, ‖z p‖^2/w p
  let R := poleSize b*rowConst+S.card*vkError a C U b
  have hpos (p : ℕ) (h : p ∈ P) : 0<w p :=
    mul_pos (Real.log_pos (by exact_mod_cast (hp p h).one_lt)) (Real.exp_pos _)
  have eqn : (V : ℂ) = ∑ p ∈ P, z p*dual S c p := by
    calc
      _ = ∑ t ∈ S, c t*primePoly P z t := by
        simp only [V,c,Complex.ofReal_sum,Complex.ofReal_pow]
        apply Finset.sum_congr rfl
        intro t _
        rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
      _ = _ := by
        simp only [primePoly,dual,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => by ring
  have V0 : 0≤V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : V ≤ ∑ p ∈ P, ‖z p‖*‖dual S c p‖ := by
    simpa only [←eqn,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg V0] using
      norm_sum_le P (fun p => z p*dual S c p)
  let f := fun p => ‖z p‖/Real.sqrt (w p)
  let g := fun p => Real.sqrt (w p)*‖dual S c p‖
  have hpq (p : ℕ) (h : p ∈ P) : ‖z p‖*‖dual S c p‖=f p*g p := by
    dsimp [f,g]; field_simp [(Real.sqrt_pos.mpr (hpos p h)).ne']
  have hf (p : ℕ) (h : p ∈ P) : (f p)^2=‖z p‖^2/w p := by
    rw [show (f p)^2= _ from div_pow _ _ _,Real.sq_sqrt (hpos p h).le]
  have hg (p : ℕ) (h : p ∈ P) : (g p)^2=w p*‖dual S c p‖^2 := by
    rw [show (g p)^2= _ from mul_pow _ _ _,Real.sq_sqrt (hpos p h).le]
  rw [Finset.sum_congr rfl hpq] at h1
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq P f g
  rw [Finset.sum_congr rfl hf,Finset.sum_congr rfl hg] at h2
  have h3 := H U b hU hb P hp S diam sep c
  change _ ≤ (∑ t ∈ S, ‖c t‖^2)*R at h3
  simp only [c,Complex.norm_conj] at h3
  have A0 : 0 ≤ A := Finset.sum_nonneg fun p h => div_nonneg (sq_nonneg _) (hpos p h).le
  have h4 : V^2≤A*(V*R) := (sq_le_sq' (by linarith) h1).trans (h2.trans (mul_le_mul_of_nonneg_left h3 A0))
  change V ≤ A*R
  by_cases hz : V=0
  · have hR : 0≤R := by
      have hE : 0≤vkError a C U b := by
        have hD := one_le_vkDen (by linarith : 0≤U)
        have hl := Real.log_nonneg (by linarith : 1≤U+2)
        have hm : 0 ≤ mass := tsum_nonneg fun _ => norm_nonneg _
        dsimp [vkError,stripBound]; positivity
      dsimp [R,poleSize,rowConst]; positivity
    rw [hz]; exact mul_nonneg A0 hR
  · by_contra! h
    nlinarith [mul_pos (lt_of_le_of_ne V0 (Ne.symm hz)) (sub_pos.mpr h)]

end MR2016
