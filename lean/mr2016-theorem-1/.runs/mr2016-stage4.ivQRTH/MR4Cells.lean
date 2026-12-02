import MR4SieveMask

noncomputable section
set_option autoImplicit false
open Finset Complex Set MeasureTheory
namespace MR2016

private lemma cofactor_cont (x P Q : ℝ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (hx : 0<x) :
    Continuous (fun t => cofactorPoly x P Q t B f) := by
  simp_rw [cofactor_eq]
  exact dirBlock_continuous _ _ (fun n h => Nat.cast_pos.mp (hx.trans_le ((mem_dyadic _ hx.le n).mp h).1))

/-- The integral on one of the cells in (25). The preceding and current prime sums
are allowed to have different coefficients and can be restricted to fine subintervals. -/
theorem section_eight_two_cell : ∃ C : ℝ, 0<C ∧ ∀ (X Y Z T V W P Q : ℝ) (k : ℕ),
    0<X → 1≤Y → 0<Z → 0≤T → 0<V → 0≤W → Z≤Y^k → Y^k≤Y*Z →
    ∀ (A D : Finset ℕ) (c d : ℕ → ℂ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ),
    (∀ p ∈ A, p.Prime ∧ Y≤(p:ℝ) ∧ (p:ℝ)≤2*Y) → (∀ p ∈ A, ‖c p‖≤1) →
    (∀ p ∈ D, 0<p) → PositiveMultiplicative f →
    ∀ U : Set ℝ, MeasurableSet U → U ⊆ Set.Ioc (-T) T →
    (∀ t ∈ U, V≤‖dirBlock A c t‖ ∧ ‖dirBlock D d t‖≤W) →
    (∫ t in U, ‖dirBlock D d t*cofactorPoly (X/Z) P Q t B f‖^2) ≤
      (W/V^k)^2 * (C*(T/X+(2:ℝ)^k*Y)*(k.factorial:ℝ)^2) := by
  obtain ⟨C,cp,mean⟩ := mixed_mean_block
  refine ⟨C,cp,?_⟩
  intro X Y Z T V W P Q k xp y1 zp tp vp wp kl ku A D c d B f ha hc hd hf U mu sub bounds
  let x := X/Z
  have xx : 0<x := div_pos xp zp
  let R := fun t => cofactorPoly x P Q t B f
  have rc : Continuous R := cofactor_cont x P Q B f xx
  have lc := dirBlock_continuous D d hd
  have ac := dirBlock_continuous A c (fun p h => (ha p h).1.pos)
  let g := fun (t:ℝ) => ‖dirBlock A c t^k*R t‖^2
  have gc : Continuous g := ((ac.pow k).mul rc).norm.pow 2
  have fc := (lc.mul rc).norm.pow 2
  have ori : -T≤T := by linarith
  have gi := gc.integrableOn_Icc (μ := volume) (a := -T) (b := T) |>.mono_set Set.Ioc_subset_Icc_self
  have fi := fc.integrableOn_Icc (μ := volume) (a := -T) (b := T) |>.mono_set (Set.Subset.trans sub Set.Ioc_subset_Icc_self)
  have ineq (t : ℝ) (ht : t∈U) :
      ‖dirBlock D d t * R t‖^2 ≤ (W/V^k)^2*g t := by
    have power := pow_le_pow_left₀ vp.le (bounds t ht).1 k
    have fac : ‖dirBlock D d t‖ ≤ W/V^k*‖dirBlock A c t‖^k := calc
      _ ≤ W := (bounds t ht).2
      _ = W/V^k*V^k := (div_mul_cancel₀ _ (pow_pos vp k).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left power (by positivity)
    dsimp [g]
    simp only [norm_mul,norm_pow,←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right fac (norm_nonneg (R t))
  have restricted := setIntegral_mono_on fi ((gi.mono_set sub).const_mul ((W/V^k)^2)) mu ineq
  rw [integral_const_mul] at restricted
  apply restricted.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (setIntegral_mono_set gi (.of_forall fun t => sq_nonneg _) (.of_forall sub)).trans
  rw [←intervalIntegral.integral_of_le ori]
  dsimp [g,R,x]; simp_rw [cofactor_eq]
  exact mean X Y Z T k xp y1 zp tp kl ku A (dyadicNaturals (X/Z)) c (cofactorCoeff B f P Q) ha
    (fun m hm => by simpa only [mul_div_assoc] using (mem_dyadic _ xx.le m).mp hm) hc
    (fun m hm => cofactor_bounded B f hf P Q (Nat.cast_pos.mp (xx.trans_le ((mem_dyadic _ xx.le m).mp hm).1)))

end MR2016
