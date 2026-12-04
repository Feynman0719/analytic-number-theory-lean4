import MR3Distance

noncomputable section
set_option autoImplicit false
open Set Filter
namespace MR2016

/-- The closed dyadic sum in §3 Lemma 1, restricted to integer x and σ = 1. -/
def dyadicDirichlet (N : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc N (2*N), (f n : ℂ) / (n:ℂ)^(1+(t:ℂ)*Complex.I)

lemma one_min_zero (X T : ℝ) (hT : 0≤T) : minDistance X (fun _ => 1) 0 T = 0 := by
  have hz : primeDistance X (fun _ => 1) (0+0) = 0 := by simp [primeDistance]
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨0,⟨by linarith, hT⟩,hz⟩
  · rintro _ ⟨v,_,rfl⟩
    exact primeDistance_nonneg _ _ _ (by simp)

lemma dyadic_one_lower (N : ℕ) (hN : 1≤N) : 1/2 ≤ ‖dyadicDirichlet N (fun _ => 1) 0‖ := by
  have e : dyadicDirichlet N (fun _ => 1) 0 = ((∑ n ∈ Finset.Icc N (2*N), (n:ℝ)⁻¹):ℝ) := by
    simp [dyadicDirichlet]
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (by intros; positivity))]
  have hp : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  calc
    (1/2:ℝ) = (N:ℝ)*(2*(N:ℝ))⁻¹ := by field_simp
    _ ≤ ((Finset.Icc N (2*N)).card:ℝ)*(2*(N:ℝ))⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (by rw [Nat.card_Icc]; omega : N≤(Finset.Icc N (2*N)).card)
    _ = ∑ _n ∈ Finset.Icc N (2*N), (2*(N:ℝ))⁻¹ := by simp
    _ ≤ _ := Finset.sum_le_sum fun n hn => by
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
      apply inv_anti₀ (hp.trans_le (by exact_mod_cast hl))
      exact_mod_cast hu

/-- A necessary consequence of the printed uniform bound, already at σ = 1. -/
def printedLemmaOneAtOne : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℝ,
    f 1 = 1 → (∀ a b, Nat.Coprime a b → f (a*b)=f a*f b) → (∀ n, |f n|≤1) →
    ∀ t T : ℝ, 1≤T →
    ‖dyadicDirichlet N f t‖ ≤ C*(minDistance N f t T*Real.exp (-minDistance N f t T)
      + 1/T + Real.log (Real.log N)/Real.log N)

/-- The unqualified printed assertion fails for the constant multiplicative function. -/
theorem not_printed_lemma_one : ¬ printedLemmaOneAtOne := by
  rintro ⟨C,_,H⟩
  have nTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n : ℕ => C*(1/(n:ℝ)+Real.log (Real.log n)/Real.log n)) atTop (nhds 0) := by
    have u := tendsto_inv_atTop_zero.comp nTop
    have v := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (Real.tendsto_log_atTop.comp nTop)
    simpa [one_div,Function.comp_def] using (u.add v).const_mul C
  have s := small.eventually_lt_const (by norm_num : (0:ℝ)<1/2)
  obtain ⟨N,h,hs,hN⟩ := (H.and (s.and (eventually_ge_atTop (1:ℕ)))).exists
  have hN' : 1≤(N:ℝ) := by exact_mod_cast hN
  have b := h (fun _ => 1) rfl (by simp) (by simp) 0 N hN'
  rw [one_min_zero _ _ (by positivity)] at b
  simp only [zero_mul,zero_add] at b
  linarith [dyadic_one_lower N hN]

end MR2016
