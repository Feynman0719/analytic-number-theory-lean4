import MR3Saving

noncomputable section
set_option autoImplicit false
open Filter Set MeasureTheory
namespace MR2016

def RealMultiplicative (f : ℕ → ℝ) : Prop :=
  f 1=1 ∧ ∀ a b, Nat.Coprime a b → f (a*b)=f a*f b

def primeCountIn (P Q : ℝ) (n : ℕ) :=
  (n.primeFactors.filter (fun p : ℕ => P≤(p:ℝ) ∧ (p:ℝ)≤Q)).card

def countedTwist (f : ℕ → ℝ) (P Q z : ℝ) (n : ℕ) : ℝ := f n * z ^ primeCountIn P Q n

lemma countedTwist_multiplicative {f : ℕ → ℝ} (hf : RealMultiplicative f) (P Q z : ℝ) :
    RealMultiplicative (countedTwist f P Q z) := by
  constructor
  · simp [countedTwist,primeCountIn,hf.1]
  · intro a b h
    have e : primeCountIn P Q (a*b)=primeCountIn P Q a+primeCountIn P Q b := by
      simp only [primeCountIn,h.primeFactors_mul,Finset.filter_union]
      exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h.disjoint_primeFactors)
    rw [countedTwist,countedTwist,countedTwist,e,pow_add,hf.2 a b h]; ring

lemma countedTwist_bounded {f : ℕ → ℝ} (hf : ∀ n, |f n|≤1) (P Q : ℝ) {z : ℝ}
    (hz : z∈Icc (0:ℝ) 1) (n : ℕ) : |countedTwist f P Q z n|≤1 := by
  rw [countedTwist,abs_mul,abs_pow,abs_of_nonneg hz.1]
  simpa using mul_le_mul (hf n) (pow_le_one₀ hz.1 hz.2 (n := primeCountIn P Q n)) (pow_nonneg hz.1 _) zero_le_one

/-- The real-x version of the closed interval in MR §3. -/
def dyadicSet (X : ℝ) := Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊

def dyadicF (X t : ℝ) (f : ℕ → ℝ) : ℂ :=
  ∑ n ∈ dyadicSet X, (f n:ℂ)/(n:ℂ)^(1+(t:ℂ)*Complex.I)

/-- Corrected §3 Lemma 1 at σ=1, with a uniform implicit constant. -/
def correctedLemmaOne : Prop := ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ f : ℕ → ℝ,
  RealMultiplicative f → (∀ n, |f n|≤1) → ∀ t T : ℝ, 1≤T →
  ‖dyadicF X t f‖ ≤ C*halaszFactor (Real.log X) (minDistance X f t T) T

def weightedR (X P Q t : ℝ) (f : ℕ → ℝ) : ℂ :=
  ∑ n ∈ dyadicSet X, ((f n:ℂ)/(n:ℂ)^(1+(t:ℂ)*Complex.I)) / ((primeCountIn P Q n:ℂ)+1)

private lemma twist_continuous (X P Q t : ℝ) (f : ℕ → ℝ) :
    Continuous (fun z => dyadicF X t (countedTwist f P Q z)) := by
  unfold dyadicF countedTwist
  push_cast
  fun_prop

/-- The reciprocal weight in Lemma 3 is exactly the integral of a multiplicative weight. -/
theorem weighted_integral (X P Q t : ℝ) (f : ℕ → ℝ) :
    weightedR X P Q t f = ∫ z in (0:ℝ)..1, dyadicF X t (countedTwist f P Q z) := by
  unfold weightedR dyadicF
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    let k := primeCountIn P Q n
    let a := (f n:ℂ)/(n:ℂ)^(1+(t:ℂ)*Complex.I)
    have eq (z : ℝ) : (countedTwist f P Q z n:ℂ)/(n:ℂ)^(1+(t:ℂ)*Complex.I) = a*((z^k:ℝ):ℂ) := by
      simp only [countedTwist,Complex.ofReal_mul,a,k]; ring
    simp_rw [eq]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,integral_pow]
    simp [k,a,div_eq_mul_inv]
  · intro n _
    apply Continuous.intervalIntegrable
    unfold countedTwist
    push_cast
    fun_prop

/-- An actual bounded multiplicative function attaining an upper bound for the R polynomial. -/
theorem weighted_reduction (X P Q t : ℝ) (f : ℕ → ℝ) (hm : RealMultiplicative f) (hf : ∀ n, |f n|≤1) :
    ∃ g : ℕ → ℝ, RealMultiplicative g ∧ (∀ n, |g n|≤1) ∧ ‖weightedR X P Q t f‖ ≤ ‖dyadicF X t g‖ := by
  let F := fun z => dyadicF X t (countedTwist f P Q z)
  obtain ⟨z,hz,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num))
    (twist_continuous X P Q t f).norm.continuousOn
  refine ⟨_,countedTwist_multiplicative hm P Q z,countedTwist_bounded hf P Q hz,?_⟩
  rw [weighted_integral]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (a := 0) (b := 1) (C := ‖F z‖)
    fun w hw => hh (by rw [uIoc_of_le zero_le_one] at hw; exact ⟨hw.1.le,hw.2⟩)
  simpa [F] using b

end MR2016
