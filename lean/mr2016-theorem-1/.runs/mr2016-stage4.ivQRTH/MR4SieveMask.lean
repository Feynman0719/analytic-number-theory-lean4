import MR4MixedMean

noncomputable section
set_option autoImplicit false
open Finset Complex Filter MeasureTheory
namespace MR2016

/-- Impose the prime-divisor requirements only; the Dirichlet polynomial supplies its own dyadic endpoints. -/
def meetsBlocks (B : List (ℝ × ℝ)) (n : ℕ) : Bool :=
  B.all (fun r => decide (0<primeCountIn r.1 r.2 n))

def sift (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (n : ℕ) := if meetsBlocks B n then f n else 0

def mainPoly (X t : ℝ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ) := dyadicF X t (sift B f)

def cofactorPoly (x P Q t : ℝ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ) := weightedR x P Q t (sift B f)

def PositiveMultiplicative (f : ℕ → ℝ) : Prop :=
  f 1=1 ∧ (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m*n)=f m*f n) ∧ ∀ n : ℕ, 0<n → |f n|≤1

private lemma zeroMask (f : ℕ → ℝ) (h : PositiveMultiplicative f) (P Q : ℝ) :
    PositiveMultiplicative (countedTwist f P Q 0) := by
  constructor
  · simp [countedTwist,primeCountIn,h.1]
  constructor
  · intro a b ap bp ab
    have eq : primeCountIn P Q (a*b) = primeCountIn P Q a+primeCountIn P Q b := by
      simp only [primeCountIn,ab.primeFactors_mul,Finset.filter_union]
      exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter ab.disjoint_primeFactors)
    simp only [countedTwist,eq,pow_add,h.2.1 _ _ ap bp ab]; ring
  · intro n hn
    by_cases z : primeCountIn P Q n=0
    · simpa [countedTwist,z] using h.2.2 n hn
    · simp [countedTwist,zero_pow z]

private lemma sift_cons (r : ℝ × ℝ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (n : ℕ) :
    sift (r::B) f n=sift B f n-sift B (countedTwist f r.1 r.2 0) n := by
  have eq : meetsBlocks (r::B) n = (decide (0<primeCountIn r.1 r.2 n) && meetsBlocks B n) := rfl
  unfold sift
  rw [eq]
  cases b : meetsBlocks B n <;> by_cases z : primeCountIn r.1 r.2 n=0 <;>
    simp [z,Nat.pos_iff_ne_zero,countedTwist]

private lemma weighted_sub (x P Q t : ℝ) (f g : ℕ → ℝ) :
    weightedR x P Q t (fun n => f n-g n) = weightedR x P Q t f-weightedR x P Q t g := by
  simp only [weightedR,Complex.ofReal_sub,sub_div,Finset.sum_sub_distrib]

/-- Lemma 3 applied to the actual §8.3 cofactor, including all the sieve conditions. -/
theorem masked_weighted_saving (A : ℝ) : ∃ C : ℝ, 0<C ∧ ∀ (B : List (ℝ × ℝ)) (x P Q t : ℝ),
    2≤x → (Real.log x)^((1:ℝ)/16)≤t → t≤x^A → ∀ f : ℕ → ℝ, PositiveMultiplicative f →
    ‖cofactorPoly x P Q t B f‖ ≤ 2^B.length*C*(Real.log x)^(-(1/16):ℝ) := by
  obtain ⟨C,cp,h⟩ := weighted_saving A
  refine ⟨C,cp,?_⟩
  intro B x P Q t hx tl tu
  induction B with
  | nil =>
    intro f hf
    have eq : sift [] f=f := by funext n; simp [sift,meetsBlocks]
    simpa [cofactorPoly,eq] using h x hx P Q t tl tu f hf.1 hf.2.1 hf.2.2
  | cons r B ih =>
    intro f hf
    have eq : cofactorPoly x P Q t (r::B) f=cofactorPoly x P Q t B f -
        cofactorPoly x P Q t B (countedTwist f r.1 r.2 0) := by
      unfold cofactorPoly; rw [show sift (r::B) f=(fun n => sift B f n-sift B (countedTwist f r.1 r.2 0) n) from funext (sift_cons r B f),weighted_sub]
    rw [eq]
    apply (norm_sub_le ..).trans
    apply (add_le_add (ih f hf) (ih _ (zeroMask f hf ..))).trans_eq
    simp only [List.length_cons,pow_succ]; ring

theorem main_pointwise (A : ℝ) : ∃ C : ℝ, 0<C ∧ ∀ (B : List (ℝ × ℝ)) (X t : ℝ),
    2≤X → (Real.log X)^((1:ℝ)/16)≤t → t≤X^A → ∀ f : ℕ → ℝ, PositiveMultiplicative f →
    ‖mainPoly X t B f‖ ≤ 2^B.length*C*(Real.log X)^(-(1/16):ℝ) := by
  obtain ⟨C,cp,h⟩ := masked_weighted_saving A
  refine ⟨C,cp,?_⟩
  intro B X t hx hl hu f hf
  have s := h B X 2 1 t hx hl hu f hf
  have zero (n : ℕ) : primeCountIn 2 1 n=0 := by
    unfold primeCountIn; simp only [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro p _ hp; linarith [hp.1,hp.2]
  simpa [cofactorPoly,mainPoly,weightedR,dyadicF,zero] using s

lemma sift_bounded (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (hf : PositiveMultiplicative f) {n : ℕ} (hn : 0<n) :
    |sift B f n|≤1 := by
  unfold sift; split_ifs <;> simp [hf.2.2 n hn]

def cofactorCoeff (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (P Q : ℝ) (m : ℕ) : ℂ :=
  (sift B f m:ℂ)/((primeCountIn P Q m:ℂ)+1)

lemma cofactor_eq (x P Q t : ℝ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ) :
    cofactorPoly x P Q t B f=dirBlock (dyadicNaturals x) (cofactorCoeff B f P Q) t := by
  unfold cofactorPoly weightedR dirBlock dyadicNaturals dyadicSet
  apply Finset.sum_congr rfl; intro m _; unfold cofactorCoeff; ring

lemma cofactor_bounded (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (hf : PositiveMultiplicative f) (P Q : ℝ) {m : ℕ} (hm : 0 < m) :
    ‖cofactorCoeff B f P Q m‖≤1 := by
  have den : ‖(primeCountIn P Q m:ℂ)+1‖=(primeCountIn P Q m:ℝ)+1 := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [cofactorCoeff,norm_div,den,Complex.norm_real,Real.norm_eq_abs,div_le_one (by positivity)]
  linarith [sift_bounded B f hf hm,show 0≤(primeCountIn P Q m:ℝ) by positivity]
end MR2016
