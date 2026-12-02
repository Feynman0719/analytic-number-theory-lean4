import MR5LongWindow

noncomputable section
set_option autoImplicit false
open Finset Filter
namespace MR2016

private lemma centerMask (f : ℕ → ℝ) (h : PositiveMultiplicative f) (P Q : ℝ) :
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

private lemma centerCons (r : ℝ × ℝ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (n : ℕ) :
    sift (r::B) f n=sift B f n-sift B (countedTwist f r.1 r.2 0) n := by
  have eq : meetsBlocks (r::B) n = (decide (0<primeCountIn r.1 r.2 n) && meetsBlocks B n) := rfl
  unfold sift
  rw [eq]
  cases b : meetsBlocks B n <;> by_cases z : primeCountIn r.1 r.2 n=0 <;>
    simp [z,Nat.pos_iff_ne_zero,countedTwist]



theorem masked_window_center : ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (B : List (ℝ × ℝ)) (f : ℕ → ℝ), PositiveMultiplicative f → ∃ A : ℝ, ∀ x y : ℝ, X≤x → x≤y → y≤4*X →
    |intervalSum (sift B f) x y-(y-x)*A| ≤ 2^B.length*C*X*(Real.log X)^(-(19/100):ℝ) := by
  obtain ⟨C,cp,E⟩ := real_window_center
  refine ⟨C,cp,?_⟩
  filter_upwards [E] with X H
  intro B
  induction B with
  | nil =>
    intro f hf
    obtain ⟨A,hA⟩ := H f hf
    refine ⟨A,?_⟩
    have nil : sift [] f=f := by funext n; simp [sift,meetsBlocks]
    simpa only [nil,List.length_nil,pow_zero,one_mul] using hA
  | cons r B ih =>
    intro f hf
    obtain ⟨a,ha⟩ := ih f hf
    obtain ⟨b,hb⟩ := ih _ (centerMask f hf r.1 r.2)
    refine ⟨a-b,?_⟩
    intro x y xx xy yu
    have h := abs_sub (intervalSum (sift B f) x y-(y-x)*a)
      (intervalSum (sift B (countedTwist f r.1 r.2 0)) x y-(y-x)*b)
    have id : intervalSum (sift (r::B) f) x y =
        intervalSum (sift B f) x y-intervalSum (sift B (countedTwist f r.1 r.2 0)) x y := by
      simp only [intervalSum,centerCons,Finset.sum_sub_distrib]
    rw [id,show _-_-(y-x)*(a-b)=(intervalSum (sift B f) x y-(y-x)*a)-(intervalSum (sift B (countedTwist f r.1 r.2 0)) x y-(y-x)*b) by ring,List.length_cons,pow_succ]
    linarith [ha x y xx xy yu,hb x y xx xy yu]
end MR2016
