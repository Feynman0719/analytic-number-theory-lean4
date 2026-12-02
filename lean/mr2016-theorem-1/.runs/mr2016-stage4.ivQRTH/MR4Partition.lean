import MR4RegularMain
import MR4BlockGrowth

noncomputable section
set_option autoImplicit false
open Finset Set Complex MeasureTheory
namespace MR2016

def regularSet (η j p q h : ℝ) (f : ℕ → ℝ) : Set ℝ :=
  {t | ∀ v ∈ binSet p q h, ‖binPoly p q h f v t‖ ≤ Real.exp (-(mrAlpha η j)*((v:ℝ)/h))}

lemma measurable_regular (η j p q h : ℝ) (hq : 0 ≤ q) (f : ℕ → ℝ) : MeasurableSet (regularSet η j p q h f) := by
  change MeasurableSet {t : ℝ | ∀ v : ℕ, ∀ _ : v ∈ binSet p q h, _}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ => measurableSet_le (bin_cont p q h hq f v).norm.measurable measurable_const

lemma not_regular {η j p q h t : ℝ} {f : ℕ → ℝ} (bad : t ∉ regularSet η j p q h f) :
    ∃ v ∈ binSet p q h, Real.exp (-(mrAlpha η j)*((v:ℝ)/h)) ≤ ‖binPoly p q h f v t‖ := by
  change ¬ ∀ v ∈ binSet p q h, _ at bad
  push Not at bad
  obtain ⟨v,hv,strict⟩ := bad
  exact ⟨v,hv,strict.le⟩

def frequencyClass (good : ℕ → Set ℝ) (J i : ℕ) : Set ℝ :=
  if i=0 then (good J)ᶜ else if i=1 then good 1 else good i ∩ (good (i-1))ᶜ

lemma frequency_cover (good : ℕ → Set ℝ) {J : ℕ} (jl : 1 ≤ J) (t : ℝ) :
    ∃ i ∈ Finset.range (J+1), t∈frequencyClass good J i := by
  classical
  by_cases last : t∈good J
  · let p := fun i : ℕ => 1 ≤ i ∧ t∈good i
    have existsGood : ∃ i, p i := ⟨J,jl,last⟩
    let i := Nat.find existsGood
    have prop : p i := Nat.find_spec existsGood
    have leJ : i ≤ J := Nat.find_min' existsGood ⟨jl,last⟩
    refine ⟨i,Finset.mem_range.mpr (by omega),?_⟩
    have nz : i≠0 := by have := prop.1; omega
    by_cases one : i=1
    · simpa [frequencyClass,nz,one] using prop.2
    · have prior : ¬p (i-1) := Nat.find_min existsGood (by have := prop.1; change i-1 < i; omega)
      have no : t∉good (i-1) := fun h => prior ⟨by have := prop.1; omega,h⟩
      simpa [frequencyClass,nz,one] using (show t∈good i∩(good (i-1))ᶜ from ⟨prop.2,no⟩)
  · exact ⟨0,Finset.mem_range.mpr (by omega),by simpa [frequencyClass] using last⟩

def otherBlocks (B : List (ℝ × ℝ)) (r : ℝ × ℝ) := B.filter (fun s => decide (s≠r))

lemma reindex_main (X t : ℝ) (B : List (ℝ × ℝ)) (r : ℝ × ℝ) (hr : r∈B) (f : ℕ → ℝ) :
    mainPoly X t B f=mainPoly X t (r::otherBlocks B r) f := by
  have h (n : ℕ) : meetsBlocks B n = meetsBlocks (r::otherBlocks B r) n := by
    apply Bool.eq_iff_iff.mpr
    simp only [meetsBlocks,List.all_eq_true,List.mem_cons,List.mem_filter,otherBlocks,decide_eq_true_eq]
    constructor
    · intro all s hs
      rcases hs with h | ⟨hs,_⟩
      · exact all _ (h ▸ hr)
      · exact all _ hs
    · intro all s hs
      by_cases eq : s=r
      · exact all _ (.inl eq)
      · exact all _ (.inr ⟨hs,eq⟩)
  have eq : sift B f=sift (r::otherBlocks B r) f := by funext n; simp only [sift,h]
  unfold mainPoly; rw [eq]

lemma mem_paperBlocks {J : ℕ} {P Q : ℕ → ℝ} {r : ℝ × ℝ} :
    r∈paperBlocks J P Q ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧ (P j,Q j)=r := by
  simp only [paperBlocks,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,eq⟩; exact ⟨i+1,by omega,by omega,eq⟩
  · rintro ⟨j,jl,ju,eq⟩; exact ⟨j-1,by omega,by rwa [Nat.sub_add_cancel jl]⟩

lemma sum_inverse_sq (J : ℕ) : (∑ i ∈ Finset.Icc 1 J, 1/(i:ℝ)^2) ≤ 2 := by
  have tail := block_divisor_tail ∅ (by simp) (Finset.Icc 1 J) 1 one_pos (fun n hn => by exact_mod_cast (Finset.mem_Icc.mp hn).1)
  simpa [blockDivisors] using tail
end MR2016
