import TailBlock
open Real Finset Filter
noncomputable section
namespace PrimeTail

def prefixIndices (X : ℝ) : Finset ℕ :=
  (range (⌊X⌋₊+1)).filter (fun n => (primeAt n:ℝ) ≤ X)

def squareSum (X : ℝ) : ℝ := ∑ n ∈ prefixIndices X, gap n^2

theorem prefix_mem {X : ℝ} {n : ℕ} : n∈prefixIndices X ↔ (primeAt n:ℝ) ≤ X := by
  simp only [prefixIndices,mem_filter,mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le
    (((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n).trans (Nat.le_floor h)),h⟩⟩

theorem squareSum_mono : Monotone squareSum := fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
  (fun _ hn => prefix_mem.mpr ((prefix_mem.mp hn).trans h)) (fun _ _ _ => sq_nonneg _)

theorem squareSum_split (X : ℝ) : squareSum X ≤ squareSum (X/2)+blockMoment (X/2) := by
  unfold squareSum blockMoment
  rw [← sum_filter_add_sum_filter_not (prefixIndices X) (fun n => (primeAt n:ℝ) ≤ X/2)]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg (fun _ hn => prefix_mem.mpr (mem_filter.mp hn).2)
      (fun _ _ _ => sq_nonneg _)
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro n hn
    obtain ⟨h0,h1⟩ := mem_filter.mp hn
    exact mem_indices.mpr ⟨le_of_not_ge h1,by linarith [prefix_mem.mp h0],gap_nonneg _⟩

theorem squareSum_bound (I : RHPrimeGapInput) (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → squareSum X ≤ C+4.539*X*(log X)^3 := by
  let T := 10^18+exp (10^14)+2
  have hT : (10:ℝ)^18<T := by dsimp [T]; linarith [exp_pos ((10:ℝ)^14)]
  have hTL : 10^14≤log T := by
    rw [← log_exp ((10:ℝ)^14)]
    exact log_le_log (exp_pos _) (by dsimp [T]; linarith)
  refine ⟨squareSum (2*T),Finset.sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  intro X hX
  generalize hn : ⌊X⌋₊=n
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases H : X≤2*T
    · exact (squareSum_mono H).trans (le_add_of_nonneg_right (mul_nonneg
        (by positivity) (pow_nonneg (log_nonneg hX) _)))
    have h2 : T≤X/2 := by linarith
    have hx : 1≤X/2 := by linarith
    have hn' : ⌊X/2⌋₊ < n := by
      rw [← hn]
      apply (Nat.floor_lt (by linarith : 0≤X/2)).mpr
      linarith [Nat.lt_floor_add_one X]
    have hlow := ih _ hn' (X/2) hx rfl
    have hlog := log_le_log (by linarith : 0<T) h2
    have hhigh := block_bound I rh (hT.trans_le h2) (hTL.trans hlog)
    have h3 := (Odd.pow_le_pow (by decide : Odd 3)).mpr
      (log_le_log (by linarith : 0<X/2) (show X/2≤X by linarith))
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0≤4.539*X by positivity)
    nlinarith only [squareSum_split X,hlow,hhigh,h4]

theorem second_moment_limsup (I : RHPrimeGapInput) (rh : RiemannHypothesis) :
    limsup (fun X : ℝ => squareSum X / (X*(log X)^3)) atTop ≤ 4.5395 := by
  obtain ⟨C,hC,h⟩ := squareSum_bound I rh
  have he : ∀ᶠ X : ℝ in atTop, 0 ≤ squareSum X/(X*(log X)^3) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (mul_nonneg (by linarith) (pow_nonneg (log_nonneg hX) _))
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop he)
  filter_upwards [eventually_ge_atTop (max (exp 1) (2000*C))] with X hx
  have h1 := (le_max_left _ _).trans hx
  have h2 := (le_max_right _ _).trans hx
  have hX : 1≤X := (one_le_exp (by norm_num : (0:ℝ)≤1)).trans h1
  have hL : 1≤log X := by simpa using log_le_log (exp_pos _) h1
  have hc := h X hX
  have hcube : 1 ≤ (log X)^3 := one_le_pow₀ hL
  have hd : 0<X*(log X)^3 := by
    have : 0<log X := by linarith
    positivity
  apply (div_le_iff₀ hd).mpr
  nlinarith [mul_le_mul_of_nonneg_left hcube (show 0≤X by linarith)]

theorem second_moment_lt (I : RHPrimeGapInput) (rh : RiemannHypothesis) :
    limsup (fun X : ℝ => squareSum X / (X*(log X)^3)) atTop < 4.54 :=
  (second_moment_limsup I rh).trans_lt (by norm_num)

end PrimeTail
