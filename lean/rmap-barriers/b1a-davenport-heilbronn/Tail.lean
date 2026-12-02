import DHModel
import Mathlib.NumberTheory.LSeries.SumCoeff
open Complex Real Set Filter MeasureTheory
open scoped BigOperators Topology Asymptotics
noncomputable section
namespace RMap
abbrev kMinus := slope (-1)
def tail (n : ℕ) : ℂ := if 30 < n then coeff kMinus n else 0
def partial5 (j : ZMod 5) : ℂ := if j = 1 ∨ j = 3 then 1 else if j = 2 then 1 + (kMinus:ℂ) else 0
lemma kBounds : -4 < kMinus ∧ kMinus < -3 := by
  have ha : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hb : Real.sqrt 5 < 9/4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 3/2 < phi ∧ phi < 13/8 := by unfold phi; constructor <;> linarith
  have hh := Real.sq_sqrt (show 0 ≤ 1+phi^2 by positivity)
  have hn := Real.sqrt_nonneg (1+phi^2)
  dsimp [kMinus,slope]
  constructor <;> nlinarith [mul_self_lt_mul_self (by linarith : 0 ≤ phi) hp.2,
    mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 3/2) hp.1]
lemma prefix_step (j : ZMod 5) : partial5 j + coeff kMinus (j+1) = partial5 (j+1) := by
  fin_cases j
  · change (0:ℂ)+1=1; ring
  · rfl
  · change (1+(kMinus:ℂ))+ -↑kMinus=1; ring
  · change (1:ℂ)+ -1=0; ring
  · change (0:ℂ)+0=0; ring
lemma tail_sum (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, tail j = if n ≤ 30 then 0 else partial5 n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1), ih]
    by_cases h : n+1 ≤ 30
    · simp [tail,h,show n ≤ 30 by omega,show ¬30<n+1 by omega]
    · by_cases hh : n = 30
      · subst n; change (0:ℂ) + 1 = 1; ring
      · simpa [tail,h,show ¬n≤30 by omega,show 30<n+1 by omega] using prefix_step (n:ZMod 5)
lemma prefix_norm (j : ZMod 5) : ‖partial5 j‖ ≤ 3 := by
  unfold partial5
  split <;> try norm_num
  split <;> try norm_num
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [kBounds.1],by linarith [kBounds.2]⟩
lemma tail_abel {s : ℂ} (hs : 1 < s.re) :
    LSeries tail s = s * ∫ x in Ioi (30:ℝ), partial5 (⌊x⌋₊ : ℕ) * (x:ℂ)^(-(s+1)) := by
  have hsum (n : ℕ) : ‖∑ j ∈ Finset.Icc 1 n, tail j‖ ≤ 3 := by
    rw [tail_sum]; split <;> simp [prefix_norm]
  have ht : LSeriesSummable tail s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m := 4) _ hs
    intro n _
    simp only [tail,coeff]
    repeat' split
    all_goals norm_num
    all_goals exact abs_le.mpr ⟨le_of_lt kBounds.1,by linarith [kBounds.2]⟩
  rw [LSeries_eq_mul_integral tail (r := 0) le_rfl (by linarith) ht
    (Asymptotics.IsBigO.of_bound 3 (Filter.Eventually.of_forall (fun n ↦ by simpa using hsum n)))]
  congr 1
  rw [← Set.inter_eq_right.mpr (show Ioi (30:ℝ) ⊆ Ioi 1 by intro x hx; exact lt_trans (by norm_num : (1:ℝ)<30) hx),
    ← MeasureTheory.setIntegral_indicator measurableSet_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [tail_sum]
  by_cases h : 30 < x
  · rw [Set.indicator_of_mem h]
    split
    · rename_i hfloor
      have : ⌊x⌋₊ = 30 := le_antisymm hfloor (Nat.le_floor (by exact_mod_cast le_of_lt h))
      rw [this]; change 0 * _ = (0:ℂ) * _; rfl
    · rfl
  · rw [Set.indicator_of_notMem h, ite_eq_left (Nat.floor_le_of_le (le_of_not_gt h)), zero_mul]
end RMap
