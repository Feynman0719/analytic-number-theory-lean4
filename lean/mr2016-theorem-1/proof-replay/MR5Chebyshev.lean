import MR5Exceptions

noncomputable section
set_option autoImplicit false
open Finset
namespace MR2016

def sampleEnergy (X h : ℝ) (g : ℕ → ℝ) := ∑ x ∈ dyadicNaturals X, deviation g X h x ^ 2

/-- Count the actual integer exceptions using the two sifted mean squares
in (27). The sieve loss enters only in the comparison of thresholds. -/
theorem exceptions_from_energies (X h δ d : ℝ) (h1 : 1≤h) (hx : h≤X) (dp : 0<d)
    (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (hb : ∀ n : ℕ, 0<n → |f n|≤1)
    (threshold : d+2*omitted X B/X+2/h ≤ δ+20000*Real.log (Real.log h)/Real.log h) :
    ((exceptions f X h δ).card:ℝ) ≤ 2*(sampleEnergy X h (sift B f)+sampleEnergy X h (sift B (fun _ => 1)))/d^2 := by
  classical
  let S := exceptions f X h δ
  let W := dyadicNaturals X
  let a := fun n : ℕ => deviation (sift B f) X h n
  let b := fun n : ℕ => deviation (sift B (fun _ => 1)) X h n
  have xp : 0<X := by linarith
  have sub : S⊆W := fun _ m => (Finset.mem_filter.mp m).1
  have bound (n : ℕ) (hn : n∈S) : d^2 ≤ 2*(a n^2+b n^2) := by
    have x := ((mem_dyadic X xp.le n).mp (sub hn)).1
    have bad := (Finset.mem_filter.mp hn).2
    change δ+20000*Real.log (Real.log h)/Real.log h < |deviation f X h n| at bad
    have work := unsift_deviation X h n h1 hx x B f hb
    have gain : d≤|a n|+|b n| := by dsimp [a,b]; linarith
    have sq := pow_le_pow_left₀ dp.le gain 2
    nlinarith only [sq,sq_nonneg (|a n|-|b n|),sq_abs (a n),sq_abs (b n)]
  have sum := Finset.sum_le_sum bound
  rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at sum
  apply (le_div_iff₀ (sq_pos_of_pos dp)).mpr
  refine sum.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  change _≤(∑ x ∈ W,a x^2)+∑ x ∈ W,b x^2
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem exceptions_trivial (f : ℕ → ℝ) (X h δ : ℝ) (x1 : 1≤X) :
    ((exceptions f X h δ).card:ℝ) ≤ 2*X := by
  have sub : exceptions f X h δ⊆window X X := by rw [window,←two_mul]; exact Finset.filter_subset ..
  have card : ((exceptions f X h δ).card:ℝ)≤((window X X).card:ℝ) := by exact_mod_cast Finset.card_le_card sub
  linarith [(abs_le.mp (window_card (zero_le_one.trans x1) x1)).2]

theorem theorem_one_small_delta (f : ℕ → ℝ) (X h δ : ℝ) (h2 : 2≤h) (hx : h≤X) (dp : 0<δ)
    (small : δ≤(Real.log X)^(-(1/100):ℝ)) :
    ((exceptions f X h δ).card:ℝ) ≤ 2*X*((Real.log h)^((1:ℝ)/3)/(δ^2*h^(δ/25)) +
      1/(δ^2*(Real.log X)^((1:ℝ)/50))) := by
  have l := Real.log_pos (by linarith : 1<X)
  have lh := Real.log_nonneg (by linarith : 1≤h)
  have p : 0<h := by linarith
  have sq := pow_le_pow_left₀ dp.le small 2
  rw [←Real.rpow_mul_natCast l.le,show -(1/100:ℝ)*(2:ℕ)= -((1:ℝ)/50) by norm_num,Real.rpow_neg l.le] at sq
  have g : 1≤1/(δ^2*(Real.log X)^((1:ℝ)/50)) := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right sq (Real.rpow_nonneg l.le _)).trans_eq (inv_mul_cancel₀ (Real.rpow_pos_of_pos l _).ne')
  have xp : 0<X := by linarith
  apply (exceptions_trivial f X h δ (by linarith)).trans
  exact le_mul_of_one_le_right (by positivity) (by linarith [show 0≤(Real.log h)^((1:ℝ)/3)/(δ^2*h^(δ/25)) by positivity])
end MR2016
