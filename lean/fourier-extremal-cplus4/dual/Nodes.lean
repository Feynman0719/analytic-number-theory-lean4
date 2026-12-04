import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic
open Real Set
noncomputable section
namespace SplineGap.Dual
def S (x : ℝ) := sinc (π*x)
theorem S_nonneg {x : ℝ} (hx : |x| ≤ 1/2) : 0 ≤ S x := by
  apply (sinc_pos _).le
  rw [abs_mul,abs_of_pos pi_pos]
  nlinarith [mul_le_mul_of_nonneg_left hx pi_pos.le,pi_pos]
theorem S_antitone : AntitoneOn S (Icc 0 (1/2:ℝ)) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simpa [S] using sinc_le_one (π*y)
  have hy0 := hx0.trans_le hxy
  have hb : 0 ≤ 1-x/y := sub_nonneg.mpr ((div_le_one hy0).2 hxy)
  have h := strictConcaveOn_sin_Icc.concaveOn.2 (x := 0) (y := π*y)
    (by exact ⟨le_rfl,pi_pos.le⟩)
    (by exact ⟨mul_nonneg pi_pos.le hy0.le,by nlinarith [mul_le_mul_of_nonneg_left hy.2 pi_pos.le,pi_pos]⟩)
    hb (div_nonneg hx0.le hy0.le) (sub_add_cancel _ _)
  simp only [smul_eq_mul,mul_zero,sin_zero,zero_add] at h
  rw [show x/y*(π*y)=π*x by field_simp] at h
  unfold S
  rw [sinc_of_ne_zero (mul_pos pi_pos hy0).ne',sinc_of_ne_zero (mul_pos pi_pos hx0).ne',
      div_le_div_iff₀ (mul_pos pi_pos hy0) (mul_pos pi_pos hx0)]
  field_simp at h
  rw [mul_comm y π,mul_comm x π] at h
  nlinarith only [mul_le_mul_of_nonneg_left h pi_pos.le]

def folded (y : ℝ) := |y-round y|
theorem sincFold (y : ℝ) : |S y| ≤ S (folded y) := by
  let z := y-(round y:ℝ)
  have hz : |z| ≤ 1/2 := abs_sub_round y
  have hzy : |z| ≤ |y| := by simpa [z] using round_le y 0
  have ha : |sin (π*y)| = |sin (π*|z|)| := by
    rw [show π*y = π*z+(round y:ℝ)*π by dsimp [z]; ring,sin_add_int_mul_pi,abs_mul]
    simp only [abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
    rcases le_or_gt 0 z with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,mul_neg,sin_neg,abs_neg]
  by_cases he : z=0
  · change |S y| ≤ S |z|
    rw [he,abs_zero]; simpa [S] using abs_sinc_le_one (π*y)
  have hy : y≠0 := by rintro rfl; simp [z] at he
  have hp : 0 < π*|z| := mul_pos pi_pos (abs_pos.mpr he)
  change |sinc (π*y)| ≤ sinc (π*|z|)
  rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero hy),sinc_of_ne_zero hp.ne',abs_div,ha,abs_mul,abs_of_pos pi_pos,
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hp.le (by nlinarith [mul_le_mul_of_nonneg_left hz pi_pos.le,pi_pos]))]
  exact div_le_div_of_nonneg_left (sin_nonneg_of_nonneg_of_le_pi hp.le (by nlinarith [mul_le_mul_of_nonneg_left hz pi_pos.le,pi_pos])) hp
    (mul_le_mul_of_nonneg_left hzy pi_pos.le)

def idx (n : ℕ) (v : ℝ) := min ⌊(2*n:ℝ)*v⌋₊ (n-1)
def cellValue (b : ℕ → ℝ) (j : ℕ) (s : ℝ) := (1-s)*b j+s*b (j+1)
def polygon (n : ℕ) (b : ℕ → ℝ) (y : ℝ) :=
  let v := folded y
  let j := idx n v
  (-1:ℝ)^(round y) * cellValue b j ((2*n:ℝ)*v-j)
def test (L : ℝ) (n : ℕ) (b : ℕ → ℝ) (x : ℝ) := S (x/L)*polygon n b (x/L)

theorem nodeBound {L B : ℝ} {n : ℕ} (hn : 0<n) (b : ℕ → ℝ)
    (h : ∀ j<n, S ((j:ℝ)/(2*n))*max |b j| |b (j+1)| ≤ B) (x : ℝ) :
    |test L n b x| ≤ B := by
  let y := x/L
  let v := folded y
  let j := idx n v
  let s := (2*n:ℝ)*v-j
  have hv : 0≤v := abs_nonneg _
  have hv' : v≤1/2 := abs_sub_round _
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hj : j<n := (min_le_right _ _).trans_lt (by omega)
  have hj₁ : (j:ℝ) ≤ (2*n:ℝ)*v := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
  have hj₂ : (2*n:ℝ)*v ≤ j+1 := by
    dsimp [j,idx]
    rw [Nat.cast_min,←min_add_add_right]
    apply le_min (Nat.lt_floor_add_one _).le
    rw [Nat.cast_sub (by omega : 1≤n)]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hv' hn'.le]
  have hs : 0≤s := sub_nonneg.mpr hj₁
  have hs' : s≤1 := by dsimp [s]; linarith
  let m := max |b j| |b (j+1)|
  have hm : 0≤m := (abs_nonneg _).trans (le_max_left _ _)
  have hcell : |cellValue b j s| ≤ m := calc
    _ ≤ |(1-s)*b j|+|s*b (j+1)| := abs_add_le _ _
    _ ≤ (1-s)*m+s*m := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs'),abs_of_nonneg hs]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hs'))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hs)
    _ = _ := by ring
  have hloc : (j:ℝ)/(2*n) ≤ v := (div_le_iff₀ (by positivity)).2 (by linarith only [hj₁,mul_comm v (2*(n:ℝ))])
  have hS := (sincFold y).trans (S_antitone ⟨by positivity,hloc.trans hv'⟩ ⟨hv,hv'⟩ hloc)
  change |S y*((-1:ℝ)^round y * cellValue b j s)| ≤ B
  rw [abs_mul,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
  exact (mul_le_mul hS hcell (abs_nonneg _) ((abs_nonneg _).trans hS)).trans (h j hj)
end SplineGap.Dual
