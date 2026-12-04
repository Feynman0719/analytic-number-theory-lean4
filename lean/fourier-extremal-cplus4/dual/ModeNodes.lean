import Aliases
import Interpolant
open MeasureTheory Set Real Finset
noncomputable section
namespace SplineGap.Dual
def inode (L n : ℕ) (w : ℕ → ℝ) (j : ℤ) := (2/(L:ℝ))*∑ k ∈ range n,
  (w k/S (oddMode k/(4*n))^2)*cos (π*oddMode k*j/(2*n))
theorem inodeNat (L n : ℕ) (w : ℕ → ℝ) (j : ℕ) : inode L n w j=node L n w j := by simp [inode,node]
theorem inodeEven (L n : ℕ) (w : ℕ → ℝ) (j : ℤ) : inode L n w (-j)=inode L n w j := by
  unfold inode
  simp only [Int.cast_neg,mul_neg,neg_div,cos_neg]
theorem inodeShift (L n : ℕ) (hn : 0<n) (w : ℕ → ℝ) (j l : ℤ) :
    inode L n w (j+2*n*l)=(-1:ℝ)^l*inode L n w j := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold inode
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have ha : π*oddMode k*((j+2*(n:ℤ)*l:ℤ):ℝ)/(2*n) =
      π*oddMode k*j/(2*n)+(((2*(k:ℤ)+1)*l:ℤ):ℝ)*π := by
    unfold oddMode; push_cast; field_simp
  have evenPow : (-1:ℝ)^((2:ℤ)*(k:ℤ))=1 := by rw [zpow_mul]; norm_num
  have oddPow : (-1:ℝ)^((2:ℤ)*(k:ℤ)+1)= -1 := by rw [zpow_add₀ (by norm_num),evenPow]; norm_num
  rw [ha,cos_add_int_mul_pi,zpow_mul,oddPow]
  ring
theorem inodePolygon {L n : ℕ} (hn : 0<n) (w : ℕ → ℝ) (y : ℝ) :
    interpolate (inode L n w) (2*n*y) = polygon n (node L n w) y := by
  simpa only [inodeNat] using interpolatePolygon hn _ (inodeEven L n w) (inodeShift L n hn w) y
end SplineGap.Dual
