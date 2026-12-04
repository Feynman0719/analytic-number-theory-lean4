module

public import W10DualReducedAngle

@[expose] public section

namespace W10DualRealBounds

open W10DualFixedPoint

private theorem seed_reduction (a b : ℤ) (hb : 0 < b) (ha : 0 ≤ a) (hab : a ≤ b) :
    (-scale ≤ fixedSeed a b ∧ fixedSeed a b ≤ scale) ∧
    |(1-((a:ℝ)/(b:ℝ))^2/2) - (↑(fixedSeed a b):ℝ)/(scale:ℝ)| ≤ 1/(scale:ℝ) := by
  let den := 2*b*b
  let num := scale*(2*b*b-a*a)
  have hd : 0 < den := by dsimp [den]; positivity
  have hs : (0:ℤ) < scale := by decide
  have hp : 0 ≤ 2*b*b-a*a := by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b+a by linarith)]
  have hnum : 0 ≤ num := mul_nonneg hs.le hp
  have hz := Int.ediv_nonneg hnum hd.le
  have he := Int.mul_ediv_add_emod num den
  have hr := Int.emod_nonneg num (ne_of_gt hd)
  have hnum' : num ≤ scale*den := by
    dsimp [num,den]; exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg a]) hs.le
  have hz' : num/den ≤ scale := by
    apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith only [he,hr,hnum']
  constructor
  · change -scale ≤ num/den ∧ num/den ≤ scale
    exact ⟨by linarith, hz'⟩
  · have hrealB : (b:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hb
    have hrealS : (0:ℝ) < (scale:ℝ) := by norm_num [scale]
    have herr := int_rounding num den hd
    have hid : (1-((a:ℝ)/(b:ℝ))^2/2) - (↑(fixedSeed a b):ℝ)/(scale:ℝ) =
        ((num:ℝ)/(den:ℝ) - (↑(num/den):ℝ))/(scale:ℝ) := by
      change _ - (↑(num/den):ℝ)/(scale:ℝ) = _
      generalize (↑(num/den):ℝ) = q
      dsimp [num,den]
      push_cast
      field_simp [hrealB,ne_of_gt hrealS]
    rw [hid, abs_div, abs_of_pos hrealS, abs_of_nonneg herr.1]
    exact div_le_div_of_nonneg_right herr.2.le hrealS.le

/-- Uniform bound on the computed original half-period. The requested full grid
also uses exact evenness and 2π-periodicity to reduce products r*k to this angle. -/
theorem fixedCos_half (n j : ℕ) (hn : 0 < n) (hj : 2*j ≤ n) :
    |Real.cos (2*Real.pi*(j:ℝ)/(n:ℝ)) - ((fixedCos n j:ℤ):ℝ)/(scale:ℝ)| ≤ 1/10^16 := by
  let a : ℤ := 2*(j:ℤ)*piFloor
  let b : ℤ := (n:ℤ)*piDen*2^30
  let t : ℝ := 2*(j:ℝ)/(n:ℝ)
  have hnz : (0:ℤ) < n := by exact_mod_cast hn
  have hnreal : (0:ℝ) < n := by exact_mod_cast hn
  have htw : 2*(j:ℤ) ≤ n := by exact_mod_cast hj
  have hp : 0 ≤ piFloor := by decide
  have hd : 0 < piDen := by decide
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := calc
    a ≤ (n:ℤ)*piFloor := mul_le_mul_of_nonneg_right htw hp
    _ ≤ (n:ℤ)*(piDen*2^30) := mul_le_mul_of_nonneg_left (by decide) hnz.le
    _ = b := by dsimp [b]; ring
  obtain ⟨hz,hseed⟩ := seed_reduction a b hb ha hab
  have hy : (a:ℝ)/(b:ℝ) = t*(314159265358979323846/10^20)/2^30 := by
    dsimp [t,a,b,piDen,piFloor]
    push_cast
    ring
  rw [hy] at hseed
  have htn : 0 ≤ t := by dsimp [t]; positivity
  have htu : t ≤ 1 := by
    apply (div_le_iff₀ hnreal).mpr
    simpa using (show 2*(j:ℝ) ≤ n by exact_mod_cast hj)
  have hh := half_period_enclosure t htn htu (fixedSeed a b) hz hseed
  have he : 2*Real.pi*(j:ℝ)/(n:ℝ) = t*Real.pi := by dsimp [t]; ring
  have hm : foldIndex n j = j := by dsimp [foldIndex]; omega
  simpa [he,fixedCos,hm,a,b] using hh

end W10DualRealBounds
