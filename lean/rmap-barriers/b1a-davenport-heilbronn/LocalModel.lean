import ExpCert
import Truncation
open Complex Real
set_option maxHeartbeats 1500000
noncomputable section
namespace RMap
def centerG : G := (230862/100000,891836/100000)
def center := G.val centerG
lemma center_re : center.re = 230862/100000 := by norm_num [center,centerG,G.val]
lemma center_im : center.im = 891836/100000 := by norm_num [center,centerG,G.val]
lemma center_norm : ‖center‖ ≤ 37/4 := by
  have hh := Complex.sq_norm center
  rw [Complex.normSq_apply,center_re,center_im] at hh
  nlinarith
def kQ : ℚ := -3520147021 / 1000000000
def coeffQ (j : ZMod 5) : ℚ :=
  if j = 1 then 1 else if j = 2 then kQ else if j = 3 then -kQ else if j = 4 then -1 else 0
lemma coeff_near (j : ZMod 5) : ‖coeff kMinus j - (coeffQ j:ℂ)‖ ≤ 1/10^7 := by
  have hphi : 16180339887/10^10 < phi ∧ phi < 16180339888/10^10 := by
    unfold phi
    have hl : 22360679774/10^10 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hu : Real.sqrt 5 < 22360679776/10^10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    constructor <;> linarith
  have hsq := Real.sq_sqrt (show 0≤1+phi^2 by positivity)
  have hn := Real.sqrt_nonneg (1+phi^2)
  have hroot : 19021130324/10^10 < Real.sqrt (1+phi^2) ∧ Real.sqrt (1+phi^2) < 19021130327/10^10 := by
    constructor
    · apply (Real.lt_sqrt (by norm_num)).mpr
      nlinarith [mul_self_lt_mul_self (by norm_num : (0:ℝ)≤16180339887/10^10) hphi.1]
    · apply (Real.sqrt_lt' (by norm_num)).mpr
      nlinarith [mul_self_lt_mul_self (by linarith : 0≤phi) hphi.2]
  have hk : |kMinus-(kQ:ℝ)| ≤ 1/10^7 := by
    dsimp [kMinus,slope,kQ]; push_cast; apply abs_le.mpr; constructor <;> linarith
  have hk' : ‖(kMinus:ℂ) - (kQ:ℂ)‖ ≤ 1/10^7 := by
    rw [← Complex.ofReal_ratCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]; exact hk
  fin_cases j
  · change ‖(0:ℂ)-((0:ℚ):ℂ)‖ ≤ _; norm_num
  · change ‖(1:ℂ)-((1:ℚ):ℂ)‖ ≤ _; norm_num
  · exact hk'
  · change ‖-(kMinus:ℂ)-((-kQ:ℚ):ℂ)‖ ≤ _
    rw [Rat.cast_neg,neg_sub_neg,norm_sub_rev]; exact hk'
  · change ‖(-1:ℂ)-((-1:ℚ):ℂ)‖ ≤ _; norm_num
lemma coeff_bound (j : ZMod 5) : ‖coeff kMinus j‖ ≤ 4 := by
  simp only [coeff]; repeat' split
  all_goals norm_num
  all_goals exact abs_le.mpr ⟨kBounds.1.le,by linarith [kBounds.2]⟩
lemma log_near {n : ℕ} (hn : 1≤n) (q : ℚ) (hq : 0≤q)
    (h : ‖Complex.exp (G.val (q,0))-G.val ((n:ℚ),0)‖ ≤ ((1/10^9:ℚ):ℝ)) :
    |Real.log n - q| ≤ 1/10^9 := by
  have hq0 : 0 ≤ (q:ℝ) := by exact_mod_cast hq
  have hnn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have h1 : 1 ≤ Real.exp (q:ℝ) := Real.one_le_exp hq0
  have h2 : |Real.exp (q:ℝ)-(n:ℝ)| ≤ 1/10^9 := by
    change ‖Complex.exp ((q:ℝ):ℂ) - (((n:ℚ):ℝ):ℂ)‖ ≤ _ at h
    rw [← Complex.ofReal_exp,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
    push_cast at h
    exact h
  have side {x y : ℝ} (hx : 1≤x) (hy : 1≤y) (hxy : x-y ≤ 1/10^9) :
      Real.log x - Real.log y ≤ 1/10^9 := by
    have hy0 : 0<y := by linarith
    have hx0 : 0<x := by linarith
    have hh := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [Real.log_div hx0.ne' hy0.ne'] at hh
    refine hh.trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hy0]; linarith
  have hh := abs_le.mp h2
  apply abs_le.mpr
  constructor
  · have := side h1 hnn hh.2; rw [Real.log_exp] at this; linarith
  · simpa using side hnn h1 (by linarith [hh.1])
lemma wt_near {n : ℕ} {q : ℚ} {w : G} (hq : 0≤q)
    (hl : |Real.log n - q| ≤ 1/10^9)
    (hw : ‖Complex.exp (G.val (G.scale (-q) centerG))-G.val w‖ ≤ ((1/10^8:ℚ):ℝ)) :
    ‖wt n center-G.val w‖ ≤ 1/10^7 := by
  let z := G.val (G.scale (-q) centerG)
  let d := -((Real.log n-(q:ℝ):ℝ):ℂ)*center
  have he : wt n center = Complex.exp z * Complex.exp d := by
    change Complex.exp _ = _
    rw [← Complex.exp_add]; apply congrArg Complex.exp
    dsimp only [z,d]; rw [G.val_scale]; change _ = ((-q:ℚ):ℂ)*center + _
    push_cast; ring
  have hn : ‖d‖ ≤ 10/10^9 := by
    dsimp [d]; rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul hl center_norm (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hz : ‖Complex.exp z‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]; change (((-q)*centerG.1:ℚ):ℝ) ≤ 0
    exact_mod_cast mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (by decide +kernel : 0 ≤ centerG.1)
  calc
    _ ≤ ‖wt n center-Complex.exp z‖+‖Complex.exp z-G.val w‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ (1:ℝ)*(2*(10/10^9))+((1/10^8:ℚ):ℝ) := by
      apply add_le_add _ hw
      rw [he,← mul_sub_one,norm_mul]
      exact mul_le_mul hz ((Complex.norm_exp_sub_one_le (hn.trans (by norm_num))).trans (by linarith)) (norm_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num
end RMap
