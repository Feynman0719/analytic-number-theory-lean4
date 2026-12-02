import Gaussian
import Mathlib.Analysis.SpecialFunctions.Exp
open Complex
noncomputable section
namespace RMap.G
def powG (p : G) : ℕ → G
| 0 => (1,0)
| n+1 => mul (powG p n) p
@[simp] lemma val_powG (p n) : val (powG p n) = val p ^ n := by
  induction n with
  | zero => simp [powG,val,Complex.ext_iff]
  | succ n ih => simp [powG,ih,pow_succ]
lemma near_poly (z p : G) (n : ℕ) (B E : ℚ)
    (hB : size z ≤ B) (hN : B/(n+1) ≤ 1/2)
    (hE : B^n / n.factorial * 2 + size (sub (poly z n) p) ≤ E) :
    ‖Complex.exp (val z) - val p‖ ≤ (E:ℝ) := by
  have h1 := (norm_le_size z).trans (show (size z:ℝ) ≤ B by exact_mod_cast hB)
  have h2 : ‖val z‖ / (n.succ:ℝ) ≤ 1/2 := by
    refine le_trans (div_le_div_of_nonneg_right h1 (by positivity)) ?_
    have hh : ((B/((n:ℚ)+1):ℚ):ℝ) ≤ ((1/2:ℚ):ℝ) := Rat.cast_le.mpr hN
    push_cast at hh ⊢
    exact hh
  have h3 := Complex.exp_bound' h2
  rw [← poly_eq] at h3
  calc
    _ ≤ ‖Complex.exp (val z)-val (poly z n)‖ + ‖val (poly z n)-val p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (B:ℝ)^n / (n.factorial:ℝ) * 2 + size (sub (poly z n) p) := by
      apply add_le_add
      · refine h3.trans ?_; gcongr
      · simpa using norm_le_size (sub (poly z n) p)
    _ ≤ _ := by exact_mod_cast hE
lemma unit_pow_dist {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a^n-b^n‖ ≤ n*‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show a^n*a-b^n*b=(a^n-b^n)*a+b^n*(a-b) by ring]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ (n:ℝ)*‖a-b‖*1+1*‖a-b‖ := by
        rw [norm_mul,norm_mul,norm_pow]
        gcongr
        exact pow_le_one₀ (norm_nonneg b) hb
      _ = _ := by push_cast; ring
lemma exp16 (z p w : G) (E D : ℚ)
    (hz : z.1 ≤ 0) (hp : p.1^2+p.2^2 ≤ 1)
    (h : ‖Complex.exp (val (scale (1/16) z))-val p‖ ≤ (E:ℝ))
    (ht : 16*E + size (sub (powG p 16) w) ≤ D) :
    ‖Complex.exp (val z)-val w‖ ≤ (D:ℝ) := by
  let u := val (scale (1/16) z)
  have hu : ‖Complex.exp u‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    change ((1/16:ℚ)*z.1:ℚ) ≤ (0:ℝ)
    exact_mod_cast mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℚ) ≤ 1/16) hz
  have hp' : ‖val p‖ ≤ 1 := by
    have hsq := Complex.sq_norm (val p)
    rw [Complex.normSq_apply] at hsq
    have hpp : (p.1:ℝ)^2+(p.2:ℝ)^2 ≤ 1 := by exact_mod_cast hp
    change ‖val p‖^2 = (p.1:ℝ)*p.1+(p.2:ℝ)*p.2 at hsq
    nlinarith
  have he : Complex.exp (val z) = Complex.exp u ^ 16 := by
    rw [← Complex.exp_nat_mul]; congr 1; dsimp [u]; rw [val_scale]; push_cast; ring
  calc
    _ ≤ ‖Complex.exp (val z)-val (powG p 16)‖ + ‖val (powG p 16)-val w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (16:ℝ)*E + size (sub (powG p 16) w) := by
      apply add_le_add
      · rw [he,val_powG]; exact (unit_pow_dist hu hp' 16).trans (mul_le_mul_of_nonneg_left h (by norm_num))
      · simpa using norm_le_size (sub (powG p 16) w)
    _ ≤ _ := by exact_mod_cast ht
end RMap.G
