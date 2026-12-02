import FiniteCert
noncomputable section
open Complex Real
namespace RMap
open G
local notation "L" n => (Real.log (n:ℝ))
def base (n : ℕ) := coeff kMinus n * wt n center
theorem linear_row {n : ℕ} (hn : 1≤n) (hm : n≤30) (d : ℂ) (hd : ‖d‖≤1/20) :
    ‖coeff kMinus n * wt n (center+d) - (val (A n) + val (B n)*d)‖ ≤
      2/10^6 + (K n:ℝ)*‖d‖^2 := by
  obtain ⟨hl,hw,hq,hq4,hw2⟩ := row_bounds hn hm
  let l := Real.log (n:ℝ)
  let q := (row n).q
  let v := val (A n)
  let y := base n
  let x := -(l:ℂ)*d
  have hl0 : 0 ≤ l := Real.log_nonneg (by exact_mod_cast hn)
  have hq4' : (q:ℝ)+1/10^9≤4 := by
    have hh : (((row n).q+1/10^9:ℚ):ℝ) ≤ ((4:ℚ):ℝ) := Rat.cast_le.mpr hq4
    push_cast at hh; exact hh
  have hlq : l ≤ (q:ℝ)+1/10^9 := by linarith [(abs_le.mp hl).2]
  have hl4 : l ≤ 4 := hlq.trans hq4'
  have hx : ‖x‖ = l*‖d‖ := by simp [x, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl0]
  have hx1 : ‖x‖≤1 := by rw [hx]; exact (mul_le_mul hl4 hd (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hw2' : ‖val (row n).w‖≤2 := (norm_le_size _).trans (by exact_mod_cast hw2)
  have hqcoeff : |coeffQ (n:ZMod 5)| ≤ 4 := by
    generalize (n:ZMod 5) = j
    fin_cases j <;> decide +kernel
  have hv8 : ‖v‖≤8 := by
    dsimp only [v,A]; rw [val_scale,norm_mul]
    apply (mul_le_mul _ hw2' (norm_nonneg _) (by norm_num : (0:ℝ)≤4)).trans (by norm_num)
    rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]; exact_mod_cast hqcoeff
  have hy : ‖y-v‖ ≤ 1/10^6 := by
    dsimp only [y,base,v,A]; rw [val_scale]
    rw [show coeff kMinus (n:ZMod 5)*wt n center - (coeffQ (n:ZMod 5):ℂ)*val (row n).w =
        coeff kMinus (n:ZMod 5)*(wt n center-val (row n).w) +
        (coeff kMinus (n:ZMod 5)-(coeffQ (n:ZMod 5):ℂ))*val (row n).w by ring]
    refine (norm_add_le _ _).trans ?_; rw [norm_mul,norm_mul]
    have h1 := mul_le_mul (coeff_bound (n:ZMod 5)) hw (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul (coeff_near (n:ZMod 5)) hw2' (norm_nonneg _) (by norm_num)
    linarith
  have hyabs : ‖y‖ ≤ (size (A n):ℝ) + 1/10^6 := by
    have hh := norm_sub_le_norm_sub_add_norm_sub y v 0
    simp only [sub_zero] at hh
    linarith [norm_le_size (A n)]
  have hslope : ‖-(l:ℂ)*y-val (B n)‖≤5/10^6 := by
    rw [B,val_scale,Rat.cast_neg]
    change ‖-(l:ℂ)*y - -(q:ℂ)*v‖ ≤ _
    rw [show -(l:ℂ)*y - -(q:ℂ)*v = -(l:ℂ)*(y-v) - ((l:ℂ)-(q:ℂ))*v by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl0,
      ← Complex.ofReal_ratCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have h1 := mul_le_mul hl4 hy (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul hl hv8 (norm_nonneg _) (by norm_num)
    linarith
  have he : coeff kMinus n * wt n (center+d) = y*Complex.exp x := by
    dsimp only [y,base,wt,x,l]; rw [mul_add,Complex.exp_add,mul_assoc]
  rw [he]
  change ‖y*Complex.exp x - (v+val (B n)*d)‖ ≤ _
  rw [show y*Complex.exp x - (v+val (B n)*d) =
    (y-v) + (-(l:ℂ)*y-val (B n))*d + y*(Complex.exp x-1-x) by dsimp [x]; ring]
  refine (norm_add_le ..).trans ?_
  apply le_trans (add_le_add (norm_add_le ..) le_rfl)
  rw [norm_mul,norm_mul]
  have h1 := mul_le_mul hslope hd (norm_nonneg _) (by norm_num)
  have hsize : (0:ℝ) ≤ size (A n) := (norm_nonneg _).trans (norm_le_size _)
  have h2 := mul_le_mul hyabs (Complex.norm_exp_sub_one_sub_id_le hx1) (norm_nonneg _) (by positivity)
  rw [hx,mul_pow] at h2
  have h3 : l^2 ≤ ((q:ℝ)+1/10^9)^2 := by gcongr
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖d‖))
    (by positivity : 0≤(size (A n):ℝ)+1/10^6)
  dsimp only [K]; push_cast; dsimp only [q] at *
  simp only [mul_assoc] at *
  linarith only [hy,h1,h2,h4]
end RMap
