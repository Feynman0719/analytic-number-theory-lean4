import Mollifier
import Expdb.Fourier.L2Integral
import Mathlib.NumberTheory.Harmonic.Bounds
noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory ArithmeticFunction
open scoped FourierTransform BigOperators
namespace Ingham

def wave (n : ℕ) (s : ℂ) := Complex.exp (-(Real.log n : ℂ)*s)

theorem mollifier_sum (X : ℕ) (s : ℂ) :
    mollifier X s = ∑ n ∈ Finset.Icc 1 (X+1), (moebius n : ℂ)*wave n s := by
  induction X with
  | zero => simp [mollifier,wave]
  | succ X ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ X+1+1)]
    change 1+(∑ k ∈ Finset.range (X+1), (moebius (k+2):ℂ)*wave (k+2) s) = _
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    rfl

private theorem gap {m n K : ℕ} (hm : 0 < m) (hmn : m < n) (hnK : n ≤ K) :
    1/(K:ℝ) ≤ Real.log n - Real.log m := by
  have hr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn : 0 < (n:ℝ) := by exact_mod_cast hm.trans hmn
  have hK : 0 < (K:ℝ) := by exact_mod_cast (hm.trans hmn).trans_le hnK
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hn hr)
  rw [Real.log_div hn.ne' hr.ne', inv_div] at h
  apply le_trans _ h
  calc
    _ ≤ 1/(n:ℝ) := one_div_le_one_div_of_le hn (by exact_mod_cast hnK)
    _ ≤ _ := by rw [le_sub_iff_add_le, ← add_div,div_le_one hn]; exact_mod_cast (by omega : 1+m ≤ n)

def polynomial (K : ℕ) (c : ℕ → ℂ) (t : ℝ) :=
  ∑ n ∈ Finset.Icc 1 K, c n * wave n (t*I)

/-- Mean square for any interval, uniform over coefficients and the integer cutoff. -/
theorem polynomial_mean : ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ), 0 < K → ∀ (c : ℕ → ℂ) (H V : ℝ), H ≤ V →
    (∫ t in H..V, ‖polynomial K c t‖^2) ≤ (V-H+C*K)*∑ n ∈ Finset.Icc 1 K, ‖c n‖^2 := by
  obtain ⟨C,hC,est⟩ := Expdb.l2_integral_estimate.{0}
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  refine ⟨C*p,mul_pos hC hp,?_⟩
  intro K hK c H V hHV
  let S := Finset.Icc 1 K
  let ξ : S → ℝ := fun n => -Real.log n.val / p
  have hsep : Expdb.IsSeparatedFamily (1/(p*K)) ξ := by
    intro i j hij
    rw [Real.dist_eq,show ξ i-ξ j = (Real.log j.val-Real.log i.val)/p by dsimp [ξ]; ring,
      abs_div,abs_of_pos hp, mul_comm p, ← div_div]
    apply div_le_div_of_nonneg_right _ hp.le
    have hi := Finset.mem_Icc.mp i.property
    have hj := Finset.mem_Icc.mp j.property
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Subtype.ext h)) with h|h
    · exact (gap hi.1 h hj.2).trans (le_abs_self _)
    · exact (gap hj.1 h hi.2).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  obtain ⟨θ,hθ,eq⟩ := est (fun n : S => c n) ξ (p*K) (mul_pos hp (by exact_mod_cast hK)) hsep H V (V-H) rfl hHV
  have rep (t : ℝ) : (∑ n : S, c n * 𝐞 (ξ n * t)) = polynomial K c t := by
    unfold polynomial
    rw [← Finset.sum_coe_sort S]
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    simp only [Real.fourierChar_apply,wave,ξ,p,ofReal_mul,ofReal_div,ofReal_neg,ofReal_ofNat]
    congr 1
    field_simp
  simp_rw [rep] at eq
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hHV] at eq
  rw [eq, ← Finset.sum_coe_sort S]
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have := mul_le_mul_of_nonneg_right (abs_le.mp hθ).2 (mul_pos hp (show 0 < (K:ℝ) by exact_mod_cast hK)).le
  linarith

theorem wave_norm {n : ℕ} (hn : 0 < n) (s : ℂ) : ‖wave n s‖ = (n:ℝ)^(-s.re) := by
  rw [wave,norm_exp,Real.rpow_def_of_pos (by exact_mod_cast hn)]
  congr 1
  simp only [mul_re,neg_re,ofReal_re,ofReal_im,zero_mul,sub_zero,neg_mul,mul_neg]

theorem mollifier_mean : ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (H V : ℝ), H ≤ V →
    (∫ t in H..V, ‖mollifier X ((1/2:ℝ)+t*I)‖^2) ≤
      (V-H+C*(X+1))*(1+Real.log (X+1)) := by
  obtain ⟨C,hC,hh⟩ := polynomial_mean
  refine ⟨C,hC,?_⟩
  intro X H V hHV
  let c := fun n : ℕ => (moebius n : ℂ)*wave n (1/2)
  have rep (t : ℝ) : mollifier X ((1/2:ℝ)+t*I) = polynomial (X+1) c t := by
    rw [mollifier_sum,polynomial]
    apply Finset.sum_congr rfl
    intro n _
    simp only [c,wave,ofReal_div,ofReal_one,ofReal_ofNat,mul_add,Complex.exp_add,mul_assoc]
  simp_rw [rep]
  have bound := hh (X+1) (by omega) c H V hHV
  push_cast at bound
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (by nlinarith [mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) X)])
  apply le_trans (Finset.sum_le_sum (g := fun n : ℕ => (n:ℝ)⁻¹) ?_)
  · simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add_one] using harmonic_le_one_add_log (X+1)
  · intro n hn
    have pos := (Finset.mem_Icc.mp hn).1
    have hμ : ‖(moebius n : ℂ)‖ ≤ 1 := by rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
    rw [show ‖c n‖ = ‖(moebius n:ℂ)‖*‖wave n (1/2)‖ by rw [← norm_mul]]
    apply (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hμ) 2).trans_eq
    rw [wave_norm pos, ← Real.rpow_mul_natCast (by positivity)]
    norm_num [Real.rpow_neg_one]

#print axioms gap
end Ingham
