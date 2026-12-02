import MR5Multiplier
import MR5BandEnergy

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Complex
open scoped ComplexConjugate
namespace MR2016

lemma spectral_norm_sq (t : ℝ) : ‖spectral t‖^2=1+t^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [spectral,pow_two]

lemma frequency_weight (r R t : ℝ) (z : ℂ) :
    ‖z*(transfer r t-transfer R t)‖^2*cauchyWeight t =
      ‖z‖^2*‖averageMultiplier r t-averageMultiplier R t‖^2/Real.pi := by
  unfold averageMultiplier cauchyWeight
  rw [←sub_div,norm_div,norm_mul,mul_pow,div_pow,spectral_norm_sq]
  ring

lemma multiplier_decay {r : ℝ} (rp : 0<r) (ru : r≤1) {t : ℝ} (tp : 0<t) :
    ‖averageMultiplier r t‖ ≤ 4/(r*t) := by
  have sn : t≤‖spectral t‖ := by nlinarith [spectral_norm_sq t,norm_nonneg (spectral t)]
  have den : r≤Real.exp r-1 := by linarith [Real.add_one_le_exp r]
  have osc : ‖oscillation t (-r)‖=1 := by simp [oscillation,Complex.norm_exp]
  have ep := (Real.exp_le_exp.mpr ru).trans (le_of_lt Real.exp_one_lt_d9)
  rw [averageMultiplier,transfer,norm_div,norm_div,Complex.norm_real,Real.norm_of_nonneg (rp.trans_le den).le]
  have b := norm_sub_le ((Real.exp r:ℂ)*oscillation t (-r)) 1
  rw [norm_mul,osc,mul_one,norm_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos r).le] at b
  rw [div_div]
  apply (div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos rp tp)
    (mul_le_mul den sn tp.le (rp.trans_le den).le)).trans
  exact div_le_div_of_nonneg_right (by linarith) (mul_pos rp tp).le

lemma multiplier_cont (r : ℝ) : Continuous (averageMultiplier r) := by
  unfold averageMultiplier
  apply Continuous.div _ _ (fun t => spectral_ne t)
  · unfold transfer oscillation; fun_prop
  · unfold spectral; fun_prop

lemma multiplier_neg (r t : ℝ) : averageMultiplier r (-t)=conj (averageMultiplier r t) := by
  simp only [averageMultiplier,transfer,oscillation,spectral,map_div₀,map_sub,map_one,map_mul,map_add,
    ←Complex.exp_conj,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  push_cast; ring_nf
  simp only [map_mul,Complex.conj_ofReal]; ring_nf

lemma dirBlock_real_neg (S : Finset ℕ) (f : ℕ → ℝ) (pos : ∀ n ∈ S, 0<n) (t : ℝ) :
    dirBlock S (fun n => (f n:ℂ)) (-t)=conj (dirBlock S (fun n => (f n:ℂ)) t) := by
  unfold dirBlock
  rw [map_sum]
  apply Finset.sum_congr rfl; intro n hn
  have nz : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (pos n hn).ne'
  simp only [Complex.cpow_def_of_ne_zero nz,map_div₀,Complex.conj_ofReal,←Complex.exp_conj,
    map_mul,←Complex.natCast_log,map_add,map_one,Complex.conj_I,Complex.ofReal_neg]
  congr 3; ring

end MR2016
