import Profile
import FiniteOrderZero

noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace Newman

private theorem coeff_norm (ε : ℝ) (z : ℂ) (n : ℕ) :
    ‖coeff ε z n‖ = mass n * Real.exp (-ε*(freq n)^2/4-z.re*freq n) := by
  rw [coeff,norm_mul, Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mass_pos n)]
  simp [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_neg,Complex.mul_re,Complex.div_ofNat_re]

private theorem coeff_bound {ε : ℝ} (he : 0<ε) (z : ℂ) (n : ℕ) :
    ‖coeff ε z n‖ ≤ mass n * Real.exp (‖z‖^2/ε) := by
  rw [coeff_norm]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (mass_pos _).le
  rw [le_div_iff₀ he]
  have h := mul_le_mul_of_nonneg_right (neg_le_of_abs_le (Complex.abs_re_le_norm z)) (freq_nonneg n)
  nlinarith [sq_nonneg (ε*freq n-2*‖z‖),mul_le_mul_of_nonneg_right h he.le]

private theorem profile_bound {ε : ℝ} (he : 0<ε) (z : ℂ) :
    ‖profile ε z‖ ≤ massSum*Real.exp (‖z‖^2/ε) := by
  rw [← (profile_series he z).tsum_eq]
  have hs := mass_summable.mul_right (Real.exp (‖z‖^2/ε))
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) (coeff_bound he z) hs
  exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum (coeff_bound he z) hs).trans_eq
    (tsum_mul_right (a := Real.exp (‖z‖^2/ε)) (f := mass)))

private def realCoeff (ε x : ℝ) (n : ℕ) := mass n*Real.exp (-ε*(freq n)^2/4-x*freq n)

private theorem real_eq {ε : ℝ} (he : 0<ε) (x : ℝ) :
    HasSum (realCoeff ε x) (profile ε x).re := by
  have h := Complex.hasSum_re (profile_series he (x:ℂ))
  apply h.congr_fun
  intro n
  have eqn : coeff ε (x:ℂ) n = ((realCoeff ε x n:ℝ):ℂ) := by
    unfold coeff realCoeff; push_cast; rfl
  simp [eqn]

private theorem right_limit {ε : ℝ} (he : 0<ε) :
    Tendsto (fun x : ℝ => profile ε (x:ℂ)) atTop (𝓝 1) := by
  let a (n : ℕ) : ℂ := if n=0 then 1 else 0
  have ht : Tendsto (fun x : ℝ => ∑' n, coeff ε (x:ℂ) n) atTop (𝓝 (∑' n, a n)) := by
    apply tendsto_tsum_of_dominated_convergence mass_summable
    · intro n
      by_cases hn : n=0
      · simp [hn,coeff,freq,mass,a]
      · have hl : 0<freq n := Real.log_pos (by have := (Nat.cast_pos (α := ℝ)).mpr (Nat.pos_of_ne_zero hn); linarith)
        have htop : Tendsto (fun x : ℝ => x*freq n) atTop atTop := tendsto_id.atTop_mul_const hl
        have hbot : Tendsto (fun x : ℝ => -ε*(freq n)^2/4-x*freq n) atTop atBot :=
          by
            apply tendsto_atBot.mpr
            intro b
            filter_upwards [htop.eventually_ge_atTop (-ε*(freq n)^2/4-b)] with x hx
            linarith
        have hz := (Real.tendsto_exp_atBot.comp hbot).const_mul (mass n)
        have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hz
        simpa [a,hn,coeff,Function.comp_def] using hc
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx n
      rw [coeff_norm,Complex.ofReal_re]
      apply mul_le_of_le_one_right (mass_pos _).le
      apply Real.exp_le_one_iff.mpr
      nlinarith [mul_nonneg he.le (sq_nonneg (freq n)),mul_nonneg hx (freq_nonneg n)]
  simpa only [(profile_series he _).tsum_eq,a,tsum_ite_eq,↓reduceIte] using ht

theorem profile_at_zero {ε : ℝ} (he : 0<ε) : 1<‖profile ε 0‖ := by
  have h := real_eq he 0
  have hnn (n : ℕ) : 0≤realCoeff ε 0 n := mul_nonneg (mass_pos _).le (Real.exp_nonneg _)
  have hsum := h.summable.sum_le_tsum ({0,1}:Finset ℕ) (fun n _ => hnn n)
  rw [h.tsum_eq] at hsum
  have hzero : realCoeff ε 0 0=1 := by simp [realCoeff,mass,freq]
  have hone : 0<realCoeff ε 0 1 := mul_pos (mass_pos _) (Real.exp_pos _)
  simp only [Finset.sum_insert (show (0:ℕ)∉({1}:Finset ℕ) by decide),Finset.sum_singleton,hzero,
    Complex.ofReal_zero] at hsum
  linarith [Complex.re_le_norm (profile ε 0)]

theorem profile_has_zero {ε : ℝ} (he : 0<ε) : ∃ z, profile ε z = 0 := by
  have hpos : 0≤massSum := tsum_nonneg (fun n => (mass_pos n).le)
  apply zero_of_gaussian_growth (profile_entire he) (A := massSum+ε⁻¹+1) (by positivity)
  · intro z
    apply (profile_bound he z).trans
    calc
      _ ≤ Real.exp massSum * Real.exp (‖z‖^2/ε) := by gcongr; linarith [Real.add_one_le_exp massSum]
      _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp,div_eq_mul_inv]; nlinarith [mul_nonneg hpos (sq_nonneg ‖z‖),sq_nonneg ‖z‖,inv_pos.mpr he]
  · simpa using (right_limit he).norm
  · exact (profile_at_zero he).ne'

end Newman
