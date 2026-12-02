import DistanceLink

noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory Filter
namespace MR2016

private lemma mollMass_eq : mollMass = 2*Real.exp 1*Real.sqrt Real.pi := by
  have shift : moll = fun w : ℝ => Real.exp 1*Real.exp (-(1/4:ℝ)*(w+2)^2) := by
    funext w; rw [moll,← Real.exp_add]; congr 1; ring
  rw [mollMass,shift,integral_const_mul,integral_add_right_eq_self
    (fun x : ℝ => Real.exp (-(1/4:ℝ)*x^2)) 2,integral_gaussian]
  rw [show Real.pi / (1/4:ℝ) = 4*Real.pi by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
  norm_num; ring

private lemma zero_residue (s : ℝ) : (Real.exp (-s):ℂ)*residue s 0 = (mollMass:ℂ) := by
  have hg : gaussConst=(Real.sqrt Real.pi:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow Real.pi_pos.le]; norm_num [gaussConst]
  rw [residue,kernel,hg,mollMass_eq]
  simp only [Complex.ofReal_zero,zero_mul,add_zero,mul_one,
    ← Complex.ofReal_one,←Complex.ofReal_mul]
  norm_cast
  rw [Real.exp_add,Real.exp_neg]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  norm_num
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- The zero-frequency residue calibrates the coefficient of the logarithmic length to one. -/
theorem mangoldt_block_mass : ∃ K : ℝ, 0≤K ∧ ∀ᶠ L : ℝ in atTop,
    ∀ t ∈ Icc (L^((49:ℝ)/64)) L,
      ‖fullSharp 0 (L^((49:ℝ)/64)) t - (↑(t-L^((49:ℝ)/64)):ℂ)‖ ≤ K := by
  obtain ⟨a,C,ha,h8,hC,est⟩ := residue_error
  have H := scale_absorb a C 16 (49/64) 0 ha h8 hC (by norm_num)
    (by norm_num [widthPower]) (by norm_num) (by norm_num [widthPower])
  have ep : 0≤endpointCost := by unfold endpointCost; have := cheb_pos; positivity
  refine ⟨(endpointCost+1)/mollMass, div_nonneg (by linarith) mollMass_pos.le, ?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with L h hL
  intro t ht
  let lo := L^((49:ℝ)/64)
  let U := height 16 L
  have hl : 0≤lo := Real.rpow_nonneg (by linarith) _
  have hU : 1≤U := by have := height_lower (by norm_num : (16:ℝ)≤16) hL; dsimp [U]; linarith
  change t ∈ Icc lo L at ht
  have bd := intervalIntegral.norm_integral_le_of_norm_le_const (a := lo) (b := t)
    (f := fun s => normalized 0 s-(mollMass:ℂ)) (C := localError a C U lo L) (fun s hs => by
      rw [uIoc_of_le ht.1] at hs
      rw [normalized,←zero_residue s,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (est U s 0 hU (hl.trans hs.1.le) (by rw [abs_zero]; linarith))
        (Real.exp_pos _).le).trans (local_error_le ha hC hU hs.1.le (hs.2.trans ht.2)))
  have hn : IntervalIntegrable (normalized 0) volume lo t := (normalized_cont hl 0).intervalIntegrable_of_Icc ht.1
  rw [intervalIntegral.integral_sub hn intervalIntegrable_const,intervalIntegral.integral_const,
    abs_of_nonneg (sub_nonneg.mpr ht.1),Complex.real_smul] at bd
  have he := (localError_mono (lo := lo) ha hC hU (le_refl L)).1
  change L*Real.exp (L^(0:ℝ))*localError a C U lo L≤1 at h
  rw [Real.rpow_zero] at h
  have small : localError a C U lo L*(t-lo)≤1 := by
    rw [mul_comm]; apply le_trans _ h
    apply mul_le_mul_of_nonneg_right _ he
    nlinarith [mul_le_mul_of_nonneg_left (Real.one_le_exp (by norm_num : (0:ℝ)≤1)) (by linarith : 0≤L),ht.2]
  have err := unsmooth 0 lo t hl ht.1
  rw [norm_sub_rev] at err
  rw [le_div_iff₀ mollMass_pos]
  calc
    _ = ‖(mollMass:ℂ)*fullSharp 0 lo t-↑(t-lo)*(mollMass:ℂ)‖ := by
      rw [show (mollMass:ℂ)*fullSharp 0 lo t-↑(t-lo)*(mollMass:ℂ) =
        (fullSharp 0 lo t-↑(t-lo))*(mollMass:ℂ) by ring,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mollMass_pos]
    _ ≤ _ := (norm_sub_le_norm_sub_add_norm_sub _ (∫ s in lo..t, normalized 0 s) _).trans
      (add_le_add err (bd.trans small))

def primeLogMass (N : ℕ) (l t : ℝ) := ∑ p ∈ primes N l t, Real.log p / p

private lemma zero_sharp_prime {l t : ℝ} (hlt : l≤t) (N : ℕ) :
    |(sharp N 0 l t).re-primeLogMass N l t| ≤ ∑' n, nonprime n := by
  have re (n : ℕ) : (recip 0 n).re = ArithmeticFunction.vonMangoldt n/n := by
    simp [recip,phase,coeff,← Complex.ofReal_natCast,← Complex.ofReal_div]
  let R := (Finset.range N).filter fun p : ℕ => ¬p.Prime ∧ l<Real.log p ∧ Real.log p≤t
  have e : (sharp N 0 l t).re = primeLogMass N l t + ∑ p ∈ R, nonprime p := by
    simp only [sharp,prefixSum,Complex.sub_re,Complex.re_sum,apply_ite Complex.re, Complex.zero_re,re,
      primeLogMass,primes,R,Finset.sum_filter,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n _
    by_cases h1 : Real.log n≤l
    · simp [h1,h1.trans hlt,not_lt.mpr h1]
    · by_cases h2 : Real.log n≤t <;> by_cases hp : n.Prime <;>
        simp [h1,lt_of_not_ge h1,h2,hp,nonprime,ArithmeticFunction.vonMangoldt_apply_prime]
  have nn (n : ℕ) : 0≤nonprime n := by unfold nonprime; split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  rw [e,add_sub_cancel_left,abs_of_nonneg (Finset.sum_nonneg fun n _ => nn n)]
  exact nonprime_sum.sum_le_tsum R fun n _ => nn n

theorem prime_log_block_mass : ∃ K : ℝ, 0≤K ∧ ∀ᶠ L : ℝ in atTop,
    ∀ t ∈ Icc (L^((49:ℝ)/64)) L, |primeLogMass (cutoff L) (L^((49:ℝ)/64)) t -
      (t-L^((49:ℝ)/64))| ≤ K := by
  obtain ⟨K,hK,H⟩ := mangoldt_block_mass
  have nn (n : ℕ) : 0≤nonprime n := by unfold nonprime; split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  refine ⟨(∑' n, nonprime n)+K,add_nonneg (tsum_nonneg nn) hK,?_⟩
  filter_upwards [H] with L h t ht
  have x := zero_sharp_prime ht.1 (cutoff L)
  have hcut : cutoff t ≤ cutoff L := Nat.add_le_add_right (Nat.floor_le_floor (Real.exp_le_exp.mpr ht.2)) 1
  rw [sharp_stable ht.1 hcut] at x
  have y := (Complex.abs_re_le_norm _).trans (h t ht)
  rw [Complex.sub_re,Complex.ofReal_re] at y
  rw [abs_sub_comm] at x
  exact (abs_sub_le _ _ _).trans (add_le_add x y)

end MR2016
