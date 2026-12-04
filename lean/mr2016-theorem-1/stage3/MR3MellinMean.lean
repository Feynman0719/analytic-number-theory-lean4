import MR3Horizontal

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Complex
open scoped ComplexConjugate
namespace MR2016

private def causal (u x : ℝ) : ℝ := (Ioi u).indicator (fun x => Real.exp (u-x)) x

private lemma causal_nonneg (u x : ℝ) : 0≤causal u x := by
  simp [causal,Set.indicator]; split_ifs <;> positivity

private lemma causal_le_one (u x : ℝ) : causal u x≤1 := by
  simp only [causal,Set.indicator,mem_Ioi]; split_ifs with h
  · exact Real.exp_le_one_iff.mpr (by linarith)
  · norm_num

private lemma causal_overlap (u v : ℝ) :
    Integrable (fun x => causal u x*causal v x) ∧
    (∫ x, causal u x*causal v x)=Real.exp (-|u-v|)/2 := by
  let m := max u v
  have e : (fun x => causal u x*causal v x) =
      (Ioi m).indicator (fun x : ℝ => Real.exp (u+v)*Real.exp (-2*x)) := by
    funext x
    simp only [causal,Set.indicator,mem_Ioi,m,max_lt_iff]
    split_ifs <;> simp_all [←Real.exp_add]; ring_nf
  rw [e]
  constructor
  · rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) m).const_mul _
  · rw [integral_indicator measurableSet_Ioi,integral_const_mul,integral_exp_mul_Ioi (by norm_num)]
    have ar : u+v+-2*m = -|u-v| := by
      dsimp [m]
      rcases le_total u v with h|h
      · rw [max_eq_right h,abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left h,abs_of_nonneg (by linarith)]; ring
    rw [←ar,Real.exp_add (u+v) (-2*m)]; ring

private lemma quadratic_sum (b : ℕ → ℂ) (q : ℕ → ℂ) (hb : Summable fun n => ‖b n‖)
    (hq : ∀ n, ‖q n‖≤1) :
    ((‖∑' n, b n*q n‖^2:ℝ):ℂ) =
      ∑' k : ℕ×ℕ, (b k.1*conj (b k.2))*(q k.1*conj (q k.2)) := by
  have hn : Summable (fun n => ‖b n*q n‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hq n)) hb
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,Complex.conj_tsum,tsum_mul_tsum_of_summable_norm hn (by simpa using hn)]
  refine tsum_congr fun k => ?_
  rw [map_mul]; ring

/-- All-frequency Mellin–Plancherel, in log coordinates with exponential damping absorbed into b.
For freq n = c log(n+1), b n = a(n+1)/(n+1)^c, the left series is the damped prefix sum.
The indicator boundary convention changes the integral on a countable null set only. -/
private theorem mellin_prefix_pair (b : ℕ → ℂ) (freq : ℕ → ℝ) (hb : Summable fun n => ‖b n‖) :
    Integrable (fun x : ℝ => ‖∑' n, b n*((if freq n<x then Real.exp (freq n-x) else 0 : ℝ):ℂ)‖^2) ∧
    2*(∫ x : ℝ, ‖∑' n, b n*((if freq n<x then Real.exp (freq n-x) else 0 : ℝ):ℂ)‖^2) =
    ∫ y : ℝ, ‖boundarySeries b freq y‖^2*cauchyWeight y := by
  let A := fun k : ℕ×ℕ => b k.1*conj (b k.2)
  let K := fun k : ℕ×ℕ => Real.exp (-|freq k.1-freq k.2|)
  let g := fun (n : ℕ) (y : ℝ) => Complex.exp ((-(y*freq n):ℝ)*I)
  have gnorm (n : ℕ) (y : ℝ) : ‖g n y‖=1 := by simp [g,Complex.norm_exp]
  have wk (y : ℝ) : 0≤cauchyWeight y := by unfold cauchyWeight; positivity
  have bb : Summable (fun k : ℕ×ℕ => ‖A k‖) := by
    simpa [A,norm_mul] using hb.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  let F := fun (k : ℕ×ℕ) (x : ℝ) => A k*((causal (freq k.1) x*causal (freq k.2) x:ℝ):ℂ)
  have fI (k : ℕ×ℕ) : Integrable (F k) := (causal_overlap _ _).1.ofReal.const_mul _
  have fnorm (k : ℕ×ℕ) : (∫ x, ‖F k x‖)=‖A k‖*(K k/2) := by
    simp only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (causal_nonneg _ _),
      integral_const_mul,(causal_overlap _ _).2,K]
  have fsum : Summable (fun k => ∫ x, ‖F k x‖) := by
    refine .of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_) bb
    rw [fnorm]; apply mul_le_of_le_one_right (norm_nonneg _)
    have v : K k≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
    linarith
  let G := fun (k : ℕ×ℕ) (y : ℝ) => A k*((g k.1 y*conj (g k.2 y))*(cauchyWeight y:ℂ))
  have gn (k : ℕ×ℕ) (y : ℝ) : ‖G k y‖=‖A k‖*cauchyWeight y := by simp [G,gnorm,abs_of_nonneg (wk y)]
  have gI (k : ℕ×ℕ) : Integrable (G k) := by
    exact (cauchyWeight_integrable.const_mul ‖A k‖).mono' (by dsimp [G,g,cauchyWeight]; fun_prop) (.of_forall fun y => (gn k y).le)
  have gf (k : ℕ×ℕ) : (∫ y, G k y) = A k*(K k:ℂ) := by
    have eq (y : ℝ) : g k.1 y*conj (g k.2 y) = Complex.exp (((freq k.2-freq k.1)*y:ℝ)*I) := by
      simp only [g,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,←Complex.exp_add]
      congr 1; push_cast; ring
    simp only [G,eq,integral_const_mul,cauchy_character,K,abs_sub_comm (freq k.2)]
  have ff (k : ℕ×ℕ) : (∫ x, F k x)= A k*((K k/2:ℝ):ℂ) := by
    simp only [F,integral_const_mul,integral_complex_ofReal,(causal_overlap _ _).2,K]
  have lhs (x : ℝ) : ((‖∑' n, b n*((if freq n<x then Real.exp (freq n-x) else 0 : ℝ):ℂ)‖^2:ℝ):ℂ) =
      ∑' k, F k x := by
    change ((‖∑' n, b n*(causal (freq n) x:ℂ)‖^2:ℝ):ℂ)=_
    rw [quadratic_sum b _ hb (fun n => by simpa [abs_of_nonneg (causal_nonneg _ _)] using causal_le_one (freq n) x)]
    exact tsum_congr fun k => by simp [F,A]
  have rhs (y : ℝ) : ((‖boundarySeries b freq y‖^2*cauchyWeight y:ℝ):ℂ)=∑' k, G k y := by
    change ((‖∑' n, b n*g n y‖^2*cauchyWeight y:ℝ):ℂ)=_
    rw [Complex.ofReal_mul,quadratic_sum b (fun n => g n y) hb (by simp [gnorm]),←tsum_mul_right]
    exact tsum_congr fun k => by dsimp [G,A]; ring
  have fi : Integrable (fun x => ∑' k, F k x) := by
    refine ⟨by fun_prop (disch := exact fun k => (fI k).1), ?_⟩
    apply (lintegral_mono (fun x => eNorm_tsum_le_tsum_eNorm (f := fun k => F k x))).trans_lt
    rw [lintegral_tsum (fun k => (fI k).1.eNorm)]
    have agg (k : ℕ×ℕ) : (∫⁻ x, ‖F k x‖ₑ) = ‖∫ x, ‖F k x‖‖ₑ := by
      dsimp [eNorm]
      rw [lintegral_coe_eq_integral _ (fI k).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
        Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg (F k x)))]
      simp only [coe_nnNorm]
    simp_rw [agg]
    exact (ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 fsum.abs)).lt_top
  refine ⟨fi.re.congr (.of_forall fun x => by exact congrArg Complex.re (lhs x).symm), ?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,←integral_complex_ofReal,←integral_complex_ofReal]
  simp_rw [lhs,rhs]
  rw [←integral_tsum_of_summable_integral_norm fI fsum,←integral_tsum_of_summable_integral_norm gI (by simpa only [gn,integral_const_mul,cauchyWeight_mass,mul_one] using bb),←tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [ff,gf]; push_cast; ring
theorem mellin_prefix_energy (b : ℕ → ℂ) (freq : ℕ → ℝ) (hb : Summable fun n => ‖b n‖) :
    2*(∫ x : ℝ, ‖∑' n, b n*((if freq n<x then Real.exp (freq n-x) else 0 : ℝ):ℂ)‖^2) =
    ∫ y : ℝ, ‖boundarySeries b freq y‖^2*cauchyWeight y := by
  exact (mellin_prefix_pair b freq hb).2

theorem mellin_prefix_integrable (b : ℕ → ℂ) (freq : ℕ → ℝ) (hb : Summable fun n => ‖b n‖) :
    Integrable (fun x : ℝ => ‖∑' n, b n*((if freq n<x then Real.exp (freq n-x) else 0 : ℝ):ℂ)‖^2) := (mellin_prefix_pair b freq hb).1
end MR2016
