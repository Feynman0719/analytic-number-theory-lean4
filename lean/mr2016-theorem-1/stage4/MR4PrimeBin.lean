import MR4SieveMask
import MR3PrimeWindow

noncomputable section
set_option autoImplicit false
open Finset Set MeasureTheory
namespace MR2016

/-- An interval can meet a prime's averaging window only within one window width
of its left endpoint. Integrating the Stage 3 density bounds the prime mass. -/
theorem prime_interval_mass : ∃ K : ℝ, 0<K ∧ ∀ (a d : ℝ), 0≤a → a≤d →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ a≤(p:ℝ) ∧ (p:ℝ)≤d) →
    (∑ p ∈ P, Real.log p) ≤ K*(d-a+d^((3:ℝ)/4)/4) := by
  classical
  obtain ⟨K,kp,H⟩ := prime_window_density
  refine ⟨K,kp,?_⟩
  intro a d ap ad P hp
  let w := d^((3:ℝ)/4)/4
  let J := Set.Icc (a-w) d
  have wp : 0≤w := by dsimp [w]; positivity [ap.trans ad]
  let F := fun (p:ℕ) => (primeWindow p).indicator (fun _ => ArithmeticFunction.vonMangoldt p/primeWidth p)
  have fi (p : ℕ) : Integrable (F p) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ico
    exact integrableOn_const measure_Ico_lt_top.ne
  have mass (p : ℕ) (h : p∈P) : ∫ y in J, F p y = Real.log p := by
    have sub : primeWindow p ⊆ J := by
      intro y hy
      obtain ⟨lo,up⟩ := hy
      have width : primeWidth p≤w := by
        apply div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) (hp p h).2.2 (by norm_num)) (by norm_num)
      exact ⟨by linarith [(hp p h).2.1],up.le.trans (hp p h).2.2⟩
    have pos : 0<primeWidth p := by have hpos : 0<(p:ℝ) := Nat.cast_pos.mpr (hp p h).1.pos; dsimp [primeWidth]; positivity
    dsimp only [F]; rw [integral_indicator (show MeasurableSet (primeWindow p) from measurableSet_Ico),Measure.restrict_restrict (show MeasurableSet (primeWindow p) from measurableSet_Ico),inter_eq_left.mpr sub,setIntegral_const,smul_eq_mul]
    rw [primeWindow,Real.volume_real_Ico_of_le (by linarith),sub_sub_cancel,ArithmeticFunction.vonMangoldt_apply_prime (hp p h).1]; field_simp
  calc
    _ = ∫ y in J, ∑ p ∈ P, F p y := by
      rw [integral_finsetSum P (fun p _ => (fi p).integrableOn)]
      exact Finset.sum_congr rfl fun p h => (mass p h).symm
    _ ≤ ∫ _y in J, K := by
      apply setIntegral_mono_on (integrable_finsetSum P (fun p _ => (fi p).integrableOn)) (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro y _
      apply le_trans _ (H (P.sup id) y)
      apply Finset.sum_le_sum_of_subset_of_nonneg (fun p h => Finset.mem_Icc.mpr ⟨(hp p h).1.pos,Finset.le_sup (f := id) h⟩)
      intro p _ _; exact Set.indicator_nonneg (fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by dsimp [primeWidth]; positivity)) y
    _ = _ := by rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by linarith : a-w≤d)]; dsimp [w]; ring

/-- The reciprocal-square mass in a narrow logarithmic prime bin. -/
theorem fine_prime_mass : ∃ C : ℝ, 0<C ∧ ∀ b H : ℝ, 0<b → 1≤H → H≤Real.exp (b/4) →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ b≤Real.log p ∧ Real.log p≤b+1/H) →
    (∑ p ∈ P, 1/(p:ℝ)^2) ≤ C/(H*b*Real.exp b) := by
  obtain ⟨K,kp,M⟩ := prime_interval_mass
  refine ⟨K*(Real.exp 1+Real.exp 1),by positivity,?_⟩
  intro b H bp h1 hu P hp
  have hpos : 0<H := by linarith
  let a := Real.exp b
  let d := Real.exp (b+1/H)
  have ad : a≤d := Real.exp_le_exp.mpr (by linarith [one_div_pos.mpr hpos])
  have pm (p : ℕ) (h : p∈P) : p.Prime ∧ a≤(p:ℝ) ∧ (p:ℝ)≤d := by
    have pp : 0<(p:ℝ) := Nat.cast_pos.mpr (hp p h).1.pos
    exact ⟨(hp p h).1,(Real.le_log_iff_exp_le pp).mp (hp p h).2.1,(Real.log_le_iff_le_exp pp).mp (hp p h).2.2⟩
  have hdelta : 1/H≤1 := (div_le_one hpos).mpr h1
  have D : d-a≤a*Real.exp 1/H := by
    have e := Real.add_one_le_exp (-(1/H))
    rw [Real.exp_neg] at e
    have epos := Real.exp_pos (1/H)
    have hh := (le_div_iff₀ epos).mp (show -(1/H)+1≤1/Real.exp (1/H) by simpa [one_div] using e)
    have delta := Real.exp_le_exp.mpr hdelta
    have e1 : Real.exp (1/H)-1≤Real.exp 1*(1/H) := by nlinarith only [hh,mul_le_mul_of_nonneg_right delta (by positivity : (0:ℝ)≤1/H)]
    dsimp [a,d]; rw [Real.exp_add]; convert mul_le_mul_of_nonneg_left e1 (Real.exp_pos b).le using 1 <;> ring
  have width : d^((3:ℝ)/4)/4 ≤ a*Real.exp 1/H := by
    have lhs : d^((3:ℝ)/4)*H ≤ a*Real.exp 1 := calc
      _ ≤ d^((3:ℝ)/4)*Real.exp (b/4) := by gcongr
      _ = Real.exp ((b+1/H)*(3/4)+b/4) := by dsimp [d]; rw [←Real.exp_mul,Real.exp_add]
      _ ≤ _ := by dsimp [a]; rw [←Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
    rw [le_div_iff₀ hpos]; nlinarith [mul_nonneg (show 0≤d^((3:ℝ)/4) by positivity [Real.exp_pos (b+1/H)]) hpos.le]
  have mass := (M _ _ (Real.exp_pos _).le ad P pm).trans (mul_le_mul_of_nonneg_left (add_le_add D width) kp.le)
  have est : (∑ p ∈ P, 1/(p:ℝ)^2)*(b*a^2) ≤ ∑ p ∈ P, Real.log p := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun p h => ?_
    have pp : 0<(p:ℝ) := Nat.cast_pos.mpr (hp p h).1.pos
    have asq := pow_le_pow_left₀ (Real.exp_pos _).le (pm p h).2.1 2
    calc
      _ = b*a^2/(p:ℝ)^2 := by ring
      _ ≤ b := (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left asq bp.le)
      _ ≤ _ := (hp p h).2.1
  have apos := Real.exp_pos b
  apply (le_div_iff₀ (by positivity)).mpr
  have big := est.trans mass
  have reduced := (mul_le_mul_iff_of_pos_right apos).mp (show (∑ p ∈ P, 1/(p:ℝ)^2)*(H*b*Real.exp b)*a ≤ K*(Real.exp 1+Real.exp 1)*a by
    convert mul_le_mul_of_nonneg_right big hpos.le using 1 <;> dsimp [a] <;> field_simp)
  exact reduced
end MR2016
