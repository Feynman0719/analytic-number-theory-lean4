import MR5RealDistance

noncomputable section
set_option autoImplicit false
open Set Finset Filter
namespace MR2016

private lemma harmonic_mass (l t : ℝ) : |harmonic 0 l t|≤primeMassUpTo l := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum; intro p _
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg p : 0≤(p:ℝ)),←one_div]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)

private lemma slow_cos {a b t : ℝ} (an : 0≤a) (tb : |t| *b≤1) :
    harmonic a b (2*t) ≤ harmonic a b t := by
  apply Finset.sum_le_sum; intro p m
  have l := (Finset.mem_filter.mp m).2.2
  let u := t*Real.log p
  have un : |u|≤1 := by
    rw [show |u|=|t| *Real.log p by dsimp [u]; rw [abs_mul,abs_of_nonneg (an.trans l.1.le)]]
    exact (mul_le_mul_of_nonneg_left l.2 (abs_nonneg t)).trans tb
  have pos : 0≤Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp un).1,Real.pi_gt_three],by linarith [(abs_le.mp un).2,Real.pi_gt_three]⟩
  rw [show 2*t*Real.log p=2*u by dsimp [u]; ring,Real.cos_two_mul]
  apply div_le_div_of_nonneg_right _ (by positivity); change 2*Real.cos u^2-1≤Real.cos u
  nlinarith only [mul_nonneg (sub_nonneg.mpr (Real.cos_le_one u)) (by linarith : 0≤2*Real.cos u+1)]

/-- Uniform real-coefficient dichotomy on polynomial-logarithmic heights.
The error from primes below exp(L^(1/1000)) is explicit. -/
theorem real_distance_uniform : ∃ K : ℝ, 0<K ∧ ∀ᶠ X : ℝ in atTop,
    let L := Real.log X
    ∀ t : ℝ, |t|≤2*L^2 → ∀ f : ℕ → ℝ, (∀ p, p.Prime → |f p|≤1) →
    primeDistance X f 0/4-Real.log L/1000-K ≤ primeDistance X f t := by
  obtain ⟨B,bp,H⟩ := harmonic_any_upper
  obtain ⟨N,hn⟩ := eventually_atTop.mp H
  obtain ⟨C,mass⟩ := prime_mass_upper
  let K := 2*|C|+4*B+1
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have ev := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).bound (by norm_num : (0:ℝ)<1/4)
  filter_upwards [Real.tendsto_log_atTop.eventually ev,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).comp Real.tendsto_log_atTop).eventually_ge_atTop (max 10 N),
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with X v big L2
  intro L t tu f hf
  let a := L^((1:ℝ)/1000)
  change max 10 N≤a at big
  have a10 := (le_max_left 10 N).trans big
  have aN := (le_max_right 10 N).trans big
  have lp : 0<L := by change 2≤L at L2; linarith
  have L1 : 1≤L := by change 2≤L at L2; linarith
  have ap : 0<a := by linarith
  have lg := Real.log_nonneg L1
  change ‖Real.log L‖≤(1/4)*‖a‖ at v
  rw [Real.norm_of_nonneg lg,Real.norm_of_nonneg ap.le] at v
  have height : 4*L^2≤Real.exp a := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (by norm_num) (pow_pos lp 2).ne',Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have aL : a≤L := (Real.rpow_le_rpow_of_exponent_le L1 (by norm_num : (1:ℝ)/1000≤1)).trans_eq (Real.rpow_one _)
  have diff : harmonic 0 L (2*t)-harmonic 0 L t ≤ 2*primeMassUpTo a+4*B := by
    rw [harmonic_add ap.le aL (u := 2*t),harmonic_add ap.le aL (u := t)]
    have small1 := (abs_le.mp (harmonic_mass a (2*t))).2
    have small2 := (abs_le.mp (harmonic_mass a t)).1
    by_cases z : t=0
    · subst t; simp; linarith [(harmonic_mass a 0).trans' (abs_nonneg _)]
    have tp := abs_pos.mpr z
    by_cases slow : |t| *L≤1
    · linarith [slow_cos (a := a) ap.le slow]
    let m := max a (1/|t|)
    have am : a≤ m := le_max_left ..
    have ml : m≤L := max_le aL ((div_le_iff₀ tp).mpr (by linarith [lt_of_not_ge slow]))
    have pre : harmonic a m (2*t)≤harmonic a m t := by
      by_cases lo : 1/|t|≤a
      · have e : m=a := max_eq_left lo
        rw [e]
        have nil : primes (cutoff a) a a=∅ := by ext p; simp [primes]
        simp [harmonic,nil]
      · apply slow_cos ap.le
        rw [show m=1/|t| from max_eq_right (le_of_not_ge lo)]; field_simp; rfl
    have mp := ap.trans_le am
    have bd (s : ℝ) (sp : s≠0) (hs : |t|≤|s|) (su : |s|≤4*L^2) : |harmonic m L s|≤2*B := by
      apply (hn m (aN.trans am) L s ml sp (su.trans (height.trans (Real.exp_le_exp.mpr am)))).trans
      rw [div_le_iff₀ mp]
      have k := (one_div_le_one_div_of_le tp hs).trans (le_max_right a (1/|t|))
      change 1/|s|≤ m at k
      nlinarith only [mul_le_mul_of_nonneg_left k bp.le,mul_le_mul_of_nonneg_left (show 1≤ m by linarith) bp.le]
    have one := abs_le.mp (bd t z le_rfl (by linarith [sq_nonneg L]))
    have two := abs_le.mp (bd (2*t) (mul_ne_zero (by norm_num) z) (by rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]; linarith) (by rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]; linarith))
    rw [harmonic_add am ml (u := t),harmonic_add am ml (u := 2*t)]
    linarith only [small1,small2,one.1,two.2,pre]
  have size := mass a (by linarith)
  rw [show Real.log a=((1:ℝ)/1000)*Real.log L from Real.log_rpow lp _] at size
  have result := untwisted_distance_penalty X t f hf
  change _+(harmonic 0 L t-harmonic 0 L (2*t))/3≤_ at result
  dsimp [K]; linarith only [result,diff,size,le_abs_self C,abs_nonneg C,lg,bp]
end MR2016
