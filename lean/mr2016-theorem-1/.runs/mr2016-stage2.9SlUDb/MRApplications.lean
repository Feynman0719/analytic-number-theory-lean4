import Scales
import Primal

noncomputable section
set_option autoImplicit false
open Complex Real Set Filter
open scoped Topology ComplexConjugate
namespace MR2016

lemma primes_mem {p : ℕ} {l h : ℝ} :
    p ∈ primes (cutoff h) l h ↔ p.Prime ∧ Real.exp l < p ∧ (p:ℝ) ≤ Real.exp h := by
  simp only [primes,cutoff,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨_,hp,hl,hh⟩
    have x : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
    exact ⟨hp,(Real.lt_log_iff_exp_lt x).mp hl,(Real.log_le_iff_le_exp x).mp hh⟩
  · rintro ⟨hp,hl,hh⟩
    have x : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
    exact ⟨Nat.le_floor hh,hp,(Real.lt_log_iff_exp_lt x).mpr hl,(Real.log_le_iff_le_exp x).mpr hh⟩

private lemma covers {A L : ℝ} (ha : 0≤A) (hl : 1≤L) :
    8*Real.exp (A*L) ≤ height (A+16) L := by
  have h := Real.add_one_le_exp (16*L)
  have e : 1≤Real.exp (A*L) := Real.one_le_exp (mul_nonneg ha (by linarith))
  rw [height,add_mul,Real.exp_add]
  nlinarith [mul_nonneg (sub_nonneg.mpr e) (show 0≤Real.exp (16*L)-8 by linarith)]

private lemma nonprime_nonneg (n : ℕ) : 0≤nonprime n := by
  unfold nonprime; split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]

/-- The two sharp prime cosine sums in the real-valued distance argument.
Both have an absolute O(1/log y) bound, uniformly up to each fixed X^A. -/
theorem section_three : ∃ K : ℝ, 0<K ∧ ∀ A : ℝ, 0≤A → ∀ᶠ X : ℝ in atTop,
    ∀ α : ℝ, 1≤|α| → |α|≤X^A →
      let L := Real.log X
      let lo := L^((49:ℝ)/64)
      |harmonic lo L (2*α)|≤K/lo ∧ |harmonic lo L (4*α)|≤K/lo := by
  obtain ⟨a,C,ha,h8,hC,est⟩ := two_prime_harmonics
  let K := (endpointCost+2*poleSize 0+1)/mollMass + ∑' n, nonprime n
  have ep : 0≤endpointCost := by unfold endpointCost; have := cheb_pos; positivity
  have pp : 0≤poleSize 0 := by unfold poleSize; positivity
  have kp : 0<K := add_pos_of_pos_of_nonneg
    (div_pos (by linarith) mollMass_pos) (tsum_nonneg nonprime_nonneg)
  refine ⟨K,kp,?_⟩
  intro A hA
  have hk : 16≤A+16 := by linarith
  have H := scale_absorb a C (A+16) (49/64) 0 ha h8 hC hk
    (by norm_num [widthPower]) (by norm_num) (by norm_num [widthPower])
  filter_upwards [Real.tendsto_log_atTop.eventually H,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℝ)] with X hx hL px
  intro α hα hxα
  let L := Real.log X
  let lo := L^((49:ℝ)/64)
  let U := height (A+16) L
  have pl : 0<lo := Real.rpow_pos_of_pos (by linarith : 0<Real.log X) _
  have ub : lo≤L := (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (49:ℝ)/64≤1)).trans_eq (Real.rpow_one _)
  have hh := height_lower hk hL
  have hU : 1≤U := by dsimp [U,L]; linarith
  have cover := covers hA hL
  rw [Real.rpow_def_of_pos px,mul_comm (Real.log X) A] at hxα
  obtain ⟨h2,h4⟩ := est U lo L α hU pl ub hα (by dsimp [U,L]; linarith)
  have en := (localError_mono (lo := lo) ha hC hU (le_refl L)).1
  change L*Real.exp (L^(0:ℝ))*localError a C U lo L≤1 at hx
  rw [Real.rpow_zero] at hx
  have e1 : (L-lo)*localError a C U lo L≤1 := by
    apply le_trans _ hx
    apply mul_le_mul_of_nonneg_right _ en
    have hh' := Real.one_le_exp (by norm_num : (0:ℝ)≤1)
    nlinarith [mul_le_mul_of_nonneg_left hh' (pl.le.trans ub)]
  have bd : harmonicBound a C U lo L≤K/lo := by
    rw [harmonicBound,div_eq_inv_mul K lo]
    dsimp only [K]; gcongr
    exact mollMass_pos.le
  exact ⟨h2.trans bd,h4.trans bd⟩

private lemma minus_phase (t : ℝ) {p : ℕ} (hp : p.Prime) :
    conj (phase t p) = (p:ℂ)^(-(t:ℂ)*I) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero),←Complex.natCast_log,
    phase,←Complex.exp_conj]
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]; congr 1; ring

/-- The prime-supported large sieve on the blocks and sparse sets of §8.3,
with the original negative phase p^(-it) and arbitrary complex coefficients. -/
theorem section_eight_three : ∃ K : ℝ, 0<K ∧ ∀ A : ℝ, 0≤A → ∀ᶠ X : ℝ in atTop,
    let L := Real.log X
    ∀ b : ℝ, L^((47:ℝ)/48)-1 ≤ b → b≤L →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ b≤Real.log p ∧ Real.log p≤b+1) →
    ∀ S : Finset ℝ, (∀ t ∈ S, |t|≤X^A) →
      (∀ t ∈ S, ∀ v ∈ S, t≠v → 1≤|t-v|) → (S.card:ℝ)≤Real.exp (L^((1:ℝ)/8)) →
    ∀ z : ℕ → ℂ,
      ∑ t ∈ S, ‖∑ p ∈ P, z p*(p:ℂ)^(-(t:ℂ)*I)‖^2 ≤
        K*(Real.exp b/b)*∑ p ∈ P, ‖z p‖^2 := by
  obtain ⟨a,C,ha,h8,hC,est⟩ := prime_halasz
  let K := Real.exp (1/4)*(poleSize 0*rowConst+1)
  have rp : 0≤poleSize 0*rowConst := by unfold poleSize rowConst; positivity
  refine ⟨K,mul_pos (Real.exp_pos _) (by linarith),?_⟩
  intro A hA
  have hk : 16≤A+16 := by linarith
  have H := scale_absorb a C (A+16) (31/32) (1/8) ha h8 hC hk
    (by norm_num [widthPower]) (by norm_num) (by norm_num [widthPower])
  have gap : ∀ᶠ L : ℝ in atTop, 2*L^((31:ℝ)/32) ≤ L^((47:ℝ)/48) := by
    filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop
      (by norm_num : 0<(47:ℝ)/48-31/32)).eventually_ge_atTop 2] with L hL hh
    rw [show (47:ℝ)/48 = (47/48-31/32)+31/32 by ring,Real.rpow_add (by linarith : 0<L)]
    gcongr
  filter_upwards [Real.tendsto_log_atTop.eventually (H.and gap),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℝ)] with X hx hL px
  let L := Real.log X
  let lo := L^((31:ℝ)/32)
  let U := height (A+16) L
  have lp : 1≤lo := Real.one_le_rpow hL (by norm_num)
  dsimp only
  intro b hb hb' P hp S diam sep card z
  have low : lo≤b := by linarith [hx.2]
  have bp : 0<b := by linarith
  have hh := height_lower hk hL
  have hU : 1≤U := by dsimp [U,L]; linarith
  have cover : 8*X^A≤U := by simpa only [Real.rpow_def_of_pos px,mul_comm A, U,L] using covers hA hL
  let c := fun p => conj (z p)
  have hv := est U b hU bp.le P (fun p h => (hp p h).1) S (fun t ht v hv => by
    have ee := abs_sub t v
    linarith [diam t ht,diam v hv]) sep c
  have e (t : ℝ) : ‖primePoly P c t‖ = ‖∑ p ∈ P, z p*(p:ℂ)^(-(t:ℂ)*I)‖ := by
    rw [←Complex.norm_conj (primePoly P c t)]
    apply congrArg norm
    simp only [primePoly,map_sum,map_mul,c,RingHomCompTriple.comp_apply]
    exact Finset.sum_congr rfl fun p h => congrArg (z p * ·) (minus_phase t (hp p h).1)
  simp only [e,c,Complex.norm_conj] at hv
  have en := (localError_mono (lo := lo) ha hC hU (le_refl L)).1
  have he := local_error_le ha hC hU low hb'
  have xe := hx.1
  change L*Real.exp (L^((1:ℝ)/8))*localError a C U lo L≤1 at xe
  have he' : (S.card:ℝ)*(Real.exp (-b)*vkError a C U b)≤1 := by
    apply le_trans _ xe
    apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
    apply mul_le_mul_of_nonneg_right _ en
    exact card.trans (le_mul_of_one_le_left (Real.exp_pos _).le hL)
  have err : (S.card:ℝ)*vkError a C U b≤Real.exp b := by
    rw [Real.exp_neg] at he'
    calc _ = Real.exp b*((S.card:ℝ)*((Real.exp b)⁻¹*vkError a C U b)) := by field_simp
         _ ≤ _ := (mul_le_mul_of_nonneg_left he' (Real.exp_pos _).le).trans_eq (mul_one _)
  have row : poleSize b*rowConst+S.card*vkError a C U b≤Real.exp b*(poleSize 0*rowConst+1) := by
    have pe : poleSize b = Real.exp b*poleSize 0 := by simp only [poleSize,add_zero,Real.exp_add]; ring
    rw [pe,mul_add,mul_one,mul_assoc]
    exact add_le_add le_rfl err
  have weights : (∑ p ∈ P, ‖z p‖^2/(Real.log p*Real.exp (-(b-Real.log p)^2/4))) ≤
      (Real.exp (1/4)/b)*∑ p ∈ P, ‖z p‖^2 := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum
    intro p h
    have ⟨_,lb,ub⟩ := hp p h
    have sq : (b-Real.log p)^2≤1^2 := sq_le_sq' (by linarith) (by linarith)
    have bd := mul_le_mul lb (Real.exp_le_exp.mpr (by nlinarith : -(1/4 : ℝ)≤ -(b-Real.log p)^2/4))
      (Real.exp_pos _).le (bp.le.trans lb)
    rw [←mul_one_div, mul_comm (Real.exp (1/4)/b)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [one_div]
    calc
      _ ≤ (b/Real.exp (1/4))⁻¹ := inv_anti₀ (div_pos bp (Real.exp_pos _)) (by simpa only [div_eq_mul_inv,Real.exp_neg] using bd)
      _ = _ := inv_div ..
  apply hv.trans
  calc
    _ ≤ ((Real.exp (1/4)/b)*∑ p ∈ P, ‖z p‖^2)*(Real.exp b*(poleSize 0*rowConst+1)) :=
      mul_le_mul_of_nonneg_left row (Finset.sum_nonneg fun p h => by
        exact div_nonneg (sq_nonneg _) (mul_nonneg (bp.le.trans (hp p h).2.1) (Real.exp_pos _).le))
        |>.trans (mul_le_mul_of_nonneg_right weights (mul_nonneg (Real.exp_pos _).le (by linarith)))
    _ = _ := by dsimp [K]; ring

end MR2016
