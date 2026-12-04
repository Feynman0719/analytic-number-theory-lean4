import MR3Mertens

noncomputable section
set_option autoImplicit false
open Set Filter
namespace MR2016

def primeMassUpTo (L : ℝ) : ℝ := ∑ p ∈ primes (cutoff L) 0 L, (p:ℝ)⁻¹

private lemma mass_mono : Monotone primeMassUpTo := by
  intro u v huv
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun p hp => primes_mem.mpr ⟨(primes_mem.mp hp).1,(primes_mem.mp hp).2.1,
      (primes_mem.mp hp).2.2.trans (Real.exp_le_exp.mpr huv)⟩) (by intros; positivity)

private lemma mass_split {u v : ℝ} (hp : 0≤u) (huv : u≤v) :
    primeMassUpTo v = primeMassUpTo u + ∑ p ∈ primes (cutoff v) u v, (p:ℝ)⁻¹ := by
  unfold primeMassUpTo
  rw [←Finset.sum_union]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_union,primes_mem]
    constructor
    · intro h
      by_cases h' : (p:ℝ)≤Real.exp u
      · exact Or.inl ⟨h.1,h.2.1,h'⟩
      · exact Or.inr ⟨h.1,lt_of_not_ge h',h.2.2⟩
    · rintro (h|h)
      · exact ⟨h.1,h.2.1,h.2.2.trans (Real.exp_le_exp.mpr huv)⟩
      · exact ⟨h.1,(Real.exp_le_exp.mpr hp).trans_lt h.2.1,h.2.2⟩
  · apply Finset.disjoint_left.mpr
    intro p h₁ h₂
    exact (not_lt_of_ge (primes_mem.mp h₁).2.2) (primes_mem.mp h₂).2.1

/-- Global upper Mertens estimate, obtained by iterating the quantitative block estimate. -/
theorem prime_mass_upper : ∃ C : ℝ, ∀ L : ℝ, 2≤L → primeMassUpTo L ≤ Real.log L+C := by
  obtain ⟨K,hK,h⟩ := mertens_mr_block
  let b : ℝ := 49/64
  have bpos : 0<b := by norm_num [b]
  have shrink := (tendsto_rpow_atTop (by norm_num [b] : 0<1-b)).eventually_ge_atTop 2
  have large := (tendsto_rpow_atTop bpos).eventually_ge_atTop 2
  have little := (isLittleO_log_rpow_atTop bpos).bound (show 0<1/(4*(K+1)) by positivity)
  obtain ⟨D,hD⟩ := eventually_atTop.mp (h.and (shrink.and (large.and (little.and (eventually_ge_atTop (4:ℝ)))) ))
  let C := primeMassUpTo (max D 4)+1/Real.log 2
  refine ⟨C,fun L hl => ?_⟩
  suffices aux : ∀ n : ℕ, ∀ L : ℝ, ⌈L⌉₊=n → 2≤L → primeMassUpTo L - Real.log L + 1/Real.log L ≤ C by
    have hi := aux _ L rfl hl
    have pos := Real.log_pos (show 1<L by linarith)
    linarith [one_div_pos.mpr pos]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s sn hs
    have sp : 0<s := by linarith
    have sl := Real.log_pos (show 1<s by linarith)
    by_cases sd : s<D
    · have m := mass_mono (sd.le.trans (le_max_left D 4))
      have r := one_div_le_one_div_of_le (Real.log_pos (by norm_num : (1:ℝ)<2))
        (Real.log_le_log (by norm_num) hs)
      dsimp [C]; linarith
    obtain ⟨hm,hsh,hbig,hlit,hs4⟩ := hD s (le_of_not_gt sd)
    let u := s^b
    change 2≤u at hbig
    have up : 0<u := by linarith
    have prod : s^(1-b)*u=s := by dsimp [u]; rw [←Real.rpow_add sp]; simp
    have shr : 2*u ≤ s := by simpa only [prod] using mul_le_mul_of_nonneg_right hsh up.le
    have idx : ⌈u⌉₊ < n := by
      rw [←sn]
      have a := Nat.ceil_lt_add_one up.le
      have q := Nat.le_ceil s
      exact_mod_cast (show (⌈u⌉₊:ℝ)<⌈s⌉₊ by linarith)
    have prev := ih _ idx u rfl hbig
    change |(∑ p ∈ primes (cutoff s) u s, (p:ℝ)⁻¹)-(15/64)*Real.log s|≤K/u at hm
    have hu : Real.log u=b*Real.log s := Real.log_rpow sp _
    have small : K/u ≤ (1/4)/Real.log s := by
      rw [div_le_div_iff₀ up sl]
      change ‖Real.log s‖ ≤ 1/(4*(K+1))*‖u‖ at hlit
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos sl,abs_of_pos up,one_div,←div_eq_inv_mul,le_div_iff₀ (by positivity : 0<4*(K+1))] at hlit
      nlinarith
    have savings : (1/4)/Real.log s + 1/Real.log s ≤ 1/Real.log u := by
      rw [hu]; dsimp [b]; field_simp; linarith
    rw [mass_split up.le (by linarith)]
    dsimp [b] at hu
    linarith [(abs_le.mp hm).2]
end MR2016
