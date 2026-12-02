import MR3Mertens

noncomputable section
set_option autoImplicit false
open Set Filter
namespace MR2016

/-- The full squared pretentious distance for a real-valued coefficient function. -/
def primeDistance (X : ℝ) (f : ℕ → ℝ) (α : ℝ) : ℝ :=
  ∑ p ∈ primes (cutoff (Real.log X)) 0 (Real.log X),
    (p:ℝ)⁻¹*(1-f p*Real.cos (α*Real.log p))

lemma distance_primes {X : ℝ} (hX : 0<X) {p : ℕ} :
    p ∈ primes (cutoff (Real.log X)) 0 (Real.log X) ↔ p.Prime ∧ (p:ℝ)≤X := by
  rw [primes_mem,Real.exp_zero,Real.exp_log hX]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by exact_mod_cast h.1.one_lt,h.2⟩⟩

private lemma term_nonneg {p : ℕ} {a θ : ℝ} (ha : |a|≤1) :
    0≤(p:ℝ)⁻¹*(1-a*Real.cos θ) := by
  apply mul_nonneg (by positivity)
  have h := mul_le_mul ha (Real.abs_cos_le_one θ) (abs_nonneg _) (by norm_num)
  rw [←abs_mul,one_mul] at h
  linarith [le_abs_self (a*Real.cos θ)]

lemma primeDistance_nonneg (X α : ℝ) (f : ℕ → ℝ) (hf : ∀ p, p.Prime → |f p|≤1) :
    0≤primeDistance X f α := Finset.sum_nonneg fun p hp =>
  term_nonneg (hf p (Finset.mem_filter.mp hp).2.1)

/-- Absolute constants, with a threshold allowed to depend only on the frequency exponent A. -/
theorem full_distance_bound : ∃ K : ℝ, 0≤K ∧ ∀ A : ℝ, 0≤A → ∀ᶠ X : ℝ in atTop,
    ∀ α : ℝ, 1≤|α| → |α|≤X^A → ∀ f : ℕ → ℝ, (∀ p, p.Prime → |f p|≤1) →
      (285/4096:ℝ)*Real.log (Real.log X) - K/(Real.log X)^((49:ℝ)/64) ≤ primeDistance X f α := by
  obtain ⟨B,hB,mass⟩ := mertens_mr_block
  obtain ⟨C,hC,osc⟩ := section_three_distance
  refine ⟨(19/64)*B+(21/64)*C,by positivity,?_⟩
  intro A hA
  filter_upwards [Real.tendsto_log_atTop.eventually mass,osc A hA,eventually_gt_atTop (1:ℝ)] with X hm ho hX
  intro α hl hu f hf
  let L := Real.log X
  let l := L^((49:ℝ)/64)
  let P := primes (cutoff L) l L
  have lp : 0<l := Real.rpow_pos_of_pos (Real.log_pos hX) _
  have sub : P ⊆ primes (cutoff L) 0 L := by
    intro p hp
    obtain ⟨hn,hp,hj,ht⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hn,hp,lp.trans hj,ht⟩
  have block := ho α hl hu f (fun p hp => hf p (Finset.mem_filter.mp hp).2.1)
  have incl : (∑ p ∈ P, (p:ℝ)⁻¹*(1-f p*Real.cos (α*Real.log p))) ≤ primeDistance X f α :=
    Finset.sum_le_sum_of_subset_of_nonneg sub fun p hp _ => term_nonneg (hf p (Finset.mem_filter.mp hp).2.1)
  change |(∑ p ∈ P, (p:ℝ)⁻¹) - (15/64)*Real.log L| ≤ B/l at hm
  change (19/64:ℝ)*(∑ p ∈ P, (p:ℝ)⁻¹)-(21/64)*(C/l) ≤ _ at block
  apply le_trans _ (block.trans incl)
  change (285/4096:ℝ)*Real.log L-((19/64)*B+(21/64)*C)/l ≤ _
  rw [add_div,mul_div_assoc,mul_div_assoc]
  linarith [(abs_le.mp hm).1]

def minDistance (X : ℝ) (f : ℕ → ℝ) (t T : ℝ) : ℝ :=
  sInf ((fun v => primeDistance X f (t+v)) '' Icc (-T) T)

lemma minDistance_attained (X : ℝ) (f : ℕ → ℝ) (t T : ℝ) (hT : 0≤T) :
    ∃ v ∈ Icc (-T) T, minDistance X f t T = primeDistance X f (t+v) := by
  have c : Continuous (fun v => primeDistance X f (t+v)) := by unfold primeDistance; fun_prop
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (show -T ≤ T by linarith)) c.continuousOn
  refine ⟨v,hv,?_⟩
  exact (show IsLeast ((fun w => primeDistance X f (t+w)) '' Icc (-T) T) _ from
    ⟨⟨v,hv,rfl⟩,fun _ ⟨w,hw,e⟩ => e ▸ hm hw⟩).csInf_eq

end MR2016
