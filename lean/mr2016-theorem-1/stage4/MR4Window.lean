import MR4Classes

noncomputable section
set_option autoImplicit false
open Finset Set MeasureTheory Filter Complex
namespace MR2016

theorem exceptional_main_mean {η : ℝ} (ep : 0<η) (eu : η<1/6) : ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (T : ℝ) (P Q : ℕ → ℝ) (J : ℕ), SectionTwo X η P Q J → 4≤Real.log (P 1) →
    2≤firstScale η (P 1) (Q 1) → 0≤T → T≤X → ∀ f : ℕ → ℝ, PositiveMultiplicative f →
    ∀ U : Set ℝ, MeasurableSet U → U⊆Set.Ioc ((Real.log X)^((1:ℝ)/15)) T →
    U⊆frequencyClass (paperGood η P Q f) J 0 →
    (∫ t in U, ‖mainPoly X t (paperBlocks J P Q) f‖^2)≤C*(Real.log X)^(-(1/50):ℝ) := by
  obtain ⟨A,ap,aux⟩ := exceptional_aux_mean ep eu
  obtain ⟨D,dp,remove⟩ := remove_aux_mean
  refine ⟨2*A+D,by positivity,?_⟩
  filter_upwards [aux,remove,Real.tendsto_log_atTop.eventually_ge_atTop 2] with X aux remove l2
  intro T P Q J s p4 h2 tp tx f hf U mu sub bad
  let L := Real.log X
  have l1 : 1≤L := by dsimp [L]; linarith
  have lp := zero_lt_one.trans_le l1
  let st := s
  have j := s.nonempty
  have pq := st.pq le_rfl j
  have q1 := p4.trans (Real.log_le_log pq.1 pq.2)
  have hJ : 2≤paperScale η P Q J := by
    have j1 : (1:ℝ)≤J := by exact_mod_cast j
    exact h2.trans (le_mul_of_one_le_left (by linarith : 0≤firstScale η (P 1) (Q 1)) (by nlinarith : 1≤(J:ℝ)^2))
  have big := aux P Q J (paperScale η P Q J) T j (by linarith) (st.qmax j le_rfl)
    (fun _ il iu => st.pq il iu) (fun i il iu => s.lowerGap i il (by omega))
    (st.last_lower p4 ep l1) hJ (st.scales l1 p4 ep eu j le_rfl).1 tp tx (fun p hp r hr inside => by
      obtain ⟨i,il,iu,rfl⟩ := mem_paperBlocks.mp hr
      have hz := ((mem_intervalPrimes (Real.exp_pos _).le).mp hp).2.1
      have gt : Real.sqrt L < L^((47:ℝ)/48) := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_lt_rpow_of_exponent_lt (by dsimp [L]; linarith) (by norm_num)
      have qq := (Real.log_le_iff_le_exp ((st.pq il iu).1.trans_le (st.pq il iu).2)).mp (st.qmax il iu)
      exact (lt_of_le_of_lt qq (Real.exp_lt_exp.mpr gt)).not_ge (hz.trans inside.2))
    f hf U mu sub (fun t ht => not_regular (by simpa [frequencyClass,paperGood] using bad ht))
  have small := remove T tp tx (paperBlocks J P Q) f hf U mu (fun t ht => ⟨by linarith [(sub ht).1,Real.rpow_pos_of_pos lp ((1:ℝ)/15)],(sub ht).2⟩)
  linarith

/-- Sum over all regular and exceptional frequencies. The finite cover uses
the first passing block, and the inverse-square block losses sum uniformly in J. -/
theorem proposition_one_window {η : ℝ} (ep : 0<η) (eu : η<1/6) : ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (T : ℝ) (P Q : ℕ → ℝ) (J : ℕ), SectionTwo X η P Q J → 4≤Real.log (P 1) →
    2≤firstScale η (P 1) (Q 1) → (Real.log X)^((1:ℝ)/15)≤T → T≤X →
    ∀ f : ℕ → ℝ, PositiveMultiplicative f →
    (∫ t in (Real.log X)^((1:ℝ)/15)..T, ‖mainPoly X t (paperBlocks J P Q) f‖^2) ≤
      C*(1+T*Q 1/X)*(1/firstScale η (P 1) (Q 1)+(Real.log X)^(-(1/50):ℝ)) := by
  obtain ⟨A,ap,regular⟩ := paper_regular_mean ep eu
  obtain ⟨D,dp,exc⟩ := exceptional_main_mean ep eu
  refine ⟨2*A+D,by positivity,?_⟩
  filter_upwards [exc,eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with X exc x1 l1
  intro T P Q J s p4 h2 t0 tx f hf
  let L := Real.log X
  let U := Set.Ioc (L^((1:ℝ)/15)) T
  let g := fun t => ‖mainPoly X t (paperBlocks J P Q) f‖^2
  let G := paperGood η P Q f
  let V := frequencyClass G J
  let d := L^(-(1/50):ℝ)
  let H := firstScale η (P 1) (Q 1)
  let E := 1+T*Q 1/X
  have xp := zero_lt_one.trans_le x1
  have lp : 0<L := zero_lt_one.trans_le l1
  have tp := (Real.rpow_pos_of_pos lp ((1:ℝ)/15)).le.trans t0
  have pq := s.pq le_rfl s.nonempty
  have qp := pq.1.trans_le pq.2
  have hp : 0<H := by change 2≤H at h2; linarith
  have en : 1≤E := by dsimp [E]; linarith [div_nonneg (mul_nonneg tp qp.le) xp.le]
  have dn : 0≤d := Real.rpow_nonneg lp.le _
  have mG {i : ℕ} (il : 1≤ i) (iu : i≤J) : MeasurableSet (G i) :=
    measurable_regular _ _ _ _ _ ((s.pq il iu).1.trans_le (s.pq il iu).2).le f
  have mV (i : ℕ) (hi : i∈Finset.range (J+1)) : MeasurableSet (V i) := by
    have lim := Finset.mem_range.mp hi
    by_cases a : i=0
    · simpa [V,frequencyClass,a] using (mG s.nonempty le_rfl).compl
    by_cases b : i=1
    · simpa [V,frequencyClass,a,b] using mG le_rfl s.nonempty
    simpa [V,frequencyClass,a,b] using (mG (by omega : 1≤ i) (by omega : i≤J)).inter (mG (by omega : 1≤ i-1) (by omega : i-1≤J)).compl
  have mU : MeasurableSet U := measurableSet_Ioc
  have gi : IntegrableOn g U := ((main_cont _ X xp f).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  let I := Finset.Icc 1 J
  have partition : Finset.range (J+1)=insert 0 I := by ext i; simp [I]; omega
  have h0 : 0∉I := by simp [I]
  have bound := finite_cover (Finset.range (J+1)) U V g mU mV gi (fun _ => sq_nonneg _) (fun t _ => frequency_cover G s.nonempty t)
  rw [partition,Finset.sum_insert h0] at bound
  have exc0 := exc T P Q J s p4 h2 tp tx f hf (U∩V 0) (mU.inter (mV 0 (Finset.mem_range.mpr (by omega)))) inter_subset_left inter_subset_right
  have each (j : ℕ) (hj : j∈I) : (∫ t in U∩V j,g t) ≤ A*E/H*(1/(j:ℝ)^2) := by
    obtain ⟨jl,ju⟩ := Finset.mem_Icc.mp hj
    exact regular X T P Q J s xp l1 tp p4 h2 f hf j jl ju (U∩V j) (mU.inter (mV j (Finset.mem_range.mpr (by omega))))
      (fun t ht => ⟨by linarith [ht.1.1,Real.rpow_pos_of_pos lp ((1:ℝ)/15)],ht.1.2⟩) inter_subset_right
  have sum := Finset.sum_le_sum each
  rw [←Finset.mul_sum] at sum
  have allReg := sum.trans (mul_le_mul_of_nonneg_left (sum_inverse_sq J) (by dsimp [E,H]; positivity))
  rw [intervalIntegral.integral_of_le t0]
  apply bound.trans ((add_le_add exc0 allReg).trans ?_)
  change D*d+A*E/H*2 ≤ (2*A+D)*E*(1/H+d)
  have ep' := zero_le_one.trans en
  nlinarith only [mul_nonneg (mul_nonneg dp.le ep') (one_div_pos.mpr hp).le,
    mul_nonneg (mul_nonneg ap.le ep') dn,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left en dp.le) dn,
    show A*E/H=A*E*(1/H) by ring]
end MR2016
