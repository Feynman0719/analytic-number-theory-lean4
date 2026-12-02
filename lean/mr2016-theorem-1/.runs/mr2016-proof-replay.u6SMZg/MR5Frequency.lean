import MR4Bounded

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
namespace MR2016

/-- Both positive-frequency terms of the Parseval bound, uniformly in every
tail height.  The product X/(h*T) is the normalization in Lemma 14. -/
theorem parseval_frequency_budget {η : ℝ} (ep : 0<η) (eu : η<1/6) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ (P Q : ℕ → ℝ) (J : ℕ), SectionTwo X η P Q J →
    ∀ f : ℕ → ℝ, PositiveMultiplicative f → ∀ h : ℝ, Q 1≤h →
    let U := X/h
    let l := (Real.log X)^((1:ℝ)/15)
    l≤U → ∀ T : ℝ, U≤T →
    (∫ t in l..U, ‖mainPoly X t (paperBlocks J P Q) f‖^2) +
      U/T*(∫ t in T..2*T, ‖mainPoly X t (paperBlocks J P Q) f‖^2) ≤
      C*((Real.log (Q 1))^((1:ℝ)/3)/(P 1)^((1:ℝ)/6-η)+(Real.log X)^(-(1/50):ℝ)) := by
  obtain ⟨C,cp,M⟩ := section_eight_proposition_one ep eu
  refine ⟨5*C,by positivity,?_⟩
  filter_upwards [M,eventually_ge_atTop (1:ℝ)] with X M x1
  intro P Q J s f hf h qh U l lu T ut
  let E := (Real.log (Q 1))^((1:ℝ)/3)/(P 1)^((1:ℝ)/6-η)+(Real.log X)^(-(1/50):ℝ)
  let g := fun t => ‖mainPoly X t (paperBlocks J P Q) f‖^2
  have pq := s.endpoints 1 le_rfl (by have := s.nonempty; omega)
  have qp := zero_lt_one.trans_le (pq.1.trans pq.2)
  have en : 0≤E := by
    have := Real.log_nonneg (pq.1.trans pq.2)
    have := Real.log_nonneg x1
    have := zero_lt_one.trans_le pq.1
    dsimp [E]; positivity
  have hp := qp.trans_le qh
  have xp := zero_lt_one.trans_le x1
  have up : 0<U := div_pos xp hp
  have tp := up.trans_le ut
  have qu : U*Q 1/X = Q 1/h := by dsimp [U]; field_simp
  have qratio := (div_le_one hp).mpr qh
  have first := M P Q J s f hf U up.le
  change (∫ t in l..U,g t)≤ C*(U*Q 1/X+1)*E at first
  rw [qu] at first
  have b1 := first.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : Q 1/h+1≤2) cp.le) en)
  have cont : Continuous g := (main_cont _ X xp f).norm.pow 2
  have mid := intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (μ := volume) l T) (cont.intervalIntegrable (μ := volume) T (2*T))
  have low := intervalIntegral.integral_nonneg (μ := volume) (lu.trans ut) (f := g) (fun t _ => sq_nonneg _)
  have tail := M P Q J s f hf (2*T) (by positivity)
  change (∫ t in l..2*T,g t)≤ C*(2*T*Q 1/X+1)*E at tail
  have b2 := mul_le_mul_of_nonneg_left (show (∫ t in T..2*T,g t)≤ C*(2*T*Q 1/X+1)*E by linarith only [mid,low,tail]) (div_nonneg up.le tp.le)
  have norm : U/T*(C*(2*T*Q 1/X+1)*E)=C*E*(2*(Q 1/h)+U/T) := by dsimp [U]; field_simp
  rw [norm] at b2
  have b3 := b2.trans (mul_le_mul_of_nonneg_left (by linarith [(div_le_one tp).mpr ut] : 2*(Q 1/h)+U/T≤3) (mul_nonneg cp.le en))
  change (∫ t in l..U,g t)+U/T*(∫ t in T..2*T,g t) ≤ 5*C*E
  linarith only [b1,b3]
end MR2016
