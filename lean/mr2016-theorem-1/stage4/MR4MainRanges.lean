import MR4BlockGrowth

noncomputable section
set_option autoImplicit false
open Filter Finset Complex MeasureTheory
namespace MR2016

lemma main_cont (B : List (ℝ × ℝ)) (X : ℝ) (hx : 0<X) (f : ℕ → ℝ) :
    Continuous (fun t => mainPoly X t B f) :=
  dirBlock_continuous (dyadicNaturals X) (fun n => (sift B f n:ℂ))
    (fun n h => Nat.cast_pos.mp (hx.trans_le ((mem_dyadic _ hx.le n).mp h).1))

/-- The main polynomial of Proposition 1 on the initial part of the frequency interval. -/
theorem proposition_one_low : ∃ C : ℝ, 0<C ∧ ∀ (X T η : ℝ) (P Q : ℕ → ℝ) (J : ℕ),
    let L := Real.log X
    2≤X → 1≤L → 0<η → η<1/6 → 0<J → 1≤Real.log (Q 1) → Real.log (Q J)≤Real.sqrt L →
    (∀ j, 1≤j → j≤J → 0<P j ∧ P j≤Q j) →
    (∀ j : ℕ, 2≤j → j≤J → 8*Real.log (Q (j-1))+16*Real.log j≤η/(j:ℝ)^2*Real.log (P j)) →
    L^((1:ℝ)/15)≤T → T≤L^((1:ℝ)/12) → ∀ f, PositiveMultiplicative f →
    (∫ t in L^((1:ℝ)/15)..T, ‖mainPoly X t (paperBlocks J P Q) f‖^2) ≤ C*L^(-(1/50):ℝ) := by
  obtain ⟨D,dp,block⟩ := block_count_loss
  obtain ⟨M,mp,save⟩ := main_pointwise 1
  refine ⟨D*M^2,by positivity,?_⟩
  intro X T η P Q J L hx L1 ep eu jp q1 qJ pos gap low high f hf
  let B := paperBlocks J P Q
  let a := L^((1:ℝ)/15)
  have Lp : 0<L := by linarith
  have xp : 0<X := by linarith
  have sqrtle : Real.sqrt L≤L := by rw [Real.sqrt_le_iff]; exact ⟨Lp.le,by nlinarith [sq_nonneg (L-1)]⟩
  have grow := block P Q η J ep eu jp q1 pos gap
  have lq : 0≤Real.log (Q J) := zero_le_one.trans grow.1
  have counts : (2^B.length:ℝ)^2≤D*L^((1:ℝ)/100) :=
    grow.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow lq (qJ.trans sqrtle) (by norm_num)) dp.le)
  have tX : T≤X^(1:ℝ) := by
    rw [Real.rpow_one]
    have l := Real.log_le_sub_one_of_pos xp
    exact high.trans ((Real.rpow_le_rpow_of_exponent_le L1 (by norm_num : (1:ℝ)/12≤1)).trans (by rw [Real.rpow_one]; dsimp [L]; linarith))
  let V := 2^B.length*M*L^(-(1/16):ℝ)
  have bound (t : ℝ) (ht : t∈Set.Icc a T) : ‖mainPoly X t B f‖^2≤V^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact save B X t hx ((Real.rpow_le_rpow_of_exponent_le L1 (by norm_num : (1:ℝ)/16≤1/15)).trans ht.1) (ht.2.trans tX) f hf
  have integ := intervalIntegral.integral_mono_on (μ := volume) low (((main_cont B X xp f).norm.pow 2).intervalIntegrable _ _) intervalIntegrable_const bound
  rw [intervalIntegral.integral_const,smul_eq_mul] at integ
  apply integ.trans
  have len : T-a≤L^((1:ℝ)/12) := by dsimp [a]; linarith [Real.rpow_pos_of_pos Lp ((1:ℝ)/15)]
  have qpow : (L^(-(1/16):ℝ))^2=L^(-(1/8):ℝ) := by rw [←Real.rpow_mul_natCast Lp.le]; congr 1; norm_num
  calc
    _ ≤ L^((1:ℝ)/12)*V^2 := mul_le_mul_of_nonneg_right len (sq_nonneg V)
    _ = (2^B.length:ℝ)^2*(L^((1:ℝ)/12)*M^2*L^(-(1/8):ℝ)) := by dsimp [V]; rw [mul_pow,mul_pow,qpow]; ring
    _ ≤ (D*L^((1:ℝ)/100))*(L^((1:ℝ)/12)*M^2*L^(-(1/8):ℝ)) := mul_le_mul_of_nonneg_right counts (by positivity)
    _ = (D*M^2)*L^((1:ℝ)/100+1/12-1/8) := by rw [sub_eq_add_neg,Real.rpow_add Lp,Real.rpow_add Lp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)) (by positivity)

/-- The whole-interval mean value estimate, uniform in the number of sieve conditions. -/
theorem main_trivial_mean : ∃ C : ℝ, 0<C ∧ ∀ (X H T : ℝ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ),
    0<X → 0≤H → H≤T → PositiveMultiplicative f →
    (∫ t in H..T, ‖mainPoly X t B f‖^2) ≤ C*(T/X+1) := by
  obtain ⟨D,dp,mean⟩ := dirBlock_mean
  refine ⟨4*(D+1),by positivity,?_⟩
  intro X H T B f xp hn ht hf
  let S := dyadicNaturals X
  have sub : S ⊆ Finset.Icc 1 ⌊2*X⌋₊ := fun n h => Finset.mem_Icc.mpr
    ⟨Nat.cast_pos.mp (xp.trans_le ((mem_dyadic _ xp.le n).mp h).1),(Finset.mem_Icc.mp h).2⟩
  let c := fun n : ℕ => (sift B f n:ℂ)
  have m := mean S c _ sub H T ht
  apply m.trans
  have mass : (∑ n ∈ S, ‖c n‖^2/(n:ℝ)^2) ≤ 2/X := by
    have tail := block_divisor_tail ∅ (by simp) S X xp (fun n h => ((mem_dyadic _ xp.le n).mp h).1)
    simp only [blockDivisors,Finset.filter_empty,Finset.card_empty,pow_zero,Finset.prod_empty,mul_one] at tail
    apply le_trans _ tail
    refine Finset.sum_le_sum fun n h => div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    dsimp [c]; rw [Complex.norm_real,Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (sift_bounded B f hf (Finset.mem_Icc.mp (sub h)).1) 2).trans_eq (one_pow _)
  have fac : T-H+D*(⌊2*X⌋₊:ℝ)≤T+D*(2*X) := by linarith [mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0≤2*X)) dp.le]
  have tp := hn.trans ht
  apply (mul_le_mul fac mass (Finset.sum_nonneg fun n _ => by positivity) (by positivity)).trans
  field_simp
  nlinarith [mul_nonneg dp.le tp]
/-- For high T the ordinary mean already yields the stated Proposition 1 error. -/
theorem proposition_one_high : ∃ C : ℝ, 0<C ∧ ∀ X T p q η : ℝ, 1≤X → 1≤p → p≤q → 1≤Real.log q →
    0≤η → η≤1/6 → X/q^((5:ℝ)/6)≤T → (Real.log X)^((1:ℝ)/15)≤T →
    ∀ (B : List (ℝ × ℝ)) (f : ℕ → ℝ), PositiveMultiplicative f →
    (∫ t in (Real.log X)^((1:ℝ)/15)..T, ‖mainPoly X t B f‖^2) ≤
      C*(T*q/X+1)*((Real.log q)^((1:ℝ)/3)/p^((1:ℝ)/6-η)+(Real.log X)^(-(1/50):ℝ)) := by
  obtain ⟨D,dp,mean⟩ := main_trivial_mean
  refine ⟨2*D,by positivity,?_⟩
  intro X T p q η x1 p1 pq ql ep eu hi lo B f hf
  have xp : 0<X := zero_lt_one.trans_le x1
  have qp : 0<q := zero_lt_one.trans_le (p1.trans pq)
  have q1 := p1.trans pq
  have pp : 0<p := zero_lt_one.trans_le p1
  have tp : 0≤T := (div_pos xp (Real.rpow_pos_of_pos qp _)).le.trans hi
  have e : q^(-(1/6):ℝ)≤(Real.log q)^((1:ℝ)/3)/p^((1:ℝ)/6-η) := by
    have r : p^((1:ℝ)/6-η)≤q^((1:ℝ)/6) :=
      (Real.rpow_le_rpow pp.le pq (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le q1 (by linarith))
    rw [Real.rpow_neg qp.le,←one_div]
    exact div_le_div₀ (Real.rpow_nonneg (zero_le_one.trans ql) _) (Real.one_le_rpow ql (by norm_num)) (Real.rpow_pos_of_pos pp _) r
  have ge : 1≤T/X*q^((5:ℝ)/6) := by
    have h := (div_le_iff₀ (Real.rpow_pos_of_pos qp _)).mp hi
    calc _ = X/X := (div_self xp.ne').symm
         _ ≤ (T*q^((5:ℝ)/6))/X := by gcongr
         _ = _ := by ring
  have factor : T/X+1≤2*(T*q/X+1)*q^(-(1/6):ℝ) := by
    have a1 := Real.one_le_rpow q1 (by norm_num : (0:ℝ)≤5/6)
    have qq : q*q^(-(1/6):ℝ)=q^((5:ℝ)/6) := by
      conv_lhs => lhs; rw [←Real.rpow_one q]
      rw [←Real.rpow_add qp]; norm_num
    have nn := Real.rpow_pos_of_pos qp (-(1/6):ℝ)
    have tw := mul_le_mul_of_nonneg_left a1 (div_nonneg tp xp.le)
    rw [show 2*(T*q/X+1)*q^(-(1/6):ℝ)=2*(T/X*(q*q^(-(1/6):ℝ))+q^(-(1/6):ℝ)) by ring,qq]
    linarith
  have lx := Real.log_nonneg (by linarith : 1≤X)
  apply (mean X _ T B f xp (Real.rpow_nonneg lx _) lo hf).trans
  apply (mul_le_mul_of_nonneg_left factor dp.le).trans
  rw [show D*(2*(T*q/X+1)*q^(-(1/6):ℝ))=2*D*(T*q/X+1)*q^(-(1/6):ℝ) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [Real.rpow_nonneg lx (-(1/50):ℝ)]
end MR2016
