import MR4Window

noncomputable section
set_option autoImplicit false
open Finset Set MeasureTheory Filter Complex
namespace MR2016

lemma empty_first_block (X t : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (jl : 1≤J) (q2 : Q 1<2) (f : ℕ → ℝ) :
    mainPoly X t (paperBlocks J P Q) f=0 := by
  have hr := mem_paperBlocks.mpr (show ∃ j : ℕ, 1≤j ∧ j≤J ∧ (P j,Q j)=(P 1,Q 1) from ⟨1,le_rfl,jl,rfl⟩)
  have eq (n : ℕ) : sift (paperBlocks J P Q) f n=0 := by
    have z : primeCountIn (P 1) (Q 1) n=0 := by
      unfold primeCountIn; apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨h,_,u⟩ := Finset.mem_filter.mp hp
      have pr := Nat.prime_of_mem_primeFactors h
      exact q2.not_ge ((by exact_mod_cast pr.two_le : (2:ℝ)≤p).trans u)
    have no : meetsBlocks (paperBlocks J P Q) n≠true := by
      intro h; have k := (List.all_eq_true.mp h) _ hr
      change decide (0<primeCountIn (P 1) (Q 1) n)=true at k
      simp [z] at k
    simp [sift,no]
  simp [mainPoly,dyadicF,eq]

/-- Matomäki–Radziwiłł (2016), §8 Proposition 1 (Annals p. 1037).
Both the implied constant and the threshold for X depend only on η. -/
theorem section_eight_proposition_one {η : ℝ} (ep : 0<η) (eu : η<1/6) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ (P Q : ℕ → ℝ) (J : ℕ), SectionTwo X η P Q J →
    ∀ (f : ℕ → ℝ), PositiveMultiplicative f → ∀ T : ℝ, 0≤T →
    (∫ t in (Real.log X)^((1:ℝ)/15)..T, ‖mainPoly X t (paperBlocks J P Q) f‖^2) ≤
    C*(T*Q 1/X+1)*((Real.log (Q 1))^((1:ℝ)/3)/(P 1)^((1:ℝ)/6-η)+(Real.log X)^(-(1/50):ℝ)) := by
  obtain ⟨A,ap,window⟩ := proposition_one_window ep eu
  obtain ⟨D,dp,triv⟩ := main_trivial_mean
  obtain ⟨K,kp,high⟩ := proposition_one_high
  let B := 2+Real.exp 4/(Real.log 2)^((1:ℝ)/3)
  have lg2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have B2 : 2≤B := by dsimp [B]; linarith [div_pos (Real.exp_pos 4) (Real.rpow_pos_of_pos lg2 ((1:ℝ)/3))]
  let C := A+D*B+K
  refine ⟨C,by dsimp [C]; nlinarith [mul_nonneg dp.le (by linarith : 0≤B)],?_⟩
  filter_upwards [window,eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with X win x1 l1
  intro P Q J s f hf T tp
  let p := P 1
  let q := Q 1
  let L := Real.log X
  let H := firstScale η p q
  let R := (Real.log q)^((1:ℝ)/3)/p^((1:ℝ)/6-η)+L^(-(1/50):ℝ)
  let E := T*q/X+1
  let F := fun t => mainPoly X t (paperBlocks J P Q) f
  have xp := zero_lt_one.trans_le x1
  have pq := s.endpoints 1 le_rfl (by have := s.nonempty; omega)
  change 1≤p ∧ p≤q at pq
  have pp := zero_lt_one.trans_le pq.1
  have q1 := pq.1.trans pq.2
  have qp := zero_lt_one.trans_le q1
  have lp := zero_lt_one.trans_le l1
  have lg := Real.log_nonneg q1
  have hbase := Real.rpow_pos_of_pos pp ((1:ℝ)/6-η)
  have b0 : 0<B := by linarith
  have dn : 0≤L^(-(1/50):ℝ) := Real.rpow_nonneg lp.le _
  have rn : 0≤R := by dsimp [R]; positivity
  have en : 0≤E := by dsimp [E]; positivity
  have ca : A≤C := by dsimp [C]; nlinarith only [mul_nonneg dp.le b0.le,kp.le]
  have ck : K≤C := by dsimp [C]; nlinarith only [mul_nonneg dp.le b0.le,ap.le]
  have cd : D*B≤C := by dsimp [C]; linarith
  have cn := ap.le.trans ca
  change (∫ t in L^((1:ℝ)/15)..T, ‖F t‖^2)≤C*E*R
  by_cases t0 : L^((1:ℝ)/15)≤T
  swap
  · rw [intervalIntegral.integral_symm]
    exact (neg_nonpos.mpr (intervalIntegral.integral_nonneg (le_of_not_ge t0) (fun t _ => sq_nonneg _))).trans (mul_nonneg (mul_nonneg cn en) rn)
  by_cases q2 : 2≤q
  swap
  · have zero (t : ℝ) : F t=0 := empty_first_block X t P Q J s.nonempty (lt_of_not_ge q2) f
    simp_rw [zero]; simpa using mul_nonneg (mul_nonneg cn en) rn
  have logq : 0<Real.log q := lg2.trans_le (Real.log_le_log (by norm_num) q2)
  have den := Real.rpow_pos_of_pos logq ((1:ℝ)/3)
  have hp : 0<H := div_pos hbase den
  have inv : 1/H=(Real.log q)^((1:ℝ)/3)/p^((1:ℝ)/6-η) := by dsimp [H,firstScale]; rw [one_div,inv_div]
  have hr : 1/H≤R := by dsimp [R]; linarith only [inv,dn]
  have trivial (hb : H≤B) : (∫ t in L^((1:ℝ)/15)..T, ‖F t‖^2)≤C*E*R := by
    have bound := triv X (L^((1:ℝ)/15)) T (paperBlocks J P Q) f xp (Real.rpow_nonneg lp.le _) t0 hf
    have fac : T/X+1≤E := by dsimp [E]; gcongr; exact le_mul_of_one_le_right tp q1
    have gain : 1≤B*R := calc
      _ = H*(1/H) := by field_simp
      _ ≤ _ := mul_le_mul hb hr (one_div_pos.mpr hp).le b0.le
    apply bound.trans ((mul_le_mul_of_nonneg_left fac dp.le).trans ?_)
    calc
      D*E ≤ D*E*(B*R) := le_mul_of_one_le_right (mul_nonneg dp.le en) gain
      _ = D*B*E*R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cd en) rn
  by_cases p4 : 4≤Real.log p
  swap
  · apply trivial
    have sm : p≤Real.exp 4 := (Real.log_le_iff_le_exp pp).mp (le_of_not_ge p4)
    have top := (Real.rpow_le_rpow_of_exponent_le pq.1 (by linarith : (1:ℝ)/6-η≤1)).trans ((Real.rpow_one _).le.trans sm)
    have lower := Real.rpow_le_rpow lg2.le (Real.log_le_log (by norm_num) q2) (by norm_num : (0:ℝ)≤1/3)
    change p^((1:ℝ)/6-η)/(Real.log q)^((1:ℝ)/3)≤B
    apply (div_le_div₀ (Real.exp_pos _).le top (Real.rpow_pos_of_pos lg2 _) lower).trans
    dsimp [B]; linarith
  by_cases h2 : 2≤H
  swap
  · exact trivial ((le_of_not_ge h2).trans B2)
  by_cases tx : T≤X
  · have b := win T P Q J s p4 h2 t0 tx f hf
    change _≤A*(1+T*q/X)*(1/H+L^(-(1/50):ℝ)) at b
    rw [inv,add_comm 1 (T*q/X)] at b
    exact b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ca en) rn)
  · have big := high X T p q η x1 pq.1 pq.2 (by linarith [Real.log_le_log pp pq.2]) ep.le eu.le
      ((div_le_self xp.le (Real.one_le_rpow q1 (by norm_num : (0:ℝ)≤5/6))).trans (le_of_not_ge tx))
      t0 (paperBlocks J P Q) f hf
    exact big.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ck en) rn)
end MR2016
