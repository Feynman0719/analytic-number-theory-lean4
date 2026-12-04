import MR4Cardinality
import MR4BlockGrowth

noncomputable section
set_option autoImplicit false
open Finset Filter Complex
namespace MR2016

/-- The large-value contribution on p. 1042 with the factor H²(log X)²
already paid. The upper bound on the number of samples is proved internally. -/
theorem section_eight_three_large_values : ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop,
    let L := Real.log X
    let H := L^((1:ℝ)/48)
    ∀ b : ℝ, L^((47:ℝ)/48)-1≤b → b≤L/Real.log L →
    ∀ (P Q : ℕ → ℝ) (J : ℕ) (η : ℝ), 0<η → η<1/6 → 0<J → 1≤Real.log (Q 1) →
    Real.log (Q J)≤Real.sqrt L → (∀ j, 1≤j → j≤J → 0<P j ∧ P j≤Q j) →
    (∀ j : ℕ, 2≤j → j≤J → 8*Real.log (Q (j-1))+16*Real.log j≤η/(j:ℝ)^2*Real.log (P j)) →
    ∀ (D : Finset ℕ) (lo hi : ℝ) (f : ℕ → ℝ), PositiveMultiplicative f →
    (∀ p ∈ D, p.Prime ∧ b≤Real.log p ∧ Real.log p≤b+1/H) →
    ∀ S : Finset ℝ, (∀ t ∈ S, L^((1:ℝ)/15)≤t ∧ t≤X ∧ L^(-(100:ℝ))≤‖dirBlock D (fun p => (f p:ℂ)) t‖) →
    (∀ t ∈ S, ∀ v ∈ S, t≠v → 1≤|t-v|) →
    (H*L)^2*(∑ t ∈ S, ‖dirBlock D (fun p => (f p:ℂ)) t*
      cofactorPoly (X/Real.exp b) lo hi t (paperBlocks J P Q) f‖^2) ≤ C*L^(-(1/50):ℝ) := by
  obtain ⟨K,kp,cell⟩ := section_eight_three_large_cell
  obtain ⟨D,dp,grow⟩ := block_count_loss
  refine ⟨4*K*D,by positivity,?_⟩
  have ev : ∀ᶠ L : ℝ in atTop, 2≤Real.log L ∧ 2≤L^((47:ℝ)/48) ∧ 2≤L^((1:ℝ)/48) ∧ 8*L^((1:ℝ)/48)≤L^((47:ℝ)/48) := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2,(tendsto_rpow_atTop (by norm_num : (0:ℝ)<47/48)).eventually_ge_atTop 2,
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/48)).eventually_ge_atTop 2,
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<46/48)).eventually_ge_atTop 8,eventually_ge_atTop (1:ℝ)] with L a b c d e
    refine ⟨a,b,c,?_⟩
    rw [show (47:ℝ)/48=46/48+1/48 by norm_num,Real.rpow_add (by linarith : 0<L)]
    exact mul_le_mul_of_nonneg_right d (by positivity)
  filter_upwards [cell,auxiliary_large_card,Real.tendsto_log_atTop.eventually ev,Real.tendsto_log_atTop.eventually_ge_atTop 1] with X cell card ev l1
  intro L H b bl bu P Q J η ηp ηu jp q1 qJ pos gap F lo hi f hf mem S large sep
  change 1≤L at l1
  change 2≤Real.log L ∧ 2≤L^((47:ℝ)/48) ∧ 2≤H ∧ 8*H≤L^((47:ℝ)/48) at ev
  obtain ⟨ll,pow2,h2,h8⟩ := ev
  have lp : 0<L := by linarith
  have Hp : 0<H := by linarith
  have lb : L^((47:ℝ)/48)/2≤b := by linarith
  have bp : 0<b := by linarith
  have bhalf := bu.trans (div_le_div_of_nonneg_left lp.le (by norm_num : (0:ℝ)<2) ll)
  have bL : b≤L := by linarith
  have hmax : H≤Real.exp (b/4) := by linarith [Real.add_one_le_exp (b/4)]
  have prime (p : ℕ) (h : p∈F) : p.Prime ∧ Real.exp b≤(p:ℝ) ∧ (p:ℝ)≤2*Real.exp b := by
    have pp : 0<(p:ℝ) := Nat.cast_pos.mpr (mem p h).1.pos
    have up : 1/H≤1/2 := one_div_le_one_div_of_le (by norm_num) h2
    have exp2 : Real.exp (1/2)≤2 := by
      have v := Real.add_one_le_exp (-(1/2:ℝ)); rw [Real.exp_neg] at v
      have hh := (le_div_iff₀ (Real.exp_pos (1/2))).mp (show (1/2:ℝ)≤1/Real.exp (1/2) by simpa only [one_div] using (by linarith : (1/2:ℝ)≤(Real.exp (1/2))⁻¹)); linarith
    refine ⟨(mem p h).1,(Real.le_log_iff_exp_le pp).mp (mem p h).2.1,?_⟩
    apply ((Real.log_le_iff_le_exp pp).mp (mem p h).2.2).trans
    rw [Real.exp_add,mul_comm]; exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr up).trans exp2) (Real.exp_pos _).le
  have hcard := card b bl bL F (fun p => (f p:ℂ)) prime (fun p h => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hf.2.2 p (mem p h).1.pos)
    S (fun t h => ⟨by rw [abs_of_nonneg (by linarith [(large t h).1,Real.rpow_pos_of_pos lp ((1:ℝ)/15)])]; exact (large t h).2.1,(large t h).2.2⟩) sep
  have E := cell b H bp bl bhalf (by linarith) hmax F (paperBlocks J P Q) lo hi f hf mem S
    (fun t h => ⟨(large t h).1,(large t h).2.1⟩) sep hcard
  have G := grow P Q η J ηp ηu jp q1 pos gap
  have sqrtle : Real.sqrt L≤L := by rw [Real.sqrt_le_iff]; exact ⟨lp.le,by nlinarith [sq_nonneg (L-1)]⟩
  have size := G.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans G.1) (qJ.trans sqrtle) (by norm_num : (0:ℝ)≤1/100)) dp.le)
  apply (mul_le_mul_of_nonneg_left E (sq_nonneg _)).trans
  apply le_trans _ (show 4*K*D*L^((1:ℝ)/48+2+1/100-1/8-2*(47/48))≤_ from
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le l1 (by norm_num)) (by positivity))
  have den : (L^((47:ℝ)/48)/2)^2≤b^2 := pow_le_pow_left₀ (by positivity) lb 2
  calc
    _ ≤ (H*L)^2*(K*(D*L^((1:ℝ)/100))*L^(-(1/8):ℝ)/(H*(L^((47:ℝ)/48)/2)^2)) := by gcongr
    _ = _ := by
      have half : 0<L^((47:ℝ)/48)/2 := by positivity
      dsimp [H]
      rw [Real.rpow_sub lp,Real.rpow_sub lp,Real.rpow_add lp,Real.rpow_add lp,Real.rpow_two,
        Real.rpow_neg lp.le,show (2:ℝ)*(47/48)=(47/48)*((2:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast lp.le]
      field_simp; norm_num
end MR2016
