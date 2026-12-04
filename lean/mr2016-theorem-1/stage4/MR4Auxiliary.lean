import MR4SmallValues
import MR4LargeValues
import MR4RegularMain
import MR4Grid

noncomputable section
set_option autoImplicit false
open Finset Set MeasureTheory Filter Complex
namespace MR2016

theorem exceptional_aux_mean {η : ℝ} (ep : 0<η) (eu : η<1/6) : ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop,
    let L := Real.log X
    let a := Real.exp (L^((47:ℝ)/48))
    let z := Real.exp (L/Real.log L)
    ∀ (P Q : ℕ → ℝ) (J : ℕ) (h T : ℝ), 0<J → 1≤Real.log (Q 1) →
    Real.log (Q J)≤Real.sqrt L → (∀ j, 1≤j → j≤J → 0<P j ∧ P j≤Q j) →
    (∀ j : ℕ, 2≤j → j≤J → 8*Real.log (Q (j-1))+16*Real.log j≤η/(j:ℝ)^2*Real.log (P j)) →
    (8/η)*Real.log L≤Real.log (P J)-1 → 2≤h → h≤Real.exp (Real.sqrt L) → 0≤T → T≤X →
    (∀ p ∈ intervalPrimes a z, ∀ r ∈ paperBlocks J P Q, ¬(r.1≤(p:ℝ) ∧ (p:ℝ)≤r.2)) →
    ∀ (f : ℕ → ℝ), PositiveMultiplicative f → ∀ U : Set ℝ, MeasurableSet U → U⊆Set.Ioc (L^((1:ℝ)/15)) T →
    (∀ t ∈ U, ∃ r ∈ binSet (P J) (Q J) h, Real.exp (-(mrAlpha η J)*((r:ℝ)/h))≤‖binPoly (P J) (Q J) h f r t‖) →
    (∫ t in U, ‖mainPoly X t ((a,z)::paperBlocks J P Q) f‖^2)≤C*L^(-(1/50):ℝ) := by
  classical
  obtain ⟨A,ap,large⟩ := section_eight_three_large_values
  obtain ⟨D,dp,small⟩ := section_eight_three_small_values ep eu
  obtain ⟨K,kp,extract⟩ := main_bin_restriction
  refine ⟨8*(A+D)+4*K,by positivity,?_⟩
  filter_upwards [large,small,Real.tendsto_log_atTop.eventually_ge_atTop 2,
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/48)).comp Real.tendsto_log_atTop).eventually_ge_atTop 2,eventually_ge_atTop (1:ℝ)] with X big tiny l2 lg h2 x1
  intro L a z P Q J h T jp q1 qJ pos gap low hJ hh tp tx out f hf U mU sub fail
  let H := L^((1:ℝ)/48)
  let B := paperBlocks J P Q
  let G := H*L
  let d := L^(-(1/50):ℝ)
  change 2≤L at l2
  change 1≤Real.log L at lg
  change 2≤H at h2
  have L1 : 1≤L := by linarith
  have lp : 0<L := by linarith
  have xp : 0<X := zero_lt_one.trans_le x1
  have hp : 0<H := by linarith
  have gp : 0<G := mul_pos hp lp
  have dn : 0≤d := Real.rpow_nonneg lp.le _
  have az := Real.exp_pos (L^((47:ℝ)/48))
  have zz := Real.exp_pos (L/Real.log L)
  have z1 : 1≤z := Real.one_le_exp (div_nonneg lp.le (by linarith))
  have hL : H≤L := (Real.rpow_le_rpow_of_exponent_le L1 (by norm_num : (1:ℝ)/48≤1)).trans_eq (Real.rpow_one _)
  have hx : H≤X := hL.trans (by dsimp [L]; exact Real.log_le_self xp.le)
  have hz : Real.log z≤L := by dsimp [z]; rw [Real.log_exp]; exact div_le_self lp.le lg
  have sub0 : U⊆Set.Ioc 0 T := fun t ht => ⟨(Real.rpow_pos_of_pos lp _).trans (sub ht).1,(sub ht).2⟩
  let I := binSet a z H
  have bins : (I.card:ℝ)≤2*G := (bin_card z1 hp).trans (by
    have one : 1≤G := one_le_mul_of_one_le_of_one_le (by linarith : 1≤H) L1
    linarith [mul_le_mul_of_nonneg_left hz hp.le])
  have cell (v : ℕ) (hv : v∈I) : (∫ t in U, ‖binProduct X a z H B f v t‖^2) ≤ ((A+D)*d)/G^2 := by
    let b := (v:ℝ)/H
    let F := binPrimes a z H v
    let g := fun t => ‖binProduct X a z H B f v t‖^2
    have br := bin_log_range az zz.le (by linarith : 1≤H) hv
    change Real.log (Real.exp _)-1≤b ∧ b≤Real.log (Real.exp _) at br
    simp only [Real.log_exp] at br
    have prime (p : ℕ) (m : p∈F) : p.Prime ∧ b≤Real.log p ∧ Real.log p≤b+1/H := by
      obtain ⟨m,eq⟩ := Finset.mem_filter.mp m
      have pp := ((mem_intervalPrimes zz.le).mp m).1
      have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
      have range := bin_geometry H hp pp
      rw [eq] at range
      refine ⟨pp,(Real.le_log_iff_exp_le pr).mpr range.1,(Real.log_le_iff_le_exp pr).mpr ?_⟩
      rw [Real.exp_add,mul_comm]; exact range.2.le
    have bound := grid_transfer T ((A+D)*d) tp U mU sub0 (fun t => G^2*g t)
      (continuous_const.mul ((bin_product_cont X a z H xp zz.le B f v).norm.pow 2)) (fun S inU sep => by
        let pred := fun t => L^(-(100:ℝ))≤‖binPoly a z H f v t‖
        let S₁ := S.filter pred
        let S₂ := S.filter (fun t => ¬pred t)
        have sub₁ {t : ℝ} (m : t∈S₁) := (Finset.mem_filter.mp m).1
        have sub₂ {t : ℝ} (m : t∈S₂) := (Finset.mem_filter.mp m).1
        have A1 := big b br.1 br.2 P Q J η ep eu jp q1 qJ pos gap F a z f hf prime S₁
          (fun t m => ⟨(sub (inU t (sub₁ m))).1.le,(sub (inU t (sub₁ m))).2.trans tx,(Finset.mem_filter.mp m).2⟩)
          (fun t ht s hs => sep t (sub₁ ht) s (sub₁ hs))
        have A2 := tiny b (P J) (Q J) h J br.2 (pos J jp le_rfl).1 (pos J jp le_rfl).2 hJ (by exact_mod_cast jp) low qJ hh F B f a z hf S₂
          (fun t m => ⟨(sub0 (inU t (sub₂ m))).1.le,(sub (inU t (sub₂ m))).2.trans tx,(lt_of_not_ge (Finset.mem_filter.mp m).2).le⟩)
          (fun t ht s hs => sep t (sub₂ ht) s (sub₂ hs)) (fun t m => fail t (inU t (sub₂ m)))
        change G^2*(∑ t ∈ S₁, g t) ≤ A*d at A1
        change G^2*(∑ t ∈ S₂, g t) ≤ D*d at A2
        rw [←Finset.mul_sum,←Finset.sum_filter_add_sum_filter_not S pred g,mul_add]
        exact (add_le_add A1 A2).trans_eq (by ring))
    rw [integral_const_mul] at bound
    exact (le_div_iff₀ (sq_pos_of_pos gp)).mpr (by rw [mul_comm]; exact bound)
  have sum := Finset.sum_le_sum cell
  rw [Finset.sum_const,nsmul_eq_mul] at sum
  have k := extract X a z H T h2 hx az zz.le tp B f hf out U mU (fun t ht => ⟨by linarith [(sub0 ht).1],(sub0 ht).2⟩)
  apply k.trans
  have binBound : 2*(I.card:ℝ)*(∑ v ∈ I, ∫ t in U, ‖binProduct X a z H B f v t‖^2)≤8*((A+D)*d) := calc
    _ ≤ 2*(2*G)*((2*G)*(((A+D)*d)/G^2)) := mul_le_mul (mul_le_mul_of_nonneg_left bins (by norm_num)) (sum.trans (mul_le_mul_of_nonneg_right bins (by positivity))) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (by positivity)
    _ = _ := by field_simp; ring
  have hInv : 1/H≤d := by dsimp [H,d]; rw [one_div,←Real.rpow_neg lp.le]; exact Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)
  have hA : H≤a := (Real.rpow_le_rpow_of_exponent_le L1 (by norm_num : (1:ℝ)/48≤47/48)).trans (by dsimp [a]; linarith [Real.add_one_le_exp (L^((47:ℝ)/48))])
  have er := add_le_add hInv ((one_div_le_one_div_of_le hp hA).trans hInv)
  have fac : 1+T/X≤2 := by linarith [(div_le_one xp).mpr tx]
  have loss := mul_le_mul (mul_le_mul_of_nonneg_left fac kp.le) er (by positivity : 0≤1/H+1/a) (by positivity)
  nlinarith only [binBound,loss]
end MR2016
