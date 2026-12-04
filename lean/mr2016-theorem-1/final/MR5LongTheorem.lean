import MR5LongWindow
import MR5Compact

noncomputable section
set_option autoImplicit false
open Filter Finset
namespace MR2016

/-- The full exceptional-set bound of Theorem 1 on all long windows
h ≥ X/(log X)^(4/25), with the original exponents and all parameters uniform. -/
theorem theorem_one_long_intervals : ∃ C : ℝ, 1<C ∧ ∀ f : ℕ → ℝ, PositiveMultiplicative f →
    ∀ X h δ : ℝ, 2≤h → h≤X → 0<δ → X/(Real.log X)^((4:ℝ)/25)≤h →
      ((exceptions f X h δ).card:ℝ) ≤ C*X*errorFactor X h δ := by
  obtain ⟨B,bp,H⟩ := real_window_center
  have powlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/50)).comp Real.tendsto_log_atTop
  have eventual : ∀ᶠ X : ℝ in atTop, ∀ f : ℕ → ℝ, PositiveMultiplicative f → ∀ h δ : ℝ,
      2≤h → h≤X → (Real.log X)^(-(1/100):ℝ)≤δ → X/(Real.log X)^((4:ℝ)/25)≤h →
      exceptions f X h δ=∅ := by
    filter_upwards [H,powlim.eventually_ge_atTop (2*B),Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_ge_atTop (16:ℝ)] with X CX cut xl X16
    intro f hf h δ h2 hx ds hs
    let L := Real.log X
    change 1≤L at xl
    have xp : 0<X := by linarith
    have hp : 0<h := by linarith
    have lp : 0<L := by linarith
    have lpow := Real.rpow_pos_of_pos lp ((4:ℝ)/25)
    have ab : X≤h*L^((4:ℝ)/25) := (div_le_iff₀ lpow).mp hs
    have hd : 1≤Real.log h := by
      have a : L^((4:ℝ)/25)≤Real.sqrt X := by
        rw [Real.sqrt_eq_rpow]
        apply (Real.rpow_le_rpow lp.le (Real.log_le_self xp.le) (by norm_num : (0:ℝ)≤4/25)).trans
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have b := ab.trans (mul_le_mul_of_nonneg_left a hp.le)
      have sq := Real.mul_self_sqrt xp.le
      have root := Real.sqrt_pos.mpr xp
      have lower : 4≤Real.sqrt X := by nlinarith [Real.sq_sqrt xp.le]
      have r : Real.sqrt X≤h := le_of_mul_le_mul_right (b := Real.sqrt X) (by linarith only [sq,b]) root
      have log4 := Real.log_le_log (by norm_num : (0:ℝ)<4) (lower.trans r)
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at log4; norm_num at log4; linarith [Real.log_two_gt_d9]
    obtain ⟨A,window⟩ := CX f hf
    apply Finset.eq_empty_iff_forall_notMem.mpr; intro n hn
    obtain ⟨dy,bad⟩ := Finset.mem_filter.mp hn
    have nn := (mem_dyadic X xp.le n).mp dy
    have localBound (x v : ℝ) (xx : X≤x) (vp : 0<v) (ub : x+v≤4*X) (len : h≤v) :
        |intervalSum f x (x+v)/v-A|≤B*L^(-(3/100):ℝ) := by
      have w := window x (x+v) xx (by linarith) ub
      rw [add_sub_cancel_left] at w
      rw [show intervalSum f x (x+v)/v-A=(intervalSum f x (x+v)-v*A)/v by field_simp,
        abs_div,abs_of_pos vp,div_le_iff₀ vp]
      apply w.trans
      have d := (ab.trans (mul_le_mul_of_nonneg_right len lpow.le))
      have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d bp.le) (Real.rpow_nonneg lp.le (-(19/100):ℝ))
      have eq : L^((4:ℝ)/25)*L^(-(19/100):ℝ)=L^(-(3/100):ℝ) := by rw [←Real.rpow_add lp]; norm_num
      calc
        _ ≤ _ := e
        _ = B*v*(L^((4:ℝ)/25)*L^(-(19/100):ℝ)) := by ring
        _ = _ := by rw [eq]; ring
    have b1 := localBound n h nn.1 hp (by linarith [nn.2]) le_rfl
    have b2 := localBound X X le_rfl xp (by linarith) hx
    rw [←two_mul] at b2
    have tri := abs_sub (intervalSum f n (n+h)/h-A) (intervalSum f X (2*X)/X-A)
    rw [sub_sub_sub_cancel_right] at tri
    change 2*B≤L^((1:ℝ)/50) at cut
    have e := mul_le_mul_of_nonneg_right cut (Real.rpow_nonneg lp.le (-(3/100):ℝ))
    rw [←Real.rpow_add lp,show (1:ℝ)/50+ -(3/100:ℝ)= -(1/100:ℝ) by norm_num] at e
    change δ+20000*Real.log (Real.log h)/Real.log h<_ at bad
    linarith [show 0≤20000*Real.log (Real.log h)/Real.log h by positivity [Real.log_nonneg hd,zero_le_one.trans hd]]
  obtain ⟨Y,large⟩ := eventually_atTop.mp eventual
  obtain ⟨D,d1,small⟩ := bounded_X_theorem_one Y
  refine ⟨max D 2,lt_of_lt_of_le d1 (le_max_left _ _),?_⟩
  intro f hf X h δ h2 hx dp len
  have xp : 0<X := by linarith
  have e := errorFactor_pos h2 hx dp
  by_cases xy : X≤Y
  · exact (small X h δ h2 hx xy dp f hf.2.2).trans (by gcongr; exact le_max_left ..)
  by_cases tiny : δ≤(Real.log X)^(-(1/100):ℝ)
  · exact (theorem_one_small_delta f X h δ h2 hx dp tiny).trans (by change 2*X*errorFactor X h δ≤_; gcongr; exact le_max_right ..)
  rw [large X (le_of_not_ge xy) f hf h δ h2 hx (le_of_not_ge tiny) len]
  simp only [Finset.card_empty,Nat.cast_zero]; positivity
end MR2016
