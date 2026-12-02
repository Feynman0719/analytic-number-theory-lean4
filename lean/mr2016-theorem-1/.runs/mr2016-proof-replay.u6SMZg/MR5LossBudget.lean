import MR5ExceptionalTransfer
import MR5ParameterBounds

noncomputable section
set_option autoImplicit false
open Filter Finset
namespace MR2016

def refLength (X : ℝ) := (Real.log X)^(-(4/25):ℝ)

lemma ref_scales (D : ℝ) : ∀ᶠ X : ℝ in atTop,
    let L := Real.log X
    let R := refLength X
    let a := L^(-(1/100):ℝ)
    let b := L^(-(1/50):ℝ)
    1≤X ∧ 1≤L ∧ 0<R ∧ R≤1/10 ∧ R≤b ∧ 1≤X*b ∧
    L^((1:ℝ)/15)≤1/R ∧ (L^((1:ℝ)/15))^3*R^2≤b ∧
    ∀ E : ℝ, E≤D*X*L^(-(18/100):ℝ) → 6*((2*E+1)/(X*R))+8*R≤a/10 := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<4/25)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    grow.eventually_ge_atTop 10,Real.tendsto_log_atTop.eventually (power_absorption
      (by norm_num : (-(1/50):ℝ)< -(1/100:ℝ)) (10*(6*(2*D+1)+8)))] with X x2 l1 big cost
  intro L R a b
  change 1≤L at l1
  have lp : 0<L := by linarith
  have xp : 0<X := by linarith
  change 10≤L^((4:ℝ)/25) at big
  change 10*(6*(2*D+1)+8)*b≤a at cost
  have co (v : ℝ) (hv : v≤1) : L^v≤X :=
    (Real.rpow_le_rpow_of_exponent_le l1 hv).trans ((Real.rpow_one L).le.trans (Real.log_le_self xp.le))
  have unit (v : ℝ) (hv : v≤1) : 1≤X*L^(-v) := by
    rw [Real.rpow_neg lp.le,←div_eq_mul_inv,one_le_div (Real.rpow_pos_of_pos lp _)]; exact co v hv
  have Rp : 0<R := Real.rpow_pos_of_pos lp _
  have rb : R≤b := Real.rpow_le_rpow_of_exponent_le l1 (by norm_num : (-(4/25):ℝ)≤ -(1/50:ℝ))
  have ri : 1/R=L^((4:ℝ)/25) := by dsimp [R,refLength]; rw [Real.rpow_neg lp.le,one_div,inv_inv]
  refine ⟨by linarith,l1,Rp,?_,rb,unit _ (by norm_num),?_,?_,?_⟩
  · change L^(-(4/25):ℝ)≤1/10
    rw [Real.rpow_neg lp.le,←one_div]; exact one_div_le_one_div_of_le (by norm_num) big
  · rw [ri]; exact Real.rpow_le_rpow_of_exponent_le l1 (by norm_num)
  · change (L^((1:ℝ)/15))^3*(L^(-(4/25):ℝ))^2≤L^(-(1/50):ℝ)
    rw [←Real.rpow_mul_natCast lp.le,←Real.rpow_mul_natCast lp.le,←Real.rpow_add lp]
    exact Real.rpow_le_rpow_of_exponent_le l1 (by norm_num)
  · intro E eb
    have v := unit ((18:ℝ)/100) (by norm_num)
    have rate : L^(-(18/100):ℝ)/R=b := by
      change L^(-(18/100):ℝ)/L^(-(4/25):ℝ)=L^(-(1/50):ℝ)
      rw [←Real.rpow_sub lp]; norm_num
    have e : (2*E+1)/(X*R)≤(2*D+1)*b := by
      rw [←rate,div_le_iff₀ (mul_pos xp Rp)]
      field_simp [Rp.ne']; nlinarith only [eb,v]
    linarith only [cost,e,rb]

lemma threshold_budget {X h δ s R E O u l : ℝ} (dp : 0<δ) (xp : 0<X)
    (v1 : 1≤Real.log (Real.log h)) (vp : 1≤Real.log h) (rs : s≤R)
    (endpoints : Real.exp u/h≤1/(Real.log h)^2) (hs : s*X=Real.exp u) (hi : 1/h≤1/(Real.log h)^2)
    (sieve : O≤(101/100:ℝ)*X*((4/3:ℝ)*l/u))
    (density : l/u≤(7/25:ℝ)*δ+6500*Real.log (Real.log h)/Real.log h)
    (center : 6*((2*E+1)/(X*R))+8*R≤δ/10) :
    δ/10+2*smoothingLoss X h s R E+2*O/X+2/h≤δ+20000*Real.log (Real.log h)/Real.log h := by
  let v := Real.log h
  let t := Real.log v/v
  have vpos : 0<v := zero_lt_one.trans_le vp
  have tu : 1/v^2≤t := by
    rw [div_le_div_iff₀ (sq_pos_of_pos vpos) vpos]; dsimp [v] at *
    nlinarith only [mul_le_mul_of_nonneg_left vp vpos.le,mul_le_mul_of_nonneg_right v1 (sq_nonneg (Real.log h))]
  change Real.exp u/h≤1/v^2 at endpoints
  have sB : s*X/h≤t := hs ▸ endpoints.trans tu
  have hB := hi.trans tu
  have o : 2*O/X≤(2*101/100)*(4/3)*(l/u) := by rw [div_le_iff₀ xp]; linear_combination 2*sieve
  rw [mul_div_assoc 6500] at density
  change l/u≤7/25*δ+6500*t at density
  have tn : 0≤t := div_nonneg (zero_le_one.trans v1) vpos.le
  dsimp only [smoothingLoss]
  rw [mul_div_assoc 20000]
  change δ/10+2*((18*s*X+4)/h+3*((2*E+1)/(X*R))+4*s)+2*O/X+2/h≤δ+20000*t
  rw [show (18*s*X+4)/h=18*(s*X/h)+4*(1/h) by ring,show 2/h=2*(1/h) by ring]
  linarith only [dp,center,rs,sB,hB,o,density,tn]

lemma block_center_envelope : ∃ D : ℝ, 0<D ∧ ∀ C : ℝ, 0<C → ∀ X : ℝ, 1≤Real.log X → 0<X →
    ∀ P Q J, SectionTwo X (1/150) P Q J → 1≤Real.log (Q 1) →
    (2^((paperBlocks J P Q).length):ℝ)*C*X*(Real.log X)^(-(19/100):ℝ)≤
      D*C*X*(Real.log X)^(-(18/100):ℝ) := by
  obtain ⟨D,dp,H⟩ := block_count_loss
  refine ⟨D,dp,?_⟩
  intro C cp X L1 xp P Q J s q1
  obtain ⟨qJ,bd⟩ := H P Q (1/150) J (by norm_num) (by norm_num) s.nonempty q1 (fun _ l h => s.pq l h)
    (fun j lo hi => s.lowerGap j lo (by omega))
  have cap : Real.log (Q J)≤Real.log X := by
    have ub := Real.log_le_log ((s.pq s.nonempty le_rfl).1.trans_le (s.pq s.nonempty le_rfl).2) s.last
    rw [Real.log_exp] at ub; exact ub.trans (Real.sqrt_le_self_iff.mpr (Or.inr L1))
  let L := Real.log X
  have lp : 0<L := zero_lt_one.trans_le L1
  have comp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans qJ) cap (by norm_num : (0:ℝ)≤1/100)) dp.le
  let N := (2:ℝ)^((paperBlocks J P Q).length)
  have one : 1≤N := one_le_pow₀ (by norm_num)
  have n : N≤D*L^((1:ℝ)/100) := (by nlinarith only [one,mul_nonneg (sub_nonneg.mpr one) (by linarith : 0≤N)] : N≤N^2) |>.trans (bd.trans comp)
  have eq : L^((1:ℝ)/100)*L^(-(19/100):ℝ)=L^(-(18/100):ℝ) := by rw [←Real.rpow_add lp]; norm_num
  change N*C*X*L^(-(19/100):ℝ)≤D*C*X*L^(-(18/100):ℝ)
  calc
    _ ≤ (D*L^((1:ℝ)/100))*C*X*L^(-(19/100):ℝ) := by gcongr
    _ = _ := by rw [←eq]; ring

end MR2016
