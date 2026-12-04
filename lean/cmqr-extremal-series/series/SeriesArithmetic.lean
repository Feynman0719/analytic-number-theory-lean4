import APResult
import ThirdResult
import QuarterResult
import Progressions
open Filter
noncomputable section
namespace CMQR

structure CharacterOfOrder (m : ℕ) where
  q : ℕ
  positive : 0 < q
  χ : DirichletCharacter ℂ q
  order_eq : orderOf χ = m

def orderLeastNonresidue {m : ℕ} (c : CharacterOfOrder m) : ℕ :=
  sInf {n : ℕ | c.χ (n : ZMod c.q) ≠ 0 ∧ c.χ (n : ZMod c.q) ≠ 1}

def orderLimsup (m : ℕ) : EReal :=
  limsup (fun c : CharacterOfOrder m =>
    (((orderLeastNonresidue c : ℝ)/(Real.log c.q)^2) : EReal))
    (comap (CharacterOfOrder.q (m := m)) atTop)

structure Order4ExplicitInput : Prop where
  quarticBound : orderLimsup 4 ≤ (D (1/3) : EReal)

structure Order5ExplicitInput : Prop where
  quinticBound : orderLimsup 5 ≤ (D (1/4) : EReal)

theorem quarticNonresidue (input : Order4ExplicitInput) :
    orderLimsup 4 < ((609480801/1000000000 : ℝ) : EReal) :=
  input.quarticBound.trans_lt (EReal.coe_lt_coe_iff.mpr D_third_two_sided.2)

theorem quinticNonresidue (input : Order5ExplicitInput) :
    orderLimsup 5 < ((572409190/1000000000 : ℝ) : EReal) :=
  input.quinticBound.trans_lt (EReal.coe_lt_coe_iff.mpr D_quarter_two_sided.2)

theorem leastPrimeSeries (input : APExplicitInput) :
    progressionLimsup < ((886591000/1000000000 : ℝ) : EReal) :=
  input.progressionBound.trans_lt (EReal.coe_lt_coe_iff.mpr D_three_two_sided.2)
end CMQR
