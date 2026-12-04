import Mathlib.Data.EReal.Basic
import Half
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Order.LiminfLimsup
open Filter
noncomputable section
namespace CMQR

structure CubicCharacter where
  q : ℕ
  positive : 0 < q
  χ : DirichletCharacter ℂ q
  primitive : χ.IsPrimitive
  cubic : orderOf χ = 3

def leastNonresidue (χ : CubicCharacter) : ℕ :=
  sInf {n : ℕ | χ.χ (n : ZMod χ.q) ≠ 0 ∧ χ.χ (n : ZMod χ.q) ≠ 1}

def cubicLimsup : EReal := limsup
  (fun χ : CubicCharacter => (((leastNonresidue χ:ℝ)/(Real.log χ.q)^2):EReal))
  (comap CubicCharacter.q atTop)

structure GRHExplicitInput : Prop where
  cubicBound : cubicLimsup ≤ (D (1/2):EReal)

theorem cubicNonresidue (input : GRHExplicitInput) :
    cubicLimsup < ((664360599/1000000000:ℝ):EReal) :=
  input.cubicBound.trans_lt (EReal.coe_lt_coe_iff.mpr (by simpa only [Half.k,HalfInteger.k,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using Half.numerical))
end CMQR
