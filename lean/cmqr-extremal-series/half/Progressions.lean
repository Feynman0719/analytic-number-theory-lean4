import Mathlib.Data.EReal.Basic
import Arithmetic
import ThreeInteger
import Mathlib.Data.Nat.Totient
open Filter
noncomputable section
namespace CMQR
structure ReducedClass where
  q : ℕ
  positive : 0<q
  a : ℕ
  reduced : a.Coprime q

def firstPrime (c : ReducedClass) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p ≡ c.a [MOD c.q]}

def progressionLimsup : EReal := limsup
  (fun c : ReducedClass => (((firstPrime c:ℝ)/((c.q.totient:ℝ)*Real.log c.q)^2):EReal))
  (comap ReducedClass.q atTop)

structure APExplicitInput : Prop where
  progressionBound : progressionLimsup≤ (D 3:EReal)

theorem leastPrimeBound (input : APExplicitInput) : progressionLimsup < ((887671352/1000000000:ℝ):EReal) :=
  input.progressionBound.trans_lt (EReal.coe_lt_coe_iff.mpr (by simpa [ThreeInteger.k] using ThreeInteger.numerical))
end CMQR
