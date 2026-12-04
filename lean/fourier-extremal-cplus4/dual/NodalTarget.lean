import DualIdentity
import DualWeights
open Real Set
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
namespace SplineGap.Dual.Witness
def nodeCondition (L n : ℕ) (w : ℕ → ℝ) (r : ℝ) (j : ℕ) : Prop :=
  S ((j:ℝ)/(2*n))*max |node L n w j| |node L n w (j+1)| < 1/r
abbrev nodalTest := nodeCondition 200 32768 weight ((5319:ℝ)/6250)
private theorem specialize {L n : ℕ} [NeZero (2*n)] (hL : 0<L) (hn : L≤n)
    (w : ℕ → ℝ) (hw : ∀ k<n, -3≤w k ∧ w k≤1) (hp : ∀ k<L,w k=1)
    {r : ℝ} (hr : 0<r) (h : ∀ j<n, nodeCondition L n w r j) :
    r < 1/Cplus4 ∧ 1/Cplus4 < 8510511196544499/10^16 :=
  spectralNodes hL hn w hw hp hr h
private theorem widthNZ : (2*(32768:ℕ))≠0 := by decide +kernel
local instance : NeZero (2*(32768:ℕ)) := ⟨widthNZ⟩
attribute [local irreducible] weight node nodeCondition Cplus4 S
private theorem rpos : (0:ℝ)<5319/6250 := by positivity
private theorem Lpos : 0<(200:ℕ) := by decide +kernel
private theorem Ln : (200:ℕ)≤32768 := by decide +kernel
private theorem boxW : ∀ k<32768, -3≤weight k ∧ weight k≤1 := fun k _ => weightBox k
private theorem applyFor (r : ℝ) (hr : 0<r) (h : ∀ j<32768, nodeCondition 200 32768 weight r j) :
    r < 1/Cplus4 ∧ 1/Cplus4 < 8510511196544499/10^16 :=
  @specialize 200 32768 ⟨widthNZ⟩ Lpos Ln weight boxW plateau r hr h
theorem fromCertificate (h : ∀ j<32768, nodalTest j) :
    (5319:ℝ)/6250 < 1/Cplus4 ∧ 1/Cplus4 < 8510511196544499/10^16 :=
  applyFor ((5319:ℝ)/6250) rpos h
end SplineGap.Dual.Witness
