import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
namespace PrimeTail

def halfWidth : ℝ := Real.log 2 / 2

def angular (w : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ u : ℝ, Complex.exp (-(t : ℂ) * u * Complex.I) * w u

def costRange (w : ℝ → ℝ) : Set ℝ :=
  Set.range fun t : ℝ => (6 + t^2) * ‖angular w t‖

def Admissible (w : ℝ → ℝ) : Prop :=
  Continuous w ∧ Integrable w ∧
  (∀ u, (Icc (-halfWidth) halfWidth).indicator (fun _ => (1 : ℝ)) u ≤ w u) ∧
  BddAbove (costRange w)

def J (w : ℝ → ℝ) : ℝ := sSup (costRange w)
def M : ℝ := sInf (J '' {w | Admissible w})

theorem angular_bound {w : ℝ → ℝ} (hw : Admissible w) (t : ℝ) :
    ‖angular w t‖ ≤ J w / (6 + t^2) := by
  apply (le_div_iff₀ (by positivity : 0 < 6 + t^2)).2
  rw [mul_comm]
  exact le_csSup hw.2.2.2 ⟨t, rfl⟩

theorem cost_nonneg {w : ℝ → ℝ} (hw : Admissible w) : 0 ≤ J w := by
  have h := angular_bound hw 0
  norm_num at h
  nlinarith [norm_nonneg (angular w 0)]

theorem primal_bound {w : ℝ → ℝ} (hw : Admissible w) : M ≤ J w :=
  csInf_le ⟨0, fun _ ⟨_, hf, he⟩ => he ▸ cost_nonneg hf⟩ ⟨w, hw, rfl⟩

theorem dual_bound {L : ℝ} (h : ∃ w, Admissible w)
    (hd : ∀ w, Admissible w → L ≤ J w) : L ≤ M := by
  obtain ⟨w, hw⟩ := h
  exact le_csInf ⟨J w, w, hw, rfl⟩ fun _ ⟨v, hv, e⟩ => e ▸ hd v hv

end PrimeTail
