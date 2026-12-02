import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

open Set Metric
namespace RMap
theorem boxZero {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {v : ℝ}
    (hU : Bornology.IsBounded U) (hc : c ∈ U) (hf : DiffContOnCl ℂ f U)
    (hv : 0 < v) (hsmall : ‖f c‖ < v)
    (hlarge : ∀ z ∈ frontier U, v ≤ ‖f z‖) : ∃ z ∈ U, f z = 0 := by
  by_contra! hn
  have hcl : ∀ z ∈ closure U, f z ≠ 0 := by
    intro z hz
    rw [closure_eq_self_union_frontier] at hz
    rcases hz with hz | hz
    · exact hn z hz
    · intro he
      simpa [he, hv.not_ge] using hlarge z hz
  have hd : DiffContOnCl ℂ (fun z ↦ (f z)⁻¹) U :=
    ⟨hf.1.inv hn, hf.2.inv₀ hcl⟩
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le hU hd
    (C := v⁻¹) (fun z hz ↦ by simpa only [norm_inv] using inv_anti₀ hv (hlarge z hz))
    (subset_closure hc)
  simpa only [norm_inv] using
    (show False from (inv_strictAnti₀ (norm_pos_iff.mpr (hn c hc)) hsmall).not_ge
      (by simpa only [norm_inv] using h))
end RMap
