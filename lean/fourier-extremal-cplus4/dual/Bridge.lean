import Duality
import Spectrum
import Nodes
open MeasureTheory Real Set Finset
noncomputable section
namespace SplineGap.Dual
def node (L n : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ := (2/(L:ℝ))*∑ k ∈ range n,
  (w k / S (oddMode k / (4*n))^2) * cos (π*oddMode k*j/(2*n))

theorem nodeStrictBound {L r : ℝ} {n : ℕ} (hn : 0<n) (b : ℕ → ℝ)
    (h : ∀ j<n, S ((j:ℝ)/(2*n))*max |b j| |b (j+1)| < 1/r) :
    ∃ B < 1/r, ∀ x, |test L n b x| ≤ B := by
  let v := fun j : ℕ => S ((j:ℝ)/(2*n))*max |b j| |b (j+1)|
  have he : (range n).Nonempty := ⟨0,mem_range.mpr hn⟩
  use (range n).sup' he v
  exact ⟨(sup'_lt_iff _).2 (fun j hj => h j (mem_range.mp hj)),
    nodeBound hn b (fun j hj => le_sup' v (mem_range.mpr hj))⟩

theorem boundsFromNodes {L n : ℕ} (hL : 0<L) (hn : 0<n) (w : ℕ → ℝ)
    (hw : ∀ k<n, -3 ≤ w k ∧ w k ≤ 1)
    (ident : ∀ x, kernel (spectrum L n w) x = test L n (node L n w) x)
    {r : ℝ} (hr : 0<r)
    (nodes : ∀ j<n, S ((j:ℝ)/(2*n))*max |node L n w j| |node L n w (j+1)| < 1/r) :
    r < 1/Cplus4 ∧ 1/Cplus4 < 8510511196544499/10^16 := by
  obtain ⟨B,hB,hk⟩ := nodeStrictBound (L := (L:ℝ)) hn _ nodes
  refine ⟨globalLower (spectrumIntegrable hL hn hw) ?_ (fun x => (ident x) ▸ hk x) hr hB,unconditional⟩
  filter_upwards with t
  split_ifs with h
  · exact (spectrumBox hn hw t).2
  · exact (spectrumBox hn hw t).1 (le_of_not_gt h)
end SplineGap.Dual
