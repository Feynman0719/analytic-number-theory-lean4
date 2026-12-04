import NodeEnvelope
import AmplitudeInterval
open Real Finset
noncomputable section
namespace SplineGap.Dual
theorem rightEndpointEnvelope {L n : ℕ} (hn : 0<n) (w : ℕ → ℝ) (v : ℕ → ℝ)
    (rad u : ℕ → ℝ) {q : ℝ} (hq : 0<q)
    (near : ∀ j<n, |v j-node L n w j|≤rad j)
    (envelope : ∀ j<n, S (((j-1:ℕ):ℝ)/(2*n))≤u j)
    (testH : ∀ j<n, u j*(|v j|+rad j)<q) :
    ∀ j<n, S ((j:ℝ)/(2*n))*max |node L n w j| |node L n w (j+1)|<q := by
  apply neighboringNodes hn w hq
  intro j hj
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hx : 0≤((j-1:ℕ):ℝ)/(2*n) := by positivity
  have hy : ((j-1:ℕ):ℝ)/(2*n)≤1/2 := by
    apply (div_le_iff₀ (by positivity)).2
    have h : ((j-1:ℕ):ℝ)≤n := by exact_mod_cast (by omega : j-1≤n)
    linarith
  have hS := S_nonneg (by rwa [abs_of_nonneg hx])
  have hb : |node L n w j| ≤ |v j|+rad j := by
    have e := abs_add_le (v j) (node L n w j-v j)
    rw [add_sub_cancel,abs_sub_comm] at e
    linarith only [near j hj,e]
  exact (mul_le_mul (envelope j hj) hb (abs_nonneg _) (hS.trans (envelope j hj))).trans_lt (testH j hj)
end SplineGap.Dual
