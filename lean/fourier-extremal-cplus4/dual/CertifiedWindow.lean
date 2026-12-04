import ChirpError
import NodeEnvelope
open Real Finset
noncomputable section
namespace SplineGap.Dual
theorem fixedWindowError (w : ℕ → ℝ) (j : ℕ) (X H : ℕ → ℂ) (p : ℂ)
    (input : ∀ k<32768, ‖X k-(amp 32768 w k:ℂ)*rotation 32768 (2*(k*k:ℕ))‖≤1001/10^13)
    (hw : ∀ k<32768, |amp 32768 w k|≤9)
    (hc : ∀ k<32768, ‖H k-rotation 32768 (-2*((j:ℤ)-k)^2)‖≤1/10^15)
    (hH : ∀ k<32768, ‖H k‖≤1+1/10^15)
    (hp : ‖p-rotation 32768 (2*(j*j+j:ℕ))‖≤1/10^15) (hP : ‖p‖≤1+1/10^15) :
    |(2/200:ℝ)*(p*(∑ k ∈ range 32768,X k*H k)).re-node 200 32768 w j| ≤ 1/10^7 := by
  exact (chirpNodeError (L:=200) (by norm_num) w j X H p input hw hc hH hp hP).trans (by norm_num)
end SplineGap.Dual
