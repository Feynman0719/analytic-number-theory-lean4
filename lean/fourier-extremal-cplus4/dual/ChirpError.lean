import Chirp
open Real Finset
noncomputable section
namespace SplineGap.Dual
private theorem prodErr (a b x y : ℂ) {u v A B : ℝ}
    (ha : ‖a-x‖≤u) (hb : ‖b-y‖≤v) (hx : ‖x‖≤A) (hy : ‖b‖≤B) :
    ‖a*b-x*y‖ ≤ u*B+A*v := by
  rw [show a*b-x*y=(a-x)*b+x*(b-y) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul ha hy (norm_nonneg _) ((norm_nonneg _).trans ha))
    (mul_le_mul hx hb (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem chirpNodeError {n L : ℕ} (hL : 0<L) (w : ℕ → ℝ) (j : ℕ)
    (X H : ℕ → ℂ) (p : ℂ) {ex eh ep B U : ℝ}
    (input : ∀ k<n, ‖X k-(amp n w k:ℂ)*rotation n (2*(k*k:ℕ))‖≤ex)
    (weight : ∀ k<n, |amp n w k|≤B)
    (chirps : ∀ k<n, ‖H k-rotation n (-2*((j:ℤ)-k)^2)‖≤eh)
    (sizeH : ∀ k<n, ‖H k‖≤U)
    (post : ‖p-rotation n (2*(j*j+j:ℕ))‖≤ep)
    (sizeP : ‖p‖≤U) :
    |2/(L:ℝ)*(p*(∑ k ∈ range n,X k*H k)).re-node L n w j|
      ≤ 2/(L:ℝ)*((n:ℝ)*(ex*U+B*eh)*U+(n:ℝ)*B*ep) := by
  let x := fun k : ℕ => (amp n w k:ℂ)*rotation n (2*(k*k:ℕ))
  let h := fun k : ℕ => rotation n (-2*((j:ℤ)-k)^2)
  let s := ∑ k ∈ range n,x k*h k
  have nx (k : ℕ) (hk : k<n) : ‖x k‖≤B := by simpa [x,norm_mul,rotationNorm] using weight k hk
  have err : ‖(∑ k ∈ range n,X k*H k)-s‖≤(n:ℝ)*(ex*U+B*eh) := by
    unfold s; rw [←sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k ∈ range n, (ex*U+B*eh) := by
        apply sum_le_sum
        intro k hk
        have hk' := mem_range.mp hk
        exact prodErr _ _ _ _ (input k hk') (chirps k hk') (nx k hk') (sizeH k hk')
      _ = _ := by simp [mul_add]
  have ss : ‖s‖≤(n:ℝ)*B := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k ∈ range n,B := by
        apply sum_le_sum
        intro k hk
        simpa only [h,norm_mul,rotationNorm,mul_one] using nx k (mem_range.mp hk)
      _ = _ := by simp
  have er := prodErr _ _ _ _ err post ss sizeP
  rw [chirpNode,←mul_sub,abs_mul,abs_of_pos (by positivity : 0<2/(L:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  simpa only [mul_comm p,mul_comm (rotation n (2*(j*j+j:ℕ)))] using er
end SplineGap.Dual
