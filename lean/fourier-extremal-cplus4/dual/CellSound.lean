import ValueWindow
open Finset Complex
noncomputable section
namespace SplineGap.Dual.Witness
private theorem windowReIm (n : ℕ) (x y u v : ℕ → ℤ) :
    (∑ k ∈ range n,(x k+y k)*(u k+v k)) -
    (∑ k ∈ range n,x k*u k) - (∑ k ∈ range n,y k*v k)
      =∑ k ∈ range n,(x k*v k+y k*u k) := by
  rw [←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring
theorem convCoordinates (xs : ∀ i<32768,xCheck i=true) (hs : ∀ i<65536,hCheck i=true)
    (j : ℕ) (hj : j<32768) :
    convVec j = (∑ k ∈ range 32768,(imul (xvec k) (hvec (j+32767-k))).1,
      ∑ k ∈ range 32768,(imul (xvec k) (hvec (j+32767-k))).2) := by
  obtain ⟨a,b,c⟩ := valueWindow xs hs j hj
  simp only [convVec]
  rw [a,b,c,←sum_sub_distrib,windowReIm]
  rfl
private theorem normalizedSum {q : ℤ} (hq : q≠0) (s : Finset ℕ) (a b : ℕ → GaussianInt) :
    interpret (q*q) (∑ i ∈ s,(imul (a i) (b i)).1,∑ i ∈ s,(imul (a i) (b i)).2) =
      ∑ i ∈ s,interpret q (a i)*interpret q (b i) := by
  simp_rw [←interpretMul hq]
  apply Complex.ext <;> simp only [interpret,Complex.re_sum,Complex.im_sum,Int.cast_sum,Finset.sum_div]
theorem scaledEval (xs : ∀ i<32768,xCheck i=true) (hs : ∀ i<65536,hCheck i=true)
    (j : ℕ) (hj : j<32768) :
    (realNum j:ℝ)/scaledMass=(2/200:ℝ)*(interpret denominator (postVec j)*
      ∑ k ∈ range 32768,interpret denominator (xvec k)*interpret denominator (hvec (j+32767-k))).re := by
  rw [←normalizedSum (by norm_num [denominator] : denominator≠0),←convCoordinates xs hs j hj]
  change ((2*(imul (postVec j) (convVec j)).1:ℤ):ℝ)/((200*denominator^3:ℤ):ℝ)=_
  simp only [interpret,Complex.mul_re,imul,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
  have h : (denominator:ℝ)≠0 := by norm_num [denominator]
  field_simp
end SplineGap.Dual.Witness
