import TailTransfer
open Real Set Finset Chebyshev
noncomputable section
namespace PrimeTail

theorem sharp_tail (I : RHPrimeGapInput) (rh : RiemannHypothesis) {x N : ℝ}
    (hx : 10^18<x) (hL : 1000 ≤ log x) (hN : (log x)^4 ≤ N) :
    tail x N ≤ 15.553*x*(log (8*x/N))^2/N := by
  have hx0 : 0<x := by linarith
  have hl0 : 0<log x := by linarith
  have hnpos : 0<N := (pow_pos hl0 _).trans_le hN
  by_cases hne : (indices x N).Nonempty
  swap
  · simp only [tail,Finset.not_nonempty_iff_eq_empty.mp hne,sum_empty]
    positivity
  obtain ⟨n,hn⟩ := hne
  let δ := N/(4*x)
  have hd : 0<δ := div_pos hnpos (by positivity)
  have hnδ : N=4*δ*x := by dsimp [δ]; field_simp
  have hbig : 1000000 ≤ (log x)^2 := by nlinarith [sq_nonneg (log x-1000)]
  have hdx : 100000*(log x)^2 ≤ δ*x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbig) (sq_nonneg (log x))]
  have h2 : 2≤δ*x := by nlinarith
  have hmax := I.maximal rh x hx n (mem_indices.mp hn).1 (mem_indices.mp hn).2.1
  have hg := (mem_indices.mp hn).2.2
  have hdu : δ<log x/(3*sqrt x) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    apply (mul_lt_mul_iff_left₀ (sqrt_pos.mpr hx0)).mp
    nlinarith [show δ*sqrt x*sqrt x=δ*x by rw [mul_assoc,← sq,sq_sqrt hx0.le]]
  obtain ⟨data⟩ := I.truncation rh x δ hx hd h2 hdu
  have H := energy_tail I rh hx hd hnδ (by norm_num : (0:ℝ)≤0.9995) data (by
    intro i hi y hy
    have hh := I.maximal rh x hx i (mem_indices.mp hi).1 (mem_indices.mp hi).2.1
    obtain ⟨hxy,_,hzy,free⟩ := free_piece hx0 hd hnδ hi hh.2 hy
    have hlarge := (powers_free (by linarith : 2≤y) hd.le hzy.le free)
    have h3 := log3x_le hx
    have h2' : 2/3 ≤ log 2 := by linarith [log_two_gt_d9]
    have hK : log (3*x)/log 2 ≤ 1.55*log x := by
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith [mul_nonneg hl0.le (sub_nonneg.mpr h2')]
    have hz := log_nonneg (show 1 ≤ 3*x by linarith)
    have H1 := mul_le_mul_of_nonneg_left (by linarith : 5/2+log (3*x)/log 2/48 ≤ 0.095*log x) hz
    have H2 := mul_le_mul_of_nonneg_right h3 (show 0≤0.095*log x by positivity)
    have H3 : log (3*x)*(5/2+log (3*x)/log 2/48) ≤ 0.098*(log x)^2 := by nlinarith [sq_nonneg (log x)]
    have hpp := mul_le_mul_of_nonneg_left H3 (show 0≤1+δ*sqrt y by positivity)
    have herr := formula_error_le hx
    have hy0 := hx0.trans_le hxy
    have hS := (log_sq_small hx).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hxy) (by norm_num))
    have hss := mul_le_mul_of_nonneg_right hS (mul_nonneg hd.le (sqrt_nonneg y))
    have hdy := mul_le_mul_of_nonneg_left hxy hd.le
    nlinarith [show δ*sqrt y*sqrt y=δ*y by rw [mul_assoc,← sq,sq_sqrt hy0.le]])
  have hcut : log (2/δ)=log (8*x/N) := by congr 1; dsimp [δ]; field_simp; norm_num
  rw [hcut] at H
  apply (le_div_iff₀ hnpos).mpr
  have hh : 0.499*0.9995^2*δ*tail x N ≤ spectralFactor*(log (8*x/N))^2 := by
    apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith only [H]
  have hh' := mul_le_mul_of_nonneg_right hh hx0.le
  unfold spectralFactor stretch at hh'
  calc
    _ = tail x N*(4*δ*x) := by rw [← hnδ]
    _ ≤ _ := by nlinarith [mul_nonneg hx0.le (sq_nonneg (log (8*x/N)))]

end PrimeTail
