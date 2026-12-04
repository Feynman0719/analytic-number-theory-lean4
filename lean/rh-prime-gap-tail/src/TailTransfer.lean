import TailSource
open MeasureTheory Set Real Finset Chebyshev
noncomputable section
namespace PrimeTail

def spectralFactor : ℝ := (stretch*7.44969616587)*(9.942/(153/4))

theorem local_energy {y δ e u w : ℝ} (hy : 0<y) (hd : 0<δ) (he : 0≤e)
    (hw : 1≤w) (hz : e*δ*y ≤ sqrt y*u) : (e*δ)^2 ≤ y⁻¹*(w*u^2) := by
  have h := mul_self_le_mul_self (mul_nonneg (mul_nonneg he hd.le) hy.le) hz
  have h' : sqrt y*u*(sqrt y*u) = y*u^2 := by nlinarith [congrArg (fun q : ℝ => q*u^2) (sq_sqrt hy.le)]
  rw [h'] at h
  have hh : (e*δ)^2*y ≤ u^2 := by
    apply (mul_le_mul_iff_left₀ hy).mp
    nlinarith only [h]
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ hy).mpr
  exact hh.trans (le_mul_of_one_le_left (sq_nonneg _) hw)

theorem energy_tail {x N δ e : ℝ} (I : RHPrimeGapInput) (rh : RiemannHypothesis)
    (hx : 10^18 < x) (hδ : 0<δ) (hN : N=4*δ*x) (he : 0≤e)
    (hd : TruncatedData x δ)
    (budget : ∀ n ∈ indices x N, ∀ y ∈ firstPiece n,
      psi ((1+δ)*y)-psi y+10*log (3*x)*log (log (3*x)) ≤ (1-e)*δ*y) :
    0.499*(e*δ)^2*tail x N ≤ spectralFactor*δ*(log (2/δ))^2 := by
  let f := fun y : ℝ => y⁻¹*(window x (log y)*‖zerosum univ hd.c hd.gamma (log y)‖^2)
  have hw := haar_weight univ hd.c hd.gamma x
  have hsum := integrate_gaps x N ((e*δ)^2) f hw.1
    (fun y hy => mul_nonneg (inv_nonneg.mpr hy.le)
      (mul_nonneg (witness_nonneg _) (sq_nonneg _)))
  apply le_trans (hsum ?_) (hw.2.trans ?_)
  · intro n hn y hy
    have hg := I.maximal rh x hx n (mem_indices.mp hn).1 (mem_indices.mp hn).2.1
    obtain ⟨hxy,hyu,hzu,_⟩ := free_piece (by linarith : 0<x) hδ hN hn hg.2 hy
    have hfx := hd.explicit_error y hxy hzu
    have hh := budget n hn y hy
    have hz := (neg_le_abs (psi ((1+δ)*y)-psi y-δ*y)).trans hfx
    apply local_energy (by linarith) hδ he (window_one (by linarith) hxy hyu)
    linarith
  · have hsch := mul_le_mul_of_nonneg_left (gram_schur hd) (show 0≤stretch*7.44969616587 by norm_num [stretch])
    exact hsch.trans_eq (by unfold spectralFactor; ring)

theorem uniform_tail (I : RHPrimeGapInput) (rh : RiemannHypothesis) {x N : ℝ}
    (hx : 2≤x) (hN : 0<N) : tail x N < 24*x*(log x)^2/N := by
  by_cases hs : x≤10000
  · exact small_tail hx hs hN
  by_cases hm : x≤10^18
  · exact medium_tail I.table (le_of_not_ge hs) hm hN
  have hbig : 10^18<x := lt_of_not_ge hm
  have hx0 : 0<x := by linarith
  have hL := log40 hbig
  have bound := tail_le_span (N := N) hx0.le (show 0≤0.001*x by positivity)
    (fun n hn => (I.maximal rh x hbig n (mem_indices.mp hn).1 (mem_indices.mp hn).2.1).2.le)
  apply (lt_div_iff₀ hN).mpr
  by_cases hne : (indices x N).Nonempty
  swap
  · have he : tail x N=0 := by simp [tail,Finset.not_nonempty_iff_eq_empty.mp hne]
    rw [he,zero_mul]
    positivity
  obtain ⟨n,hn⟩ := hne
  have hmax := I.maximal rh x hbig n (mem_indices.mp hn).1 (mem_indices.mp hn).2.1
  have hgap := (mem_indices.mp hn).2.2
  by_cases ht : N < 24*(log x)^2/1.001
  · have H := mul_le_mul_of_nonneg_right bound hN.le
    have H' := mul_lt_mul_of_pos_right ht (show 0<1.001*x by positivity)
    calc
      _ ≤ _ := H
      _ = N*(1.001*x) := by ring
      _ < _ := H'
      _ = _ := by field_simp
  let δ := N/(4*x)
  have hd : 0<δ := div_pos hN (by positivity)
  have hnδ : N=4*δ*x := by dsimp [δ]; field_simp
  have hdx : (6/1.001)*(log x)^2 ≤ δ*x := by
    have H := (div_le_iff₀ (by norm_num : (0:ℝ)<1.001)).mp (le_of_not_gt ht)
    rw [hnδ] at H
    field_simp
    nlinarith only [H]
  have h2 : 2≤δ*x := by nlinarith [sq_nonneg (log x-40)]
  have hdu : δ<log x/(3*sqrt x) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    apply (mul_lt_mul_iff_left₀ (sqrt_pos.mpr hx0)).mp
    nlinarith [show δ*sqrt x*sqrt x=δ*x by rw [mul_assoc,← sq,sq_sqrt hx0.le]]
  obtain ⟨data⟩ := I.truncation rh x δ hbig hd h2 hdu
  have H := energy_tail I rh hbig hd hnδ (by norm_num : (0:ℝ)≤0.815) data (by
    intro i hi y hy
    have hg := I.maximal rh x hbig i (mem_indices.mp hi).1 (mem_indices.mp hi).2.1
    obtain ⟨hxy,_,hzy,free⟩ := free_piece hx0 hd hnδ hi hg.2 hy
    have hp := (powers_free (hx.trans hxy) hd.le hzy.le free).trans (pp_numeric hbig hxy hd.le hdx)
    have hE := formula_error_le hbig
    have hdy := mul_le_mul_of_nonneg_left hxy hd.le
    nlinarith)
  have hlg : 0 ≤ log (2/δ) := by
    apply log_nonneg
    apply (le_div_iff₀ hd).mpr
    nlinarith [hmax.2,show 0<x*(2-δ) by nlinarith]
  have hsmall : log (2/δ) ≤ log x := log_le_log (by positivity) ((div_le_iff₀ hd).mpr (by linarith))
  have hsquare := mul_self_le_mul_self hlg hsmall
  have hh := mul_le_mul_of_nonneg_right (show (log (2/δ))^2 ≤ (log x)^2 by nlinarith only [hsquare]) hd.le
  have hfac : 0≤spectralFactor := by norm_num [spectralFactor,stretch]
  have hh' := mul_le_mul_of_nonneg_left hh hfac
  have hn' : 0.499*0.815^2*δ*tail x N ≤ spectralFactor*(log x)^2 := by
    apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith only [H,hh']
  have H' := mul_le_mul_of_nonneg_right hn' hx0.le
  unfold spectralFactor stretch at H'
  calc
    _ = tail x N*(4*δ*x) := by rw [← hnδ]
    _ < _ := by nlinarith [show 0 < x*(log x)^2 by positivity]

end PrimeTail
