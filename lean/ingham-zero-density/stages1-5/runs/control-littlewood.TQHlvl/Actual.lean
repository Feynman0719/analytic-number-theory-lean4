import JensenEdge
import GrowthInput
import Mathlib.NumberTheory.ZetaValues
noncomputable section
set_option autoImplicit false
open Complex Set Metric
open scoped BigOperators ComplexConjugate
namespace Ingham

theorem right_zeta_lower (t : ℝ) : 1/4 ≤ (riemannZeta (2+t*I)).re := by
  let z : ℂ := 2 + t*I
  let f (n : ℕ) : ℂ := 1 / ((n:ℂ)+1)^z
  let g (n : ℕ) : ℝ := 1 / (n:ℝ)^2
  have hg : Summable g := hasSum_zeta_two.summable
  have hnorm (n : ℕ) : ‖f n‖ = g (n+1) := by
    change ‖1 / ((n:ℂ)+1)^z‖ = _
    rw [norm_div,norm_one,← Nat.cast_one (R := ℂ),← Nat.cast_add,
      norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    simp [g,z]
  have hf : Summable f := Summable.of_norm <| by
    simpa only [hnorm] using (summable_nat_add_iff (f := g) 1).mpr hg
  have hζ : riemannZeta z = 1 + ∑' n, f (n+1) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp [z])]
    change ∑' n, f n = _
    rw [← hf.sum_add_tsum_nat_add 1]; simp [f]
  have htail : ‖∑' n, f (n+1)‖ ≤ Real.pi^2/6-1 := by
    calc
      _ ≤ ∑' n, ‖f (n+1)‖ := norm_tsum_le_tsum_norm ((summable_nat_add_iff ..).mpr hf.norm)
      _ = _ := by
        simp_rw [hnorm]
        have h := hg.sum_add_tsum_nat_add 2
        rw [show ∑' n, g n = Real.pi^2/6 from hasSum_zeta_two.tsum_eq] at h
        simp [Finset.sum_range_succ,g] at h ⊢
        simp_rw [show ∀ n : ℕ, (n:ℝ)+1+1 = n+2 by intro n; ring]
        linarith
  change _ ≤ (riemannZeta z).re
  rw [hζ,add_re,one_re]
  have := (abs_le.mp (abs_re_le_norm (∑' n, f (n+1)))).1
  nlinarith [Real.pi_lt_d2, Real.pi_pos,
    mul_self_lt_mul_self Real.pi_pos.le Real.pi_lt_d2]

/-- Pole-cleared analytic reflection of the real part on a horizontal line. -/
def reflectZeta (t : ℝ) (z : ℂ) :=
  (z-t*I-1)*riemannZeta₁ (z+t*I) + (z+t*I-1)*riemannZeta₁ (z-t*I)

private theorem reflect_value (x t : ℝ) (ht : 0 < t) :
    reflectZeta t x = (2 * ((x-1)^2+t^2) * (riemannZeta (x+t*I)).re : ℝ) := by
  let s : ℂ := x+t*I
  have hn : s ≠ 1 := by intro h; have := congrArg Complex.im h; simp [s] at this; linarith
  have hn' : conj s ≠ 1 := by intro h; apply hn; simpa using congrArg (starRingEnd ℂ) h
  have h₁ {z : ℂ} (h : z ≠ 1) : riemannZeta₁ z = (z-1)*riemannZeta z := by
    rw [riemannZeta_eq_inv_sub_mul h]; field_simp
  have he : (x:ℂ)-t*I = conj s := by simp [s,sub_eq_add_neg]
  unfold reflectZeta
  change (_-1)*riemannZeta₁ s + (s-1)*riemannZeta₁ _ = _
  rw [he,h₁ hn,h₁ hn',riemannZeta_conj]
  change _ = ((2*((x-1)^2+t^2)*(riemannZeta s).re : ℝ):ℂ)
  apply Complex.ext <;> simp only [ofReal_re,ofReal_im] <;> simp [s,mul_re,mul_im] <;> ring

theorem quarter_growth (s : ℂ) (hs : 1/4 ≤ s.re) :
    ‖riemannZeta₁ s‖ ≤ ‖s‖ * (1 + (‖s‖+1)*4) := by
  have hp : 0 < s.re := by linarith
  have hrem := ClassicalZFR.mellin_bound hp
  have hr : ‖ClassicalZFR.remainder s‖ ≤ 4 :=
    hrem.trans ((div_le_iff₀ hp).mpr (by linarith))
  rw [ClassicalZFR.entireFormula hp,norm_mul]
  gcongr
  calc
    _ ≤ ‖(1:ℂ)‖ + ‖(s-1)*ClassicalZFR.remainder s‖ := norm_sub_le ..
    _ ≤ _ := by rw [norm_one,norm_mul]; gcongr; simpa using norm_sub_le s (1:ℂ)

private theorem reflect_bound {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : z ∈ sphere (2:ℂ) (7/4)) :
    ‖reflectZeta t z‖ ≤ 2*(5+t)*(4+t)*(1+4*(5+t)) := by
  have hn : ‖z-2‖ = 7/4 := by simpa [mem_sphere, dist_eq_norm] using hz
  have hre := (abs_le.mp (abs_re_le_norm (z-2))).1
  simp only [sub_re, re_ofNat] at hre
  have hz' : ‖z‖ ≤ 4 := by
    have h := norm_add_le (z-2) (2:ℂ)
    rw [sub_add_cancel,hn] at h
    norm_num at h; linarith
  have tn : ‖(t:ℂ)*I‖ = t := by simp [abs_of_nonneg ht]
  have h1 : ‖z+t*I‖ ≤ 4+t := (norm_add_le ..).trans (by rw [tn]; linarith)
  have h2 : ‖z-t*I‖ ≤ 4+t := (norm_sub_le ..).trans (by rw [tn]; linarith)
  have est {s : ℂ} (h : ‖s‖ ≤ 4+t) (hs : 1/4 ≤ s.re) :
      ‖riemannZeta₁ s‖ ≤ (4+t)*(1+4*(5+t)) := by
    apply (quarter_growth s hs).trans
    rw [mul_comm (‖s‖ + 1) 4]; apply mul_le_mul h _ (by positivity) (by linarith)
    linarith
  have plus := est h1 (by simp; linarith)
  have minus := est h2 (by simp; linarith)
  have sub1 {s : ℂ} (h : ‖s‖ ≤ 4+t) : ‖s-1‖ ≤ 5+t := (norm_sub_le ..).trans (by simp; linarith)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  have A := mul_le_mul (sub1 h2) plus (norm_nonneg _) (by linarith)
  have B := mul_le_mul (sub1 h1) minus (norm_nonneg _) (by linarith)
  linarith

private theorem zeta_edge_count {a t H : ℝ} (ha : 3/8 ≤ a) (ht : 0 < t) (htH : t ≤ H) :
    ∃ S : Finset ℝ, (∀ x ∈ Icc a 2, (riemannZeta (x+t*I)).re = 0 → x ∈ S) ∧
    (S.card : ℝ) ≤ Real.log (20*(5+H)^3) / Real.log (14/13) := by
  let M := 2*(5+t)*(4+t)*(1+4*(5+t))
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [sq_nonneg t, pow_pos ht 3]
  have Hc := reflect_value 2 t ht
  change reflectZeta t (2:ℝ) = (((2*((2-1)^2+t^2)*(riemannZeta ((2:ℝ)+t*I)).re : ℝ)):ℂ) at Hc
  have hp : 1/2 ≤ 2*(1+t^2)*(riemannZeta (2+t*I)).re := by
    have := right_zeta_lower t
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ (riemannZeta (2+t*I)).re by linarith)]
  have hnorm : 1/2 ≤ ‖reflectZeta t 2‖ := by
    have hcast : reflectZeta t 2 = ((2*(1+t^2)*(riemannZeta (2+t*I)).re : ℝ):ℂ) := by
      convert Hc using 1; norm_num
    rw [hcast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    exact hp
  have hc : reflectZeta t 2 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hg : AnalyticOnNhd ℂ (reflectZeta t) (closedBall 2 (7/4)) := by
    have he := differentiable_riemannZeta₁.analyticAt
    intro z _
    unfold reflectZeta
    fun_prop (disch := exact he _)
  obtain ⟨S,hS,hcard⟩ := edge_crossings_of_disk (g := reflectZeta t) (a := a) (b := 2) (r := 13/8)
    (by norm_num) (by norm_num : (13/8:ℝ) < 7/4) hM (by linarith) hg (by simpa using hc)
    (by simpa using fun z hz => reflect_bound ht.le (z:=z) hz)
    (f := fun x => riemannZeta (x+t*I)) (by intro x _ hx; simp [reflect_value x t ht,hx])
  refine ⟨S,hS,hcard.trans ?_⟩
  norm_num at hcard ⊢
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply Real.log_le_log (div_pos (by linarith) (by simpa using norm_pos_iff.mpr hc))
  apply (div_le_iff₀ (by simpa using norm_pos_iff.mpr hc)).mpr
  have hh : 0 < 5+t := by linarith
  have mono := pow_le_pow_left₀ hh.le (show 5+t ≤ 5+H by linarith) 3
  have hH : 0 < H := ht.trans_le htH
  dsimp [M]
  nlinarith [mul_nonneg (show 0 ≤ 20*(5+H)^3 by positivity) (sub_nonneg.mpr hnorm),
    pow_pos ht 3, sq_nonneg t]

/-- Unconditional logarithmic horizontal error for the actual zeta function,
uniform in σ and the sufficiently small admissible boundary displacement. -/
theorem zeta_littlewood_error {σ T : ℝ} (hs : 1/2 ≤ σ) (hs' : σ ≤ 1) (hT : 2 ≤ T) :
    ∀ᶠ e in nhdsWithin (0:ℝ) (Ioi 0),
    |2*Real.pi*(∑ p ∈ (zeroRegion_finite σ T).toFinset,
        (p.re-(σ-e))*(analyticOrderNatAt riemannZeta p : ℝ)) -
      ((∫ t in e..(T+e), Real.log ‖riemannZeta ((σ-e:ℝ)+t*I)‖) -
       ∫ t in e..(T+e), Real.log ‖riemannZeta (2+t*I)‖)| ≤
      (2 * Real.log (20*(6+T)^3) / Real.log (14/13) + 3) * Real.pi * 2 := by
  have large := zeta_littlewood hs' (show 0 < T by linarith)
  filter_upwards [large, (eventually_lt_nhds (show (0:ℝ) < 1/8 by norm_num)).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with e hf he he'
  change 0 < e at he'
  have ha : 3/8 ≤ σ-e := by linarith
  obtain ⟨B,U,hm,hlog,hformula⟩ := hf
  obtain ⟨SB,hB,cB⟩ := zeta_edge_count ha he' (show e ≤ 1+T by linarith)
  obtain ⟨SU,hU,cU⟩ := zeta_edge_count ha (show 0 < T+e by linarith) (show T+e ≤ 1+T by linarith)
  have hright (t : ℝ) (_ : t ∈ Icc e (T+e)) (hz : (riemannZeta ((2:ℝ)+t*I)).re = 0) :
      t ∈ (∅ : Finset ℝ) := by
    have h := right_zeta_lower t
    norm_num at hz
    linarith
  have hraw := boundary_error_crossings (by linarith : σ-e ≤ 2) (by linarith : e ≤ T+e)
    hm (by simpa only [ofReal_add] using hlog) SB SU ∅ hB hU hright
  simp only [Finset.card_empty,Nat.cast_zero,add_zero] at hraw
  have hc : (SB.card + SU.card + 3 : ℝ) ≤
      2 * Real.log (20 * (6+T)^3) / Real.log (14/13) + 3 := by
    rw [show (6:ℝ)+T = 5+(1+T) by ring]
    rw [mul_div_assoc]
    linarith
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc Real.pi_pos.le)
    (show 0 ≤ 2-(σ-e) by linarith)
  have hnn : 0 ≤ (2 * Real.log (20*(6+T)^3) / Real.log (14/13) + 3)*Real.pi :=
    mul_nonneg (le_trans (by positivity) hc) Real.pi_pos.le
  have hw' := mul_le_mul_of_nonneg_left (show 2-(σ-e) ≤ 2 by linarith) hnn
  rw [hformula, show ∀ A B C : ℝ, A+B-C-A = B-C by intros; ring]
  exact hraw.trans (hw.trans hw')
end Ingham
