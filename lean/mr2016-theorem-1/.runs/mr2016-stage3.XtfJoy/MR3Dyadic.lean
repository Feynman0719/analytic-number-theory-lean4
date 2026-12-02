import MR3Weighted

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Complex
namespace MR2016

def twistedTerm (f : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℂ :=
  (f n:ℂ)*phase (-t) n

def prefixAt (f : ℕ → ℝ) (t : ℝ) (N : ℕ) := ∑ n ∈ Finset.range N, twistedTerm f t n

private lemma poly_term (f : ℕ → ℝ) (t : ℝ) {n : ℕ} (hn : 0<n) :
    (f n:ℂ)/(n:ℂ)^(1+(t:ℂ)*I) = (n:ℝ)⁻¹ • twistedTerm f t n := by
  have nn : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_add _ _ nn,Complex.cpow_one,Complex.cpow_def_of_ne_zero nn,←Complex.natCast_log]
  unfold twistedTerm phase
  simp only [div_eq_mul_inv,mul_inv_rev,←Complex.exp_neg,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_neg]
  rw [show -(↑(Real.log n)*((t:ℂ)*I))=I*(-(t:ℂ))*↑(Real.log n) by ring]
  ring

/-- A finite Abel reduction with an attained prefix and the exact closed real-x endpoints.
The index N denotes the first omitted integer; prefixAt sums n < N. -/
theorem dyadic_prefix_reduction (X t : ℝ) (hX : 2≤X) (f : ℕ → ℝ) :
    ∃ N ∈ Finset.Icc ⌈X⌉₊ (⌊2*X⌋₊+1),
      ‖dyadicF X t f‖ ≤ (2/X)*‖prefixAt f t N‖ := by
  let m := ⌈X⌉₊
  let k := ⌊2*X⌋₊
  have xm : X≤(m:ℝ) := Nat.le_ceil X
  have pm : 0<(m:ℝ) := by linarith
  have mk : m≤k := by
    apply Nat.le_floor
    have := Nat.ceil_lt_add_one (show 0≤X by linarith)
    change (⌈X⌉₊:ℝ)≤_; linarith
  let U := Finset.Icc m (k+1)
  obtain ⟨N,hN,mx⟩ := Finset.exists_max_image U (fun i => ‖prefixAt f t i‖)
    (Finset.nonempty_Icc.mpr (by omega : m≤k+1))
  refine ⟨N,hN,?_⟩
  let w := fun i : ℕ => (i:ℝ)⁻¹
  let B := ‖prefixAt f t N‖
  have wm : 0≤w m := inv_nonneg.mpr pm.le
  have wk : 0≤w k := inv_nonneg.mpr (by positivity)
  have wa {i j : ℕ} (hi : m ≤ i) (hij : i≤j) : w j≤w i :=
    inv_anti₀ (pm.trans_le (by exact_mod_cast hi)) (by exact_mod_cast hij)
  have top : ‖prefixAt f t (k+1)‖ ≤ B := mx _ (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have bot : ‖prefixAt f t m‖ ≤ B := mx _ (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
  have abel := Finset.sum_Ico_by_parts w (twistedTerm f t) (by omega : m<k+1)
  rw [Nat.add_sub_cancel] at abel
  have eq : dyadicF X t f = ∑ i ∈ Finset.Ico m (k+1), w i • twistedTerm f t i := by
    unfold dyadicF dyadicSet
    rw [Finset.Ico_add_one_right_eq_Icc]
    exact Finset.sum_congr rfl fun n hn => poly_term f t (by
      have := Finset.mem_Icc.mp hn
      exact Nat.cast_pos.mp (pm.trans_le (by exact_mod_cast this.1)))
  rw [eq,abel]
  have diff : (∑ i ∈ Finset.Ico m k, (w i-w (i+1)))=w m-w k := by
    rw [Finset.sum_Ico_eq_sub _ mk,Finset.sum_range_sub',Finset.sum_range_sub']; ring
  have mid : ‖∑ i ∈ Finset.Ico m k, (w (i+1)-w i) • prefixAt f t (i+1)‖ ≤ (w m-w k)*B := by
    apply (norm_sum_le ..).trans
    rw [←diff,Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (wa lo (by omega))),neg_sub]
    exact mul_le_mul_of_nonneg_left (mx _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)) (sub_nonneg.mpr (wa lo (by omega)))
  have a := norm_sub_le (w k • prefixAt f t (k+1)) (w m • prefixAt f t m)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg wk,Real.norm_of_nonneg wm] at a
  apply (norm_sub_le ..).trans
  change _+‖∑ i ∈ Finset.Ico m k, (w (i+1)-w i) • prefixAt f t (i+1)‖≤_
  apply (add_le_add a mid).trans
  have wx : w m≤1/X := by rw [one_div]; exact inv_anti₀ (by linarith) xm
  have hh : 0≤B := norm_nonneg _
  change _ ≤ (2/X)*B
  nlinarith [mul_le_mul_of_nonneg_left top wk,mul_le_mul_of_nonneg_left bot wm,mul_le_mul_of_nonneg_right wx hh,
    show (2/X)*B=2*((1/X)*B) by ring]
end MR2016
