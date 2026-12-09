import CutMellin
import ThetaReciprocity
open Complex Set MeasureTheory Filter
open scoped Topology
namespace QuadTwistZeroDetect
noncomputable section

def folded {q : ℕ} (j : Fin 2) (χ : DirichletCharacter ℂ q) (a : ℝ) (ε z : ℂ) : ℂ :=
  mellin (cutTheta j (fun n ↦ χ n) a) z +
    ε * (q:ℂ)^(-z) * mellin (cutTheta j (fun n ↦ χ⁻¹ n) (1/(q*a))) (-z)

theorem differentiable_folded {q : ℕ} [NeZero q] (j : Fin 2) (χ : DirichletCharacter ℂ q)
    {a : ℝ} (ha : 0 < a) (ε : ℂ) : Differentiable ℂ (folded j χ a ε) := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  apply Differentiable.add (differentiable_cutMellin j (fun n ↦ χ.norm_le_one n) ha)
  apply Differentiable.mul
  · apply Differentiable.const_mul
    exact differentiable_neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  · exact (differentiable_cutMellin j (fun n ↦ χ⁻¹.norm_le_one n) (by positivity)).comp differentiable_neg

theorem mellin_eq_folded {q : ℕ} [NeZero q] (j : Fin 2) (χ : DirichletCharacter ℂ q)
    {a : ℝ} (ha : 0 < a) (ε : ℂ)
    (hrec : ∀ t : ℝ, 0 < t → QuadTwist.thetaSeries j (fun n ↦ χ n) t =
      ε * QuadTwist.thetaSeries j (fun n ↦ χ⁻¹ n) (1/(q*t))) (z : ℂ) :
    mellin (QuadTwist.thetaSeries j (fun n ↦ χ n)) z = folded j χ a ε z := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  let A := cutTheta j (fun n ↦ χ n) a
  let B := cutTheta j (fun n ↦ χ⁻¹ n) (1/(q*a))
  let D := fun u : ℝ ↦ B ((q*u)⁻¹)
  have hB := convergent_cutMellin j (fun n ↦ χ⁻¹.norm_le_one n) (show 0 < 1/(q*a) by positivity) (-z)
  have hBi : MellinConvergent (fun t : ℝ ↦ B t⁻¹) z := by
    change MellinConvergent B (-z) at hB
    have ee : z / ((-1:ℝ):ℂ) = -z := by push_cast; ring
    rw [← ee] at hB
    simpa only [Real.rpow_neg_one] using (MellinConvergent.comp_rpow (f:=B) (s:=z) (by norm_num : (-1:ℝ) ≠ 0)).2 hB
  have hD : MellinConvergent D z := (MellinConvergent.comp_mul_left (f:=fun t : ℝ ↦ B t⁻¹) hq).2 hBi
  have Hd : mellin D z = (q:ℂ)^(-z)*mellin B (-z) := by
    simpa [D,mellin_comp_inv,smul_eq_mul] using
      mellin_comp_mul_left (fun t : ℝ ↦ B t⁻¹) z hq
  have eq : mellin (QuadTwist.thetaSeries j (fun n ↦ χ n)) z =
      mellin (fun u ↦ A u + ε • D u) z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=0)),
      ae_restrict_of_ae (μ:=volume) (s:=Ioi (0:ℝ)) (volume.ae_ne a)] with u hu hne
    congr 1
    rcases lt_or_gt_of_ne hne with h | h
    · have ht : 1/(q*a) < ((q:ℝ)*u)⁻¹ := by
        rw [one_div]; exact inv_lt_inv₀ (mul_pos hq ha) (mul_pos hq hu) |>.mpr (by gcongr)
      simp only [A,B,D,cutTheta,indicator_of_notMem (show u ∉ Ioi a from not_lt.mpr h.le),
        indicator_of_mem (show ((q:ℝ)*u)⁻¹ ∈ Ioi (1/(q*a)) from ht),zero_add,smul_eq_mul]
      simpa only [one_div] using hrec u hu
    · have ht : ¬ 1/(q*a) < ((q:ℝ)*u)⁻¹ := by
        rw [one_div,inv_lt_inv₀ (mul_pos hq ha) (mul_pos hq hu)]; nlinarith
      simp only [A,B,D,cutTheta,indicator_of_mem (show u ∈ Ioi a from h),
        indicator_of_notMem (show ((q:ℝ)*u)⁻¹ ∉ Ioi (1/(q*a)) from ht),smul_zero,add_zero]
  rw [eq, (hasMellin_add (convergent_cutMellin j (fun n ↦ χ.norm_le_one n) ha z)
    (hD.const_smul ε)).2,mellin_const_smul,Hd]
  simp [folded,B,smul_eq_mul,mul_assoc]

theorem norm_cutMellin_le_strip (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    {a : ℝ} (ha : 0 < a) (l r : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, l ≤ z.re → z.re ≤ r → ‖mellin (cutTheta j c a) z‖ ≤ K := by
  let f := cutTheta j c a
  let h := fun (t : ℝ) (u : ℝ) ↦ ‖(u:ℂ)^((t:ℂ)-1)*f u‖
  have hi (t : ℝ) : IntegrableOn (h t) (Ioi 0) := (convergent_cutMellin j hc ha (t:ℂ)).norm
  refine ⟨∫ u in Ioi 0, (h l u + h r u),integral_nonneg (fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)),?_⟩
  intro z hl hr
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (Eventually.of_forall fun u ↦ norm_nonneg _) ((hi l).add (hi r))
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro u hu
  change ‖(u:ℂ)^(z-1)*f u‖ ≤ h l u + h r u
  simp only [h,norm_mul,norm_cpow_eq_rpow_re_of_pos hu,sub_re,one_re,ofReal_re]
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rcases le_total u 1 with he | he
  · apply (Real.rpow_le_rpow_of_exponent_ge hu he (by linarith : l-1 ≤ z.re-1)).trans
    exact le_add_of_nonneg_right (Real.rpow_nonneg hu.le _)
  · apply (Real.rpow_le_rpow_of_exponent_le he (by linarith : z.re-1 ≤ r-1)).trans
    exact le_add_of_nonneg_left (Real.rpow_nonneg hu.le _)

theorem norm_theta_inverse {q : ℕ} (j : Fin 2) (χ : DirichletCharacter ℂ q) (u : ℝ) :
    ‖QuadTwist.thetaSeries j (fun n ↦ χ⁻¹ n) u‖ =
      ‖QuadTwist.thetaSeries j (fun n ↦ χ n) u‖ := by
  have e : QuadTwist.thetaSeries j (fun n ↦ χ⁻¹ n) u =
      star (QuadTwist.thetaSeries j (fun n ↦ χ n) u) := by
    simp only [QuadTwist.thetaSeries,star_mul',tsum_star, ← MulChar.star_apply',
      Complex.star_def, Complex.conj_ofReal]
  rw [e,norm_star]

theorem norm_cutMellin_zero_re (j : Fin 2) (c : ℕ → ℂ) {a : ℝ} (ha : 0 < a)
    {z : ℂ} (hz : z.re = 0) : ‖mellin (cutTheta j c a) z‖ ≤
      ∫ u in Ioi a, ‖QuadTwist.thetaSeries j c u‖/u := by
  rw [cutMellin_eq j c ha]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (ha.trans hu),sub_re,hz,one_re,
    zero_sub,Real.rpow_neg_one,div_eq_inv_mul]


end
end QuadTwistZeroDetect
