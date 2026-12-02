/-
Copyright (c) 2026 Expdb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Expdb contributors
-/
import FiniteMean
open MeasureTheory Real Complex Filter Topology BigOperators Set Expdb Expdb.L2Bump
open scoped FourierTransform SchwartzMap ContDiff
noncomputable section
set_option autoImplicit false
namespace Ingham

set_option maxHeartbeats 600000 in
/-- Plancherel identity before any frequency separation, adapted from
Expdb.Fourier.L2Integral.weighted_l2_identity (e5010ca1). -/
private theorem smooth_energy {ι : Type*} [Fintype ι] (a : ι → ℂ) (ξ : ι → ℝ)
    (N : ℝ) (hN : 0 < N) (t₀ : ℝ) :
    let c := fun r => a r * 𝐞 (ξ r * t₀)
    let G : 𝓢(ℝ, ℂ) := ∑ r, c r • bumpShift (N * ξ r)
    ∫ t : ℝ, ‖expSum a ξ t‖^2 * ‖bumpFourier ((t-t₀)/N)‖^2 =
      N * ∫ x : ℝ, ‖G x‖^2 := by
  intro c G
  classical
  have hfourier (u : ℝ) :
      (𝓕 G : 𝓢(ℝ, ℂ)) u = expSum a ξ (t₀ + N * u) * bumpFourier u := by
    change (SchwartzMap.fourierTransformCLM ℂ
      (∑ r, c r • bumpShift (N * ξ r))) u = _
    rw [map_sum]
    simp_rw [map_smul]
    have hsum_apply (s : Finset ι) (f : ι → 𝓢(ℝ, ℂ)) :
        (∑ r ∈ s, f r) u = ∑ r ∈ s, f r u := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert r s hrs ih =>
          simp [Finset.sum_insert, hrs, ih]
    rw [hsum_apply Finset.univ]
    simp_rw [smul_apply, smul_eq_mul]
    have hshift (r : ι) :
        SchwartzMap.fourierTransformCLM ℂ (bumpShift (N * ξ r)) u =
          𝐞 ((N * ξ r) * u) * bumpFourier u := by
      rw [SchwartzMap.fourierTransformCLM_apply]
      rw [SchwartzMap.fourier_coe]
      exact fourier_bumpShift (N * ξ r) u
    simp_rw [hshift]
    rw [show (∑ r, c r * (𝐞 ((N * ξ r) * u) * bumpFourier u)) =
        (∑ r, c r * 𝐞 ((N * ξ r) * u)) * bumpFourier u by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring]
    apply congrArg (fun z : ℂ => z * bumpFourier u)
    unfold expSum
    apply Finset.sum_congr rfl
    intro r _
    simp only [c]
    calc
      a r * 𝐞 (ξ r * t₀) * 𝐞 ((N * ξ r) * u) =
          a r * (𝐞 (ξ r * t₀) * 𝐞 ((N * ξ r) * u)) := by ring
      _ = a r * 𝐞 (ξ r * (t₀ + N * u)) := by
        simp only [Real.fourierChar_apply]
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring
  let H : ℝ → ℝ := fun u => ‖(𝓕 G : 𝓢(ℝ, ℂ)) u‖ ^ 2
  have hrewrite : (fun t : ℝ =>
      ‖expSum a ξ t‖ ^ 2 * ‖bumpFourier ((t - t₀) / N)‖ ^ 2) =
      fun t => H ((1 / N) * t + (-t₀ / N)) := by
    funext t
    rw [show (1 / N) * t + -t₀ / N = (t - t₀) / N by
      field_simp
      ring]
    have hu : t₀ + N * ((t - t₀) / N) = t := by
      field_simp
      ring
    simp only [H, hfourier, hu, norm_mul, mul_pow]
  rw [hrewrite]
  let K : ℝ → ℝ := fun x => H (x + (-t₀ / N))
  change ∫ t : ℝ, K ((1 / N) * t) = N * ∫ x : ℝ, ‖G x‖^2
  rw [Measure.integral_comp_mul_left K (1 / N)]
  rw [show (∫ y : ℝ, K y) = ∫ y : ℝ, H y by
    exact integral_add_right_eq_self H (-t₀ / N)]
  rw [show (∫ y : ℝ, H y) = ∫ x : ℝ, ‖G x‖^2 from SchwartzMap.integral_norm_sq_fourier G]
  simp [abs_of_pos hN]

private theorem local_count {K : ℕ} (N x : ℝ) (hN : 4*π ≤ N)
    (n : Finset.Icc 1 K) (hn : |x-N*Real.log n.val/(2*π)| ≤ 1/4) :
    (((Finset.univ : Finset (Finset.Icc 1 K)).filter (fun m => |x-N*Real.log m.val/(2*π)| ≤ 1/4)).card : ℝ)
      ≤ 1+ 4*π*n.val/N := by
  classical
  have pos := Real.pi_pos
  have hN0 : 0<N := by linarith
  let R := 2*π*n.val/N
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let S := (Finset.univ : Finset (Finset.Icc 1 K)).filter (fun m => |x-N*Real.log m.val/(2*π)| ≤ 1/4)
  have bound (m : Finset.Icc 1 K) (hm : m ∈ S) : |(m.val:ℝ)-n.val| ≤ R := by
    have hm' := (Finset.mem_filter.mp hm).2
    have hi := Finset.mem_Icc.mp n.property
    have hj := Finset.mem_Icc.mp m.property
    have pn : 0 < (n.val:ℝ) := by exact_mod_cast hi.1
    have pm : 0 < (m.val:ℝ) := by exact_mod_cast hj.1
    have diff : |Real.log m.val - Real.log n.val| ≤ π/N := by
      rw [abs_le]
      obtain ⟨a,b⟩ := abs_le.mp hn
      obtain ⟨c,d⟩ := abs_le.mp hm'
      field_simp at a b c d ⊢
      constructor <;> nlinarith
    rw [abs_le] at diff ⊢
    have lelog (u v : ℝ) (hu : 0<u) (hv : 0<v) : (v-u)/v ≤ Real.log v-Real.log u := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hv hu)
      rw [Real.log_div hv.ne' hu.ne', inv_div] at h
      linarith [show (v-u)/v=1-u/v by field_simp]
    have h1 := (lelog _ _ pn pm).trans diff.2
    have h2 := (lelog _ _ pm pn).trans (by linarith [diff.1] : Real.log n.val-Real.log m.val ≤ π/N)
    rw [div_le_div_iff₀ pm hN0] at h1
    rw [div_le_div_iff₀ pn hN0] at h2
    have hm2 : (m.val:ℝ) ≤ 2*n.val := by
      by_contra! notle
      nlinarith [mul_nonneg (sub_nonneg.mpr hN) (show 0 ≤ (m.val:ℝ)-n.val by linarith), mul_pos pos (sub_pos.mpr notle)]
    dsimp [R]; rw [neg_div',div_le_iff₀ hN0,le_div_iff₀ hN0]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hm2 pos.le,mul_nonneg pn.le pos.le]
  have sub : S.image Subtype.val ⊆ Finset.Icc (n.val-⌊R⌋₊) (n.val+⌊R⌋₊) := by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hk
    have h := abs_le.mp (bound m hm)
    apply Finset.mem_Icc.mpr
    have h1 : m.val - n.val ≤ ⌊R⌋₊ := by
      by_cases hh : n.val ≤ m.val
      · apply Nat.le_floor; rw [Nat.cast_sub hh]; linarith [h.2]
      · omega
    have h2 : n.val - m.val ≤ ⌊R⌋₊ := by
      by_cases hh : m.val ≤ n.val
      · apply Nat.le_floor; rw [Nat.cast_sub hh]; linarith [h.1]
      · omega
    omega
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Nat.card_Icc] at card
  have h' : S.card ≤ 1+2*⌊R⌋₊ := by omega
  have h'' : (S.card : ℝ) ≤ 1+2*(⌊R⌋₊:ℝ) := by exact_mod_cast h'
  change (S.card:ℝ) ≤ _
  dsimp [R] at h''
  linarith [Nat.floor_le hR,show R = 2*π*n.val/N by rfl,
    show 4*π*n.val/N = 2*R by dsimp [R]; ring]

private def freq (n : ℕ) := -Real.log n/(2*π)

private theorem bump_energy (K : ℕ) (a : ℕ → ℂ) (N t₀ : ℝ) (hN : 4*π ≤ N) :
    let S := Finset.Icc 1 K
    let c := fun n : S => a n * 𝐞 (freq n * t₀)
    let G : 𝓢(ℝ,ℂ) := ∑ n : S, c n • bumpShift (N*freq n)
    (∫ x : ℝ, ‖G x‖^2) ≤ ∑ n : S, (1+4*π*n.val/N)*‖a n‖^2 := by
  intro S c G
  classical
  let u (n : S) (x : ℝ) := c n * (bump (x+N*freq n):ℂ)
  have hu (n : S) (x : ℝ) : ‖u n x‖^2 = ‖a n‖^2*(bump (x+N*freq n))^2 := by
    simp [u,c,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hG (x : ℝ) : G x = ∑ n : S, u n x := by
    change (∑ n : S, c n • bumpShift (N*freq n)) x = _
    induction (Finset.univ : Finset S) using Finset.induction with
    | empty => simp
    | insert n s hn ih => simp [Finset.sum_insert hn,ih,u,bumpShift_apply]
  have hN0 : 0 < N := by linarith [Real.pi_pos]
  let k (n : S) := 1+4*π*n.val/N
  have point (x : ℝ) : ‖G x‖^2 ≤ ∑ n : S, k n * ‖u n x‖^2 := by
    let A := (Finset.univ : Finset S).filter (fun n => |x-N*Real.log n.val/(2*π)| ≤ 1/4)
    have outside {n : S} (hn : n ∉ A) : u n x = 0 := by
      suffices bump (x+N*freq n) = 0 by simp [u,this]
      by_contra nz
      apply hn
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      convert bump_supp _ nz using 2
      unfold freq; ring
    have red : ∑ n : S, u n x = ∑ n ∈ A, u n x :=
      (Finset.sum_subset (Finset.subset_univ _) (fun n _ hn => outside hn)).symm
    rw [hG,red]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul A (f := fun _ => (1:ℝ))
      (g := fun n => ‖u n x‖^2) (r := fun n => ‖u n x‖) (by simp) (by intros; positivity) (by simp)
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.mul_sum] at cs
    apply cs.trans
    apply le_trans (Finset.sum_le_sum (g := fun n => k n*‖u n x‖^2) ?_) _
    · intro n hn
      exact mul_le_mul_of_nonneg_right (local_count N x hN n (Finset.mem_filter.mp hn).2) (sq_nonneg _)
    · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro n _ _; dsimp [k]; positivity
  have bi (n : S) : Integrable (fun x => (bump (x+N*freq n))^2) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_add_right_eq_self (fun x : ℝ => (bump x)^2),bump_l2norm]; norm_num
  have ui (n : S) : Integrable (fun x => k n*‖u n x‖^2) := by
    simp_rw [hu]; exact ((bi n).const_mul _).const_mul _
  apply le_trans (integral_mono ((memLp_two_iff_integrable_sq_norm G.continuous.aestronglyMeasurable).mp
    (G.memLp 2 volume)) (integrable_finsetSum _ (fun n _ => ui n)) point) _
  rw [integral_finsetSum _ (fun n _ => ui n)]
  apply Finset.sum_le_sum
  intro n _
  simp_rw [hu,integral_const_mul, integral_add_right_eq_self (fun x : ℝ => (bump x)^2),bump_l2norm,mul_one]
  rfl

/-- A weighted mean value inequality. The frequency cost is proportional to n
at each coefficient, uniformly in the degree of the Dirichlet polynomial. -/
theorem weighted_mean : ∃ C : ℝ, 0<C ∧ ∀ (K : ℕ) (a : ℕ → ℂ) (H V : ℝ), H ≤ V →
    (∫ t in H..V, ‖polynomial K a t‖^2) ≤ C*∑ n ∈ Finset.Icc 1 K, (V-H+n)*‖a n‖^2 := by
  classical
  obtain ⟨c,δ,hc,hδ,hlow⟩ := bumpFourier_lower_bound
  let D := 8*π+1/δ
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨D/c,div_pos hD hc,?_⟩
  intro K a H V hv
  let N := 4*π+(V-H)/δ
  have hN : 4*π ≤ N := by dsimp [N]; linarith [div_nonneg (sub_nonneg.mpr hv) hδ.le]
  have hNp : 0<N := by linarith [Real.pi_pos]
  let S := Finset.Icc 1 K
  let ξ := fun n : S => freq n.val
  let F := expSum (fun n : S => a n) ξ
  let W := fun t : ℝ => ‖bumpFourier ((t-H)/N)‖^2
  have rep (t : ℝ) : F t = polynomial K a t := by
    unfold F expSum polynomial
    rw [← Finset.sum_coe_sort S]
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    simp only [Real.fourierChar_apply,wave,ξ,freq,ofReal_mul,ofReal_div,ofReal_neg,ofReal_ofNat]
    congr 1; field_simp
  have hF : Continuous F := expSum_continuous ..
  have hW : Integrable W := (bumpFourier_sq_integrable.comp_div hNp.ne').comp_sub_right H
  have hi : Integrable (fun t => ‖F t‖^2*W t) := by
    apply (hW.const_mul ((∑ n : S, ‖a n‖)^2)).mono'
    · apply Continuous.aestronglyMeasurable
      exact (hF.norm.pow 2).mul ((bumpFourier_continuous.comp (by fun_prop)).norm.pow 2)
    · apply Eventually.of_forall
      intro t
      rw [Real.norm_of_nonneg (by dsimp [W]; positivity)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_sum_le _ _).trans_eq (by simp)
  have whole := smooth_energy (fun n : S => a n) ξ N hNp H
  have en := bump_energy K a N H hN
  have hh : c * (∫ t in H..V, ‖F t‖^2) ≤ N*∑ n : S, (1+4*π*n.val/N)*‖a n‖^2 := by
    rw [intervalIntegral.integral_of_le hv,← integral_Icc_eq_integral_Ioc,← integral_const_mul]
    apply le_trans (setIntegral_mono_on ((continuous_const.mul (hF.norm.pow 2)).integrableOn_Icc)
      hi.integrableOn measurableSet_Icc ?_) _
    · intro t ht
      have w : c ≤ W t := hlow _ (by
        rw [abs_div,abs_of_pos hNp,abs_of_nonneg (sub_nonneg.mpr ht.1), div_le_iff₀ hNp]
        dsimp [N]; rw [mul_add,show δ*((V-H)/δ) = V-H by field_simp]; linarith [ht.2,mul_nonneg hδ.le Real.pi_pos.le])
      simpa [mul_comm] using mul_le_mul_of_nonneg_left w (sq_nonneg ‖F t‖)
    · apply (setIntegral_le_integral hi (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      exact whole.le.trans (mul_le_mul_of_nonneg_left en hNp.le)
  rw [Finset.mul_sum] at hh
  simp_rw [← rep]
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm _ c,Finset.mul_sum,← Finset.sum_coe_sort S]
  apply hh.trans
  apply Finset.sum_le_sum
  intro n _
  have hn : 1 ≤ (n.val : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp n.property).1
  rw [← mul_assoc,← mul_assoc, mul_add,mul_one,show N*(4*π*↑n.val/N)=4*π*n.val by field_simp]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  dsimp [N,D]
  have hπ := Real.pi_pos
  have hVD := sub_nonneg.mpr hv
  have h1 := mul_nonneg (sub_nonneg.mpr hn) hπ.le
  have h2 := mul_nonneg hVD hπ.le
  have h3 := mul_nonneg (show 0≤(n.val:ℝ) by positivity) (inv_nonneg.mpr hδ.le)
  rw [div_eq_mul_inv,one_div]; nlinarith

#print axioms smooth_energy
#print axioms local_count
#print axioms freq
#print axioms bump_energy
end Ingham
