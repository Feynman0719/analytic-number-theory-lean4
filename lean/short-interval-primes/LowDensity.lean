import Reflection
import MiddleZeros
noncomputable section
set_option autoImplicit false
open Complex Set Filter Real Ingham
open scoped Topology ComplexConjugate
namespace ShortPrimes

def mass (x : ℝ) (S : Finset ℂ) :=
  ∑ p ∈ S, (analyticOrderNatAt riemannZeta p:ℝ)*x^(p.re-1)

private theorem positive_mass_bound {q : ℝ} (hq : 0<q) (cut : q<3/8) :
    ∃ K : ℝ, 0<K ∧ ∀ x U : ℝ, 2≤x → 2≤U → U≤x^q →
    ∀ S : Finset ℂ, (∀ p ∈ S, riemannZeta p=0 ∧ p.re≤7/8 ∧ 0<p.im ∧ p.im≤U) →
    mass x S ≤ K*((1+Real.log x)^4/x^((1-8/3*q)/8) + Real.log x/x^(1/2-q)) := by
  classical
  obtain ⟨K,k,middle⟩ := middle_mass_bound hq cut
  obtain ⟨G,g,count⟩ := InghamFinish.critical_line_count
  refine ⟨K+G,by positivity,?_⟩
  intro x U hx hu cap S H
  have xp : 0<x := by linarith
  let S₁ := S.filter (fun p => 1/2 ≤ p.re)
  let S₀ := S.filter (fun p => ¬1/2 ≤ p.re)
  have b1 := middle x U hx hu cap S₁ (by
    intro p hp
    obtain ⟨i,r⟩ := Finset.mem_filter.mp hp
    obtain ⟨z,b,l,u⟩ := H p i
    exact ⟨⟨z,r,l,u⟩,b⟩)
  have cnt := (lower_half_count S₀ (by
    intro p hp
    obtain ⟨i,r⟩ := Finset.mem_filter.mp hp
    obtain ⟨z,_,l,u⟩ := H p i
    exact ⟨z,le_of_not_ge r,l,u⟩)).trans (count U hu)
  have lx := log_nonneg (by linarith : 1≤x)
  have lc : Real.log U≤Real.log x := log_le_log (by linarith) (cap.trans (by simpa using rpow_le_rpow_of_exponent_le (by linarith : 1≤x) (by linarith : q≤1)))
  have b0 : mass x S₀ ≤ G*Real.log x/x^(1/2-q) := by
    calc mass x S₀ ≤ ∑ p ∈ S₀, (analyticOrderNatAt riemannZeta p:ℝ)*x^(-(1/2):ℝ) := by
           apply Finset.sum_le_sum; intro p hp
           apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
           exact rpow_le_rpow_of_exponent_le (by linarith : 1≤x) (by have r : ¬1/2≤p.re := (Finset.mem_filter.mp hp).2; linarith)
         _ = _ := (Finset.sum_mul ..).symm
         _ ≤ (G*x^q*Real.log x)*x^(-(1/2):ℝ) := by
           apply mul_le_mul_of_nonneg_right _ (rpow_nonneg xp.le _)
           exact cnt.trans (mul_le_mul (mul_le_mul_of_nonneg_left cap g.le) lc (log_nonneg (by linarith)) (by positivity))
         _ = _ := by rw [rpow_sub xp,rpow_neg xp.le]; field_simp
  have spl : mass x S=mass x S₁+mass x S₀ := (Finset.sum_filter_add_sum_filter_not S _ _).symm
  rw [spl]
  let J := (1+Real.log x)^4/x^((1-8/3*q)/8)
  let P := Real.log x/x^(1/2-q)
  change mass x S₁≤ K*((1+Real.log x)^4)/_ at b1
  change mass x S₀≤ G*Real.log x/_ at b0
  rw [mul_div_assoc] at b1 b0
  change mass x S₁≤ K*J at b1
  change mass x S₀≤ G*P at b0
  change _≤(K+G)*(J+P)
  nlinarith [mul_nonneg k.le (show 0≤P by dsimp [P]; positivity),mul_nonneg g.le (show 0≤J by dsimp [J]; positivity)]

/-- Both signs of the ordinate, the real axis, and all multiplicities. -/
theorem mass_below_seven_eighths {q : ℝ} (hq : 0<q) (cut : q<3/8) (U : ℝ→ℝ)
    (hu : ∀ᶠ x in atTop, 2≤U x ∧ U x≤x^q) :
    Tendsto (fun x => mass x ((stripZeros_finite (U x)).toFinset.filter (fun p => p.re≤7/8)))
      atTop (𝓝 0) := by
  classical
  obtain ⟨K,hK,bnd⟩ := positive_mass_bound hq cut
  let k := (1-(8/3)*q)/8
  have kp : 0<k := by dsimp [k]; linarith
  let B := fun x : ℝ => K*((1+Real.log x)^4/x^k+Real.log x/x^(1/2-q))
  have lim : Tendsto B atTop (𝓝 0) := by
    have l := (isLittleO_log_rpow_rpow_atTop (4:ℝ) kp).tendsto_div_nhds_zero
    have u := (isLittleO_log_rpow_atTop (by linarith : 0<1/2-q)).tendsto_div_nhds_zero
    have w : Tendsto (fun x : ℝ => (1+Real.log x)^4/x^k) atTop (𝓝 0) := by
      have v := l.const_mul 16
      simp only [mul_zero,Real.rpow_ofNat] at v
      apply squeeze_zero' _ _ v
      · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
        exact div_nonneg (by positivity) (rpow_nonneg (by linarith) _)
      · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (1:ℝ)] with x hlo hx
        rw [← mul_div_assoc,div_le_div_iff_of_pos_right (rpow_pos_of_pos (by linarith) k)]
        have H : (1+Real.log x)^4≤(2*Real.log x)^4 := by gcongr; linarith
        linarith only [H]
    simpa [B] using (w.add u).const_mul K
  have fin := bounded_height_mass 0
  have upper := (lim.add lim).add fin
  simp only [add_zero] at upper
  apply squeeze_zero' _ _ upper
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    unfold mass; positivity
  filter_upwards [hu,eventually_ge_atTop (2:ℝ)] with x cap hx
  let S := (stripZeros_finite (U x)).toFinset.filter (fun p => p.re≤7/8)
  let P := S.filter (fun p => 0<p.im)
  let N := (S.filter (fun p => ¬0<p.im)).filter (fun p => p.im≠0)
  let R := (S.filter (fun p => ¬0<p.im)).filter (fun p => ¬p.im≠0)
  have info (p : ℂ) (hp : p∈S) : p∈stripZeros (U x) ∧ p.re≤7/8 := by simpa [S] using hp
  have pos := bnd x (U x) hx cap.1 cap.2 P (by
    intro p hp; obtain ⟨mem,hi⟩ := Finset.mem_filter.mp hp; obtain ⟨⟨_,_,l,z⟩,r⟩ := info p mem
    exact ⟨z,r,hi,(le_abs_self _).trans l⟩)
  have neg := bnd x (U x) hx cap.1 cap.2 (N.image (fun p => conj p)) (by
    intro p hp; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hn,ne⟩ := Finset.mem_filter.mp hv; obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hn
    obtain ⟨⟨_,_,l,z⟩,r⟩ := info v hs
    exact ⟨by rw [riemannZeta_conj,z,map_zero],r,by simp only [conj_im]; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hi) ne),
      (neg_le_abs _).trans l⟩)
  have negeq : mass x (N.image (fun p => conj p))=mass x N := by
    unfold mass; rw [Finset.sum_image (starRingEnd ℂ).injective.injOn]
    apply Finset.sum_congr rfl; intro p hp
    have z := (info p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1.2.2.2
    rw [zeta_multiplicity_conj z,conj_re]
  rw [negeq] at neg
  have axis : mass x R≤ mass x (stripZeros_finite 0).toFinset := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hp
      have r := (info p (Finset.mem_filter.mp mem).1).1
      exact (stripZeros_finite 0).mem_toFinset.mpr ⟨r.1,r.2.1,by simp [not_ne_iff.mp eq],r.2.2.2⟩
    · intro p _ _
      exact mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (by linarith) _)
  have split : mass x S = mass x P + (mass x N+mass x R) := by
    unfold mass
    rw [show (∑ p ∈ N, _) + ∑ p ∈ R, _ = _ from Finset.sum_filter_add_sum_filter_not _ _ _]
    exact (Finset.sum_filter_add_sum_filter_not S _ _).symm
  change mass x S ≤ B x+B x+mass x (stripZeros_finite 0).toFinset
  change mass x P≤B x at pos
  change mass x N≤B x at neg
  rw [split]; linarith
end ShortPrimes
