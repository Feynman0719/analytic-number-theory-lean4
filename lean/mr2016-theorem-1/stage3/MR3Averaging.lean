import MR3StepSum

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Complex
namespace MR2016

def lambdaError (n : ℕ) := ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-(5/4):ℝ)

lemma lambda_error_sum : Summable lambdaError := by
  have b := (Real.summable_nat_rpow.mpr (by norm_num : -(9/8:ℝ)< -1)).mul_left (8:ℝ)
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (by positivity) _)) _ b
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  have p := Real.log_le_rpow_div (Nat.cast_nonneg n (α := ℝ)) (by norm_num : (0:ℝ)<1/8)
  have h := (ArithmeticFunction.vonMangoldt_le_log (n := n)).trans p
  apply (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by positivity) _)).trans_eq
  rw [div_mul_eq_mul_div,←Real.rpow_add (Nat.cast_pos.mpr hn)]; norm_num; ring

private lemma divide_error (N d : ℕ) (hd : 1≤d) {y : ℝ} (hy : y∈primeWindow d) :
    (N:ℝ)/y - (N:ℝ)/d ≤ (N:ℝ)*(d:ℝ)^(-(5/4):ℝ) := by
  obtain ⟨lo,_,_⟩ := window_geometry d hd y hy
  have dp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have yp : 0<y := by linarith
  have tr : (d:ℝ)-y≤primeWidth d := by linarith [hy.1]
  have k : (d:ℝ)-y≤(d:ℝ)^((3:ℝ)/4)/4 := tr
  have j : (d:ℝ)^(-(5/4):ℝ)*(d:ℝ)*(d:ℝ)=(d:ℝ)^((3:ℝ)/4) := by
    rw [←Real.rpow_add_one dp.ne',←Real.rpow_add_one dp.ne']; norm_num
  have q : (d:ℝ)-y ≤ (d:ℝ)^(-(5/4):ℝ)*(d:ℝ)*y := by
    nlinarith only [k,j,mul_le_mul_of_nonneg_left lo (show 0≤(d:ℝ)^(-(5/4):ℝ)*(d:ℝ) by positivity),show 0≤(d:ℝ)^((3:ℝ)/4) by positivity]
  calc
    (N:ℝ)/y-N/d = (N:ℝ)*(((d:ℝ)-y)/(y*d)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (mul_pos yp dp)).mpr (by nlinarith only [q])) (by positivity)

/-- The arithmetic averaging inequality for arbitrary bounded coefficients inside S. -/
theorem mangoldt_prefix_average : ∃ K D : ℝ, 0<K ∧ 0<D ∧ ∀ (N : ℕ), 1≤N →
    ∀ (t : ℝ) (f : ℕ → ℝ), (∀ n, |f n|≤1) →
    ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d*‖positiveSum f t ((N:ℝ)/d)‖ ≤
      K*(∫ y in Ioc 1 (N:ℝ), ‖positiveSum f t ((N:ℝ)/y)‖) + D*N := by
  classical
  obtain ⟨K,kp,H⟩ := prime_window_density
  let D := (∑' n, lambdaError n)+cheb+1
  have le0 (n : ℕ) : 0≤lambdaError n := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (by positivity) _)
  refine ⟨K,D,kp,by dsimp [D]; have hn : 0≤∑' n, lambdaError n := tsum_nonneg le0; have := cheb_pos; positivity,?_⟩
  intro N hn t f hf
  let J := Icc (1:ℝ) N
  let F := fun y : ℝ => ‖positiveSum f t ((N:ℝ)/y)‖
  let W := fun d : ℕ => (primeWindow d).indicator (fun _ : ℝ => ArithmeticFunction.vonMangoldt d/primeWidth d)
  let S := Finset.Icc 1 N
  have nr : 1≤(N:ℝ) := by exact_mod_cast hn
  have fi : IntegrableOn F J := by
    apply Measure.integrableOn_of_bounded (M := (N:ℝ)) measure_Icc_lt_top.ne
      ((positiveSum_meas f t).comp (measurable_const.div measurable_id) |>.norm.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have yp : 0<y := zero_lt_one.trans_le hy.1
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    change ‖positiveSum f t ((N:ℝ)/y)‖≤(N:ℝ)
    exact (positiveSum_norm f hf t (show 0≤(N:ℝ)/y by positivity)).trans (div_le_self (Nat.cast_nonneg _) hy.1)
  have ai (d : ℕ) : IntegrableOn (fun y => W d y*F y) J := by
    have e : (fun y => W d y*F y)=(primeWindow d).indicator (fun y => (ArithmeticFunction.vonMangoldt d/primeWidth d)*F y) := by
      ext y; by_cases h : y∈primeWindow d <;> simp [W,h]
    rw [e]; exact (fi.const_mul _).indicator measurableSet_Ico
  have geom {d : ℕ} (hd : d∈S) (h2 : 2≤d) : primeWindow d⊆J := by
    intro y hy; obtain ⟨lo,hi,_⟩ := window_geometry d (Finset.mem_Icc.mp hd).1 y hy
    have d2 : 2≤(d:ℝ) := by exact_mod_cast h2
    exact ⟨by linarith,hi.le.trans (by exact_mod_cast (Finset.mem_Icc.mp hd).2)⟩
  let E := fun d : ℕ => (N:ℝ)*(d:ℝ)^(-(5/4):ℝ)+1
  have cell {d : ℕ} (hd : d∈S) : ArithmeticFunction.vonMangoldt d*F d ≤
      (∫ y in J, W d y*F y)+ArithmeticFunction.vonMangoldt d*E d := by
    by_cases h2 : 2≤d
    · have pd := (Finset.mem_Icc.mp hd).1
      have dp : 0<(d:ℝ) := Nat.cast_pos.mpr pd
      let w := primeWidth d
      have wp : 0<w := by dsimp [w,primeWidth]; positivity
      let c := ArithmeticFunction.vonMangoldt d/w
      have cp : 0≤c := div_nonneg ArithmeticFunction.vonMangoldt_nonneg wp.le
      have l := geom hd h2
      have id : (∫ y in J, W d y*F y) = ∫ y in primeWindow d, c*F y := by
        have e : (fun y => W d y*F y)=(primeWindow d).indicator (fun y => c*F y) := by
          ext y; by_cases h : y∈primeWindow d <;> simp [W,h,c,w]
        rw [e,integral_indicator (show MeasurableSet (primeWindow d) from measurableSet_Ico),Measure.restrict_restrict (show MeasurableSet (primeWindow d) from measurableSet_Ico),inter_eq_left.mpr l]
      have hvol : volume.real (primeWindow d)=w := by
        unfold primeWindow; rw [Real.volume_real_Ico_of_le (by change (d:ℝ)-w≤d; linarith)]
        dsimp [w]; ring
      have si := fi.mono_set l
      have point {y : ℝ} (hy : y∈primeWindow d) : F d ≤ F y+E d := by
        have h := window_geometry d pd y hy
        have yp : 0<y := by linarith [h.1]
        have z := positiveSum_diff f hf t (u := (N:ℝ)/d) (v := (N:ℝ)/y) (by positivity)
          (div_le_div_of_nonneg_left (by positivity) yp h.2.1.le)
        have diff := norm_le_norm_sub_add (positiveSum f t ((N:ℝ)/d)) (positiveSum f t ((N:ℝ)/y))
        rw [norm_sub_rev] at diff
        dsimp [F,E]; linarith [divide_error N d pd hy]
      have b := setIntegral_mono_on (s := primeWindow d) (integrableOn_const (C := c*F d) measure_Ico_lt_top.ne)
        ((si.const_mul c).add (integrableOn_const (C := c*E d) measure_Ico_lt_top.ne)) measurableSet_Ico
        (fun y hy => (mul_le_mul_of_nonneg_left (point hy) cp).trans_eq (mul_add ..))
      change (∫ _y in primeWindow d, c*F d)≤∫ y in primeWindow d, c*F y+c*E d at b
      rw [integral_add (si.const_mul c) (integrableOn_const measure_Ico_lt_top.ne),setIntegral_const,setIntegral_const,hvol,smul_eq_mul,smul_eq_mul] at b
      rw [id]; simpa only [←mul_assoc,show w*c=ArithmeticFunction.vonMangoldt d by dsimp [c]; field_simp] using b
    · have dd : d=1 := by have := (Finset.mem_Icc.mp hd).1; omega
      subst d; simp [W,Set.indicator]
  have err : ∑ d ∈ S, ArithmeticFunction.vonMangoldt d*E d ≤ D*N := by
    have eq : (∑ d ∈ S, ArithmeticFunction.vonMangoldt d*E d) =
        (N:ℝ)*(∑ d ∈ S,lambdaError d)+∑ d ∈ S,ArithmeticFunction.vonMangoldt d := by
      rw [Finset.mul_sum,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro d _; dsimp [E,lambdaError]; ring
    rw [eq]
    have che := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N (α := ℝ))
    rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at che
    have tot := (Finset.sum_le_sum_of_subset_of_nonneg (show S ⊆ Finset.Icc 0 N from fun n h => Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_Icc.mp h).2⟩) (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg (n := n))).trans che
    dsimp [D]; change _≤(_+cheb+1)*(N:ℝ)
    change _≤cheb*(N:ℝ) at tot
    nlinarith only [tot,mul_le_mul_of_nonneg_left (lambda_error_sum.sum_le_tsum S (fun d _ => le0 d)) (Nat.cast_nonneg N (α := ℝ)),Nat.cast_nonneg N (α := ℝ)]
  have pooled : (∑ d ∈ S, ∫ y in J, W d y*F y) ≤ K*∫ y in J, F y := by
    rw [←integral_finsetSum S (fun d _ => ai d),←integral_const_mul]
    apply setIntegral_mono_on (integrable_finsetSum S (fun d _ => ai d)) (fi.const_mul K) measurableSet_Icc
    intro y _
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (H N y) (norm_nonneg _)
  apply (Finset.sum_le_sum (fun d hd => cell hd)).trans
  rw [Finset.sum_add_distrib]
  rw [show (∫ y in Ioc 1 (N:ℝ), ‖positiveSum f t ((N:ℝ)/y)‖)=(∫ y in J, F y) from integral_Icc_eq_integral_Ioc.symm]
  exact add_le_add pooled err
end MR2016
