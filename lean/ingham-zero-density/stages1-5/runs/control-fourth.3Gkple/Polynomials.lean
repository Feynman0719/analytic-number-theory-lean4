import Energy
noncomputable section
set_option autoImplicit false
open Complex Finset MeasureTheory Filter Ingham
open scoped Topology
namespace Fourth
def line (x y : ℝ) : ℂ := ⟨x,y⟩
def P (N : ℕ) (s : ℂ) := ∑ n ∈ Icc 1 N, coef n * wave n s
def err (N : ℕ) (s : ℂ) := riemannZeta s ^2-P N s
theorem line_eq (x y : ℝ) : line x y = (x:ℂ)+(y:ℂ)*I := by apply Complex.ext <;> simp [line]
theorem P_diff (N : ℕ) : Differentiable ℂ (P N) := by unfold P wave; fun_prop
private def a (x : ℝ) (n : ℕ) := coef n * wave n x
private theorem rep (N : ℕ) (x t : ℝ) : P N (line x t) = polynomial N (a x) t := by
  rw [line_eq]; unfold P polynomial
  apply sum_congr rfl; intro n _
  simp [a,wave,mul_add,Complex.exp_add,mul_assoc]
private theorem coeff_sq {n : ℕ} (hn : 0<n) (x : ℝ) :
    ‖a x n‖^2 = (tau n)^2*(n:ℝ)^(-2*x) := by
  rw [a,norm_mul,mul_pow,coef,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    wave_norm hn,Complex.ofReal_re,← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  push_cast; ring_nf
theorem poly_mean : ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ), 1≤N →
    (∫ t in (1:ℝ)..2*N, ‖P N (line (1/2) t)‖^2) ≤ C*N*budget N := by
  obtain ⟨C,hC,M⟩ := polynomial_mean
  refine ⟨2+C,by positivity,?_⟩
  intro N hn
  have nr : (1:ℝ)≤N := by exact_mod_cast hn
  simp_rw [rep]
  apply (M N hn _ _ _ (by linarith)).trans
  have sq (n : ℕ) (h : n∈Icc 1 N) : ‖a (1/2) n‖^2 = (tau n)^2*(n:ℝ)⁻¹ := by
    rw [coeff_sq (mem_Icc.mp h).1]; norm_num [Real.rpow_neg_one]
  rw [sum_congr rfl sq]
  apply mul_le_mul _ (head_mass hn) (by positivity) (by positivity)
  linarith
theorem P_bound {N : ℕ} (hN : 1≤N) {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖P N s‖^2 ≤ (N:ℝ)*budget N := by
  have h := norm_sum_le (Icc 1 N) (fun n => coef n*wave n s)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 N) (fun _ => (1:ℝ)) (fun n => ‖coef n * wave n s‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_one_sub_one] at cs
  apply cs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  apply le_trans _ (head_mass hN)
  apply sum_le_sum; intro n hn
  have hp := (mem_Icc.mp hn).1
  rw [norm_mul,mul_pow,coef,Complex.norm_real,Real.norm_eq_abs,sq_abs,wave_norm hp,
    ← Real.rpow_mul_natCast (Nat.cast_nonneg n),← Real.rpow_neg_one]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp)
  push_cast; linarith

private def b (N : ℕ) (n : ℕ) := if N<n then a (3/2) n else 0
private theorem finite_tail (C : ℝ) (hC : 0<C) (M : ∀ (K : ℕ) (a : ℕ → ℂ) (H V : ℝ), H ≤ V →
    (∫ t in H..V, ‖polynomial K a t‖^2) ≤ C*∑ n ∈ Icc 1 K, (V-H+n)*‖a n‖^2)
    (N J : ℕ) (hN : 1≤N) :
    (N:ℝ)*(∫ t in (1:ℝ)..2*N, ‖polynomial J (b N) t‖^2) ≤ (3*C)*budget N := by
  have nr : (1:ℝ)≤N := by exact_mod_cast hN
  apply (mul_le_mul_of_nonneg_left (M J _ _ _ (by linarith)) (Nat.cast_nonneg N)).trans
  rw [mul_left_comm,Finset.mul_sum]
  have eq (n : ℕ) : (N:ℝ)*((2*(N:ℝ)-1+n)*‖b N n‖^2) =
      if N<n then (N:ℝ)*((2*(N:ℝ)-1+n)*‖a (3/2) n‖^2) else 0 := by split_ifs with h <;> simp [b,h]
  simp_rw [eq,← sum_filter]
  calc
    _ ≤ C*∑ n ∈ (Icc 1 J).filter (N<·), 3*((N:ℝ)*(tau n)^2*(n:ℝ)^(-2:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le; apply sum_le_sum
      intro n hn
      have hp := (mem_Icc.mp (mem_filter.mp hn).1).1
      have h : (N:ℝ) ≤ n := by exact_mod_cast (mem_filter.mp hn).2.le
      rw [coeff_sq hp,show -2*(3/2:ℝ) = -3 by norm_num]
      calc
        _ ≤ (N:ℝ)*((3*(n:ℝ))*((tau n)^2*(n:ℝ)^(-3:ℝ))) := by gcongr; linarith
        _ = _ := by
          have id := Real.rpow_add_one (x := (n:ℝ)) (by exact_mod_cast (by omega : n≠0)) (-3:ℝ)
          norm_num1 at id
          rw [id]; ring
    _ ≤ _ := by rw [← mul_sum,← mul_assoc,mul_comm C]; exact mul_le_mul_of_nonneg_left (tail_mass hN _) (by positivity)

private theorem terms (J : ℕ) (s : ℂ) : P J s = ∑ n ∈ range (J+1), LSeries.term coef s n := by
  rw [range_eq_Ico,sum_eq_sum_Ico_succ_bot (by omega : 0<J+1)]
  simp only [LSeries.term_zero,zero_add,Ico_add_one_right_eq_Icc]
  apply sum_congr rfl; intro n hn
  have hp := (mem_Icc.mp hn).1
  have hn' : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
  rw [LSeries.term_of_ne_zero (by omega),Complex.cpow_def_of_ne_zero hn',wave,
    Complex.natCast_log,neg_mul,Complex.exp_neg,div_eq_mul_inv]

theorem tail_mean : ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ), 1≤N →
    (N:ℝ)*(∫ t in (1:ℝ)..2*N, ‖err N (line (3/2) t)‖^2) ≤ C*budget N := by
  obtain ⟨C,hC,M⟩ := weighted_mean
  refine ⟨3*C,by positivity,?_⟩
  intro N hN
  let s := line (3/2)
  have re (t : ℝ) : (s t).re = 3/2 := rfl
  have series (t : ℝ) : HasSum (LSeries.term coef (s t)) (riemannZeta (s t)^2) := tau_series (by rw [re];norm_num)
  have tail_eq (J : ℕ) (h : N≤J) (t : ℝ) :
      polynomial J (b N) t = P J (s t)-P N (s t) := by
    rw [rep,rep,eq_sub_iff_add_eq]
    unfold polynomial
    simp only [b,ite_mul,zero_mul,← sum_filter]
    have id : Icc 1 N = (Icc 1 J).filter (fun n => ¬N<n) := by ext n; simp; omega
    rw [id,sum_filter_add_sum_filter_not]
  have conv (t : ℝ) : Tendsto (fun J => polynomial J (b N) t) atTop (𝓝 (err N (s t))) := by
    apply Tendsto.congr' ((eventually_ge_atTop N).mono fun J h => (tail_eq J h t).symm)
    dsimp only [err]
    apply Tendsto.sub_const
    simp_rw [terms]; exact (series t).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  let G := fun n => ‖LSeries.term coef (s 0) n‖
  have gs : Summable G := (series 0).summable.norm
  have bound (J : ℕ) (t : ℝ) : ‖P J (s t)‖ ≤ ∑' n,G n := by
    rw [terms]; apply (norm_sum_le _ _).trans
    have same n : ‖LSeries.term coef (s t) n‖ = G n := by simp only [G,LSeries.norm_term_eq,re]
    simp_rw [same]; exact gs.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  have ord : (1:ℝ)≤2*N := by
    have : (1:ℝ)≤N := by exact_mod_cast hN
    linarith
  have limit : Tendsto (fun J => ∫ t in (1:ℝ)..2*N, ‖polynomial J (b N) t‖^2) atTop
      (𝓝 (∫ t in (1:ℝ)..2*N, ‖err N (s t)‖^2)) := by
    simp only [intervalIntegral.integral_of_le ord]; apply tendsto_integral_filter_of_norm_le_const
    · refine Eventually.of_forall fun J => Continuous.aestronglyMeasurable ?_
      dsimp [polynomial,wave]; fun_prop
    · refine ⟨(2*∑' n,G n)^2,(eventually_ge_atTop N).mono fun J h => Eventually.of_forall fun t => ?_⟩
      rw [Real.norm_of_nonneg (sq_nonneg _),tail_eq J h]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_sub_le ..).trans (by linarith [bound J t,bound N t])
    · exact Eventually.of_forall fun t => (conv t).norm.pow 2
  exact le_of_tendsto_of_tendsto' (limit.const_mul (N:ℝ)) tendsto_const_nhds (fun J => finite_tail C hC M N J hN)

#print axioms a
#print axioms rep
#print axioms coeff_sq
#print axioms b
#print axioms finite_tail
#print axioms terms
end Fourth
