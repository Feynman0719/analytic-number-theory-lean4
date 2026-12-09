import PrimeLaplace
open Complex Real Filter Set MeasureTheory ProbabilityTheory ArithmeticFunction
open scoped Topology
namespace OneSided
noncomputable section
variable (d : Nat.Primes) (q : ℕ) [NeZero q]

omit [NeZero q] in
theorem smooth_bound (v : ℝ) : |smooth d q v| ≤ 2*Real.exp v := by
  let S := Finset.Icc 1 ⌊Real.exp v⌋₊
  have t (n : ℕ) (hn : n∈S) : |weight d q n*((n:ℝ)⁻¹-(Real.exp v)⁻¹)| ≤ 2 := by
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn1
    have he := (Nat.le_floor_iff (Real.exp_pos _).le).mp hn2
    have h := weight_bounds d q n
    rw [abs_of_nonneg (mul_nonneg h.1 (sub_nonneg.mpr (inv_anti₀ hp he)))]
    calc
      _ ≤ weight d q n * (n:ℝ)⁻¹ := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) h.1
      _ ≤ (2*n)*(n:ℝ)⁻¹ := mul_le_mul_of_nonneg_right
        (h.2.trans (mul_le_mul_of_nonneg_left (vonMangoldt_le_log.trans (Real.log_le_self hp.le)) (by norm_num))) (by positivity)
      _ = 2 := by field_simp
  calc
    _ ≤ ∑ n ∈ S, |weight d q n*((n:ℝ)⁻¹-(Real.exp v)⁻¹)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _n ∈ S, (2:ℝ) := Finset.sum_le_sum t
    _ ≤ _ := by simp [S,Nat.card_Icc]; linarith [Nat.floor_le (Real.exp_pos v).le]

theorem rem_eq (v : ℝ) : primeRemainder d q (Real.exp v) =
    smooth d q v - v / q.totient - primeConstant d q := by simp [primeRemainder,smooth]

theorem rem_measurable : Measurable (fun v ↦ primeRemainder d q (Real.exp v)) := by
  simp_rw [rem_eq,smooth]
  let f (N : ℕ) (v : ℝ) := ∑ n ∈ Finset.Icc 1 N, weight d q n*((n:ℝ)⁻¹-(Real.exp v)⁻¹)
  have hm (N : ℕ) : Measurable (f N) := by dsimp [f]; fun_prop
  have h : Measurable (fun v : ℝ ↦ f ⌊Real.exp v⌋₊ v) := by
    change Measurable ((fun p : ℕ × ℝ ↦ f p.1 p.2) ∘ fun v : ℝ ↦ (⌊Real.exp v⌋₊,v))
    exact Measurable.comp (measurable_from_prod_countable_right (f := fun p : ℕ × ℝ ↦ f p.1 p.2) hm)
      ((Real.measurable_exp.nat_floor).prodMk measurable_id)
  exact (h.sub (measurable_id.div_const _)).sub_const _

theorem rem_growth : ∃ C : ℝ, ∀ v ≥ 0, |primeRemainder d q (Real.exp v)| ≤ C*Real.exp v := by
  refine ⟨2+(q.totient:ℝ)⁻¹+|primeConstant d q|,fun v hv ↦ ?_⟩
  rw [rem_eq]
  calc
    _ ≤ (|smooth d q v| + |v/q.totient|) + |primeConstant d q| :=
      (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ _ := by
      rw [abs_of_nonneg (div_nonneg hv (Nat.cast_nonneg _)),div_eq_mul_inv]
      have H := mul_le_mul_of_nonneg_right ((Real.add_one_le_exp v).trans' (by linarith : v≤v+1)) (by positivity : 0≤(q.totient:ℝ)⁻¹)
      have K := mul_le_mul_of_nonneg_left ((Real.one_le_exp_iff).mpr hv) (abs_nonneg (primeConstant d q))
      linarith [smooth_bound d q v]

private theorem expMom {z : ℂ} (hz : z.re < 0) :
    IntegrableOn (fun v : ℝ ↦ (v:ℂ)*Complex.exp (z*v)) (Ioi 0) ∧
    (∫ v : ℝ in Ioi 0, (v:ℂ)*Complex.exp (z*v)) = 1/z^2 := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have hi : z.re ∈ interior (integrableExpSet id μ) := mem_interior_iff_mem_nhds.mpr <|
    mem_of_superset (Iio_mem_nhds hz) fun t ht ↦ integrableOn_exp_mul_Ioi (a := t) ht 0
  refine ⟨by change Integrable _ μ; simpa using integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hi 1,?_⟩
  have E : complexMGF id μ =ᶠ[𝓝 z] fun w ↦ -1/w := by
    filter_upwards [continuous_re.continuousAt.eventually (eventually_lt_nhds hz)] with w hw
    simpa [complexMGF,μ] using integral_exp_mul_complex_Ioi hw 0
  have hd := hasDerivAt_complexMGF hi
  have z0 : z ≠ 0 := fun e ↦ by simp [e] at hz
  have hd' := (hasDerivAt_const z (-1:ℂ)).div (hasDerivAt_id' z) z0
  simpa [id_eq,μ] using (hd.congr_of_eventuallyEq E.symm).unique hd'

theorem transform_far {s : ℂ} (hs : 2<s.re) :
    laplace (fun v ↦ primeRemainder d q (Real.exp v)) s =
    LSeries (fun n ↦ (weight d q n:ℂ)) s / (s*(s-1))
      - (1/(q.totient:ℂ))/(1-s)^2 - (primeConstant d q:ℂ)/(s-1) := by
  have ha : (1-s).re < 0 := by simp;linarith
  have hs' : 1<s.re := by linarith
  have sm : Measurable (smooth d q) := by
    have eq : smooth d q = fun v ↦ primeRemainder d q (Real.exp v)+v/q.totient+primeConstant d q := by
      funext v; rw [rem_eq];ring
    rw [eq]; exact ((rem_measurable ..).add (measurable_id.div_const _)).add_const _
  have hi : IntegrableOn (fun v : ℝ ↦ (smooth d q v:ℂ)*Complex.exp ((1-s)*v)) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (a := 2-s.re) (by linarith) 0).const_mul 2).mono' (by fun_prop)
    filter_upwards with v
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,sub_re,one_re]
    calc
      _ ≤ (2*Real.exp v)*Real.exp ((1-s.re)*v) := mul_le_mul_of_nonneg_right (smooth_bound d q v) (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc,← Real.exp_add];ring_nf
  have he (v : ℝ) : (primeRemainder d q (Real.exp v):ℂ)*Complex.exp ((1-s)*v) =
      ((smooth d q v:ℂ)*Complex.exp ((1-s)*v)-(1/(q.totient:ℂ))*((v:ℂ)*Complex.exp ((1-s)*v))) -
        (primeConstant d q:ℂ)*Complex.exp ((1-s)*v) := by rw [rem_eq];push_cast;ring
  rw [laplace]; simp_rw [he]
  have hd : IntegrableOn (fun v : ℝ ↦ (smooth d q v:ℂ)*Complex.exp ((1-s)*v)-(1/(q.totient:ℂ))*((v:ℂ)*Complex.exp ((1-s)*v))) (Ioi 0) := hi.sub ((expMom ha).1.const_mul _)
  rw [integral_sub hd ((integrableOn_exp_mul_complex_Ioi ha 0).const_mul (primeConstant d q:ℂ)),
    integral_sub hi ((expMom ha).1.const_mul _),integral_const_mul,integral_const_mul,(expMom ha).2,
    integral_exp_mul_complex_Ioi ha,← laplace,smooth_transform d q hs']
  simp only [ofReal_zero,mul_zero,Complex.exp_zero]
  rw [show (1:ℂ)-s = -(s-1) by ring]; simp only [div_neg]; ring
end
end OneSided
