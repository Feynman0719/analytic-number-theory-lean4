import Pairing
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Filter MeasureTheory Set
open scoped Topology ComplexConjugate
namespace Gabriel
def radius (U : ℝ → ℂ) (n : ℕ) (t : ℝ) := ‖U t‖+1/((n:ℝ)+1)
def tester (U : ℝ → ℂ) (n : ℕ) (t : ℝ) := conj (U t)/(radius U n t:ℂ)
def approxMass (U : ℝ → ℂ) (p : ℝ) (n : ℕ) (t : ℝ) :=
  (‖U t‖/radius U n t)^2*(radius U n t)^p
theorem radius_pos (U : ℝ → ℂ) (n : ℕ) (t : ℝ) : 0<radius U n t := by unfold radius; positivity
theorem radius_cont {U : ℝ → ℂ} (cu : Continuous U) (n : ℕ) : Continuous (radius U n) := cu.norm.add continuous_const
theorem tester_cont {U : ℝ → ℂ} (cu : Continuous U) (n : ℕ) : Continuous (tester U n) :=
  (continuous_conj.comp cu).div (Complex.continuous_ofReal.comp (radius_cont cu n))
    (fun t => Complex.ofReal_ne_zero.mpr (radius_pos U n t).ne')
theorem tester_norm (U : ℝ → ℂ) (n : ℕ) (t : ℝ) : ‖tester U n t‖≤1 := by
  simp only [tester,norm_div,norm_conj,norm_real,Real.norm_of_nonneg (radius_pos U n t).le]
  apply (div_le_one (radius_pos U n t)).mpr; unfold radius; exact le_add_of_nonneg_right (by positivity)
theorem pair_at {f : ℂ → ℂ} {x l d p H V : ℝ} (hv : H≤V) (ex : l*x+d=p-1) (n : ℕ) :
    let U := fun t => f (shift (x:ℂ) t)
    ‖pair f (tester U n) (radius U n) l d H V (x:ℂ)‖ = ∫ t in H..V,approxMass U p n t := by
  let U := fun t => f (shift (x:ℂ) t)
  change ‖∫ t in H..V, integrand f (tester U n) (Real.log ∘ radius U n) l d (x:ℂ) t‖=_
  have eq (t : ℝ) : integrand f (tester U n) (Real.log ∘ radius U n) l d (x:ℂ) t =
      (approxMass U p n t:ℂ) := by
    let r := radius U n t
    have hr : 0<r := radius_pos .. 
    have expEq : cexp (((l:ℂ)*x+d)*(Real.log r:ℂ))=(r^(p-1):ℝ) := by
      rw [← ofReal_mul,← ofReal_add,ex,← ofReal_mul,← ofReal_exp,Real.rpow_def_of_pos hr]; congr 2; ring
    change U t*(conj (U t)/r)*cexp (((l:ℂ)*x+d)*(Real.log r:ℂ))=(((‖U t‖/r)^2*r^p:ℝ):ℂ)
    rw [expEq,← mul_div_assoc, mul_conj,← Complex.sq_norm,Real.rpow_sub_one hr.ne',ofReal_mul,ofReal_pow,ofReal_div,
      ofReal_pow,ofReal_div]; ring
  simp_rw [eq]; rw [intervalIntegral.integral_ofReal,norm_real,Real.norm_of_nonneg]
  exact intervalIntegral.integral_nonneg_of_forall hv fun t => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (radius_pos ..).le _)

theorem mass_limits {U : ℝ → ℂ} (cu : Continuous U) {H V p : ℝ} (hv : H≤V) (hp : 0<p) :
    let M := ∫ t in H..V, ‖U t‖^p
    Tendsto (fun n => ∫ t in H..V,(radius U n t)^p) atTop (𝓝 M) ∧
    Tendsto (fun n => ∫ t in H..V,approxMass U p n t) atTop (𝓝 M) := by
  have lim (t : ℝ) : Tendsto (fun n => radius U n t) atTop (𝓝 ‖U t‖) := by
    simpa [radius] using ((tendsto_const_nhds (x:=‖U t‖)).add tendsto_one_div_add_atTop_nhds_zero_nat)
  have lp (t : ℝ) := (lim t).rpow_const (Or.inr hp.le)
  have cv (n : ℕ) := (radius_cont cu n).rpow_const (p:=p) (fun t => Or.inl (radius_pos U n t).ne')
  have ca (n : ℕ) : Continuous (approxMass U p n) :=
    ((cu.norm.div (radius_cont cu n) fun t => (radius_pos U n t).ne').pow 2).mul (cv n)
  have la (t : ℝ) : Tendsto (fun n => approxMass U p n t) atTop (𝓝 (‖U t‖^p)) := by
    by_cases h : ‖U t‖=0
    · simp [approxMass,h,Real.zero_rpow hp.ne']
    · simpa [approxMass,div_self h] using (((tendsto_const_nhds (x:=‖U t‖)).div (lim t) h).pow 2).mul (lp t)
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hv) cu.norm.continuousOn
  have bd (n : ℕ) {t : ℝ} (ht : t∈Ioc H V) : radius U n t^p≤(‖U s‖+1)^p := by
    apply Real.rpow_le_rpow (radius_pos ..).le _ hp.le
    exact add_le_add (hs ⟨ht.1.le,ht.2⟩) ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  have small (n : ℕ) (t : ℝ) : approxMass U p n t≤radius U n t^p := by
    apply mul_le_of_le_one_left (Real.rpow_nonneg (radius_pos ..).le _)
    apply pow_le_one₀ (div_nonneg (norm_nonneg _) (radius_pos ..).le) 
    apply (div_le_one (radius_pos ..)).mpr; unfold radius; exact le_add_of_nonneg_right (by positivity)
  dsimp only
  simp only [intervalIntegral.integral_of_le hv]
  constructor
  · apply tendsto_integral_filter_of_norm_le_const
    · exact .of_forall fun n => (cv n).aestronglyMeasurable
    · refine ⟨(‖U s‖+1)^p,.of_forall fun n => ?_⟩
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (radius_pos ..).le _)]; exact bd n ht
    · exact .of_forall lp
  · apply tendsto_integral_filter_of_norm_le_const
    · exact .of_forall fun n => (ca n).aestronglyMeasurable
    · refine ⟨(‖U s‖+1)^p,.of_forall fun n => ?_⟩
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (show 0≤approxMass U p n t from mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (radius_pos U n t).le p))]
      exact (small n t).trans (bd n ht)
    · exact .of_forall la
end Gabriel
