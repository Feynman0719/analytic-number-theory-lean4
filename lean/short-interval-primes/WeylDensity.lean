import WeylCritical
noncomputable section
set_option autoImplicit false
open Real Filter Set Ingham Fourth
open scoped Topology ComplexConjugate
namespace ShortPrimes

theorem critical_growth_weyl {ε : ℝ} (he : 0<ε) : CriticalGrowth (1/6+ε) := by
  let c := 1/6+ε
  let A := 400000*(1+1/ε)
  obtain ⟨y,_,maximum⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-2:ℝ)≤2)) zcont.norm.continuousOn
  let M := max 1 (max A ‖riemannZeta (line (1/2) y)‖)
  have M1 : 1≤M := le_max_left ..
  refine ⟨M,M1,?_⟩
  intro t
  have cp : 0≤c := by dsimp [c];linarith
  change _ ≤ M*(2+|t|)^c
  by_cases big : 2≤|t|
  · let u := |t|
    have up : 0<u := by change 0 < |t|;linarith
    have u1 : 1≤u := by dsimp [u];linarith
    have eq : ‖riemannZeta (line (1/2) t)‖=‖riemannZeta (line (1/2) u)‖ := by
      rcases le_or_gt 0 t with h|h
      · simp [u,abs_of_nonneg h]
      · have z : line (1/2) (-t)=conj (line (1/2) t) := rfl
        dsimp only [u];rw [abs_of_neg h,z,riemannZeta_conj,Complex.norm_conj]
    rw [eq]
    have t1 := Real.one_le_rpow u1 he.le
    have logBound := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos up ε)
    rw [Real.log_rpow up] at logBound
    have logU : 1+log u ≤ (1+1/ε)*u^ε := by
      rw [add_mul,one_mul,one_div,← div_eq_inv_mul]
      apply (sub_le_iff_le_add'.mp)
      apply (le_div_iff₀ he).mpr
      nlinarith only [logBound,mul_nonneg he.le (sub_nonneg.mpr t1),he]
    have est := weyl_log_bound big
    change _ ≤ 400000*u^(1/6:ℝ)*(1+log u) at est
    calc
      _ ≤ 400000*u^(1/6:ℝ)*((1+1/ε)*u^ε) := est.trans (mul_le_mul_of_nonneg_left logU (by positivity))
      _ = A*u^c := by dsimp [A,c];rw [Real.rpow_add up];ring
      _ ≤ M*(2+|t|)^c := mul_le_mul ((le_max_left ..).trans (le_max_right ..))
        (Real.rpow_le_rpow up.le (by dsimp [u];linarith) cp) (Real.rpow_nonneg up.le _) (by linarith)
  · have ht := abs_lt.mp (lt_of_not_ge big)
    have H := maximum (show t∈Icc (-2:ℝ) 2 from ⟨ht.1.le,ht.2.le⟩)
    exact (H.trans ((le_max_right ..).trans (le_max_right ..))).trans
      (le_mul_of_one_le_right (by linarith : 0≤M) (Real.one_le_rpow (by linarith [abs_nonneg t]) cp))

/-- Multiplicity-counted, unconditional uniform density for every slack η.
The same C works simultaneously for all σ and T in the indicated ranges. -/
theorem weyl_zero_density (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ σ T : ℝ, 1/2≤σ → σ≤1 → 2≤T →
      (zeroCount σ T:ℝ) ≤ C*T^((8/3+η)*(1-σ))*(log T)^3 := by
  let ε := min (η/4) (1/4)
  have ep : 0<ε := lt_min (by positivity) (by norm_num)
  have e1 : ε≤1/4 := min_le_right .. 
  have e2 : ε≤η/4 := min_le_left ..
  obtain ⟨C,hC,H⟩ := density_from_critical_growth (by linarith : 0≤1/6+ε) (by linarith) (critical_growth_weyl ep)
  refine ⟨C,hC,?_⟩
  intro σ T hlo hhi ht
  apply (H σ T hlo hhi ht).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Real.log_nonneg (by linarith)) 3)
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  linarith
end ShortPrimes
