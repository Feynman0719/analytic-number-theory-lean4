import MR5Repulsion
import MR3Halasz

noncomputable section
set_option autoImplicit false
open Set Filter
namespace MR2016

/-- When the untwisted distance exceeds four fifths of log log N, all
prefix means save (log N)^(-19/100), uniformly in the multiplicative function. -/
theorem large_distance_prefix : ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ f : ℕ → ℝ, RealMultiplicative f → (∀ n, |f n|≤1) →
    (4/5:ℝ)*Real.log (Real.log N)≤primeDistance N f 0 →
    ‖prefixAt f 0 N‖ ≤ C*N*(Real.log N)^(-(19/100):ℝ) := by
  obtain ⟨K,kp,dist⟩ := real_distance_uniform
  obtain ⟨C,cp,H⟩ := halasz_prefix
  let A := 32*Real.exp (31*K/32)
  have Ap : 0<A := by dsimp [A]; positivity
  refine ⟨C*(A+4),by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually dist,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℕ)] with N d L2 N1
  intro f fm hf far
  let L := Real.log N
  change 2≤L at L2
  have lp : 0<L := by linarith
  have l1 : 1≤L := by linarith
  have lg := Real.log_nonneg l1
  let M := minDistance N f 0 (2*L)
  obtain ⟨v,hv,mv⟩ := minDistance_attained N f 0 (2*L) (by positivity)
  have bound := d v (by
    change |v|≤2*L^2
    exact (abs_le.mpr hv).trans (by nlinarith [mul_nonneg lp.le (sub_nonneg.mpr l1)]))
    f (fun p _ => hf p)
  have dm : (199/1000:ℝ)*Real.log L-K≤M := by
    dsimp only [M]; rw [mv,zero_add]; change (4/5:ℝ)*Real.log L≤_ at far
    change _/4-Real.log L/1000-K≤_ at bound; linarith
  let R := L^(-(19/100):ℝ)
  have decay : (1+M)*Real.exp (-M)≤A*R := by
    have e : 1+M≤32*Real.exp (M/32) := by linarith [Real.add_one_le_exp (M/32)]
    apply (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le).trans
    rw [mul_assoc,←Real.exp_add]
    dsimp only [A,R]; rw [Real.rpow_def_of_pos lp,mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    linarith only [dm,lg]
  have inv : 1≤L*R := by
    dsimp only [R]
    calc
      1 ≤ L^((81:ℝ)/100) := Real.one_le_rpow (by linarith) (by norm_num)
      _ = L*L^(-(19/100):ℝ) := by
        rw [show (81:ℝ)/100=1+ -(19/100:ℝ) by norm_num,Real.rpow_add lp,Real.rpow_one]
  have logerr : Real.log L≤2*(L*R) := by
    have ex := Real.add_one_le_exp (Real.log L/2)
    have e : Real.exp (Real.log L/2)≤L*R := by
      dsimp only [R]; rw [Real.rpow_def_of_pos lp]
      conv_rhs => lhs; rw [←Real.exp_log lp]
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr; linarith
    linarith
  have h := H N N1 L2 0 L l1 f fm hf
  change L*‖prefixAt f 0 N‖≤C*N*(L*(1+M)*Real.exp (-M)+L/L+1+Real.log L) at h
  rw [div_self lp.ne'] at h
  apply le_of_mul_le_mul_left (a := L) _ lp
  calc
    _ ≤ _ := h
    _ ≤ C*N*(L*(A*R)+4*(L*R)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [mul_le_mul_of_nonneg_left decay lp.le,show L*(1+M)*Real.exp (-M)=L*((1+M)*Real.exp (-M)) by ring]
    _ = _ := by dsimp only [R]; ring
end MR2016
