import Contour
noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory Filter
namespace Fourth
def m (t : ℝ) := ‖riemannZeta (line (1/2) t)‖^4
theorem zcont : Continuous (fun t => riemannZeta (line (1/2) t)) := by
  apply continuous_iff_continuousAt.mpr; intro t
  have nz : line (1/2) t ≠ 1 := fun h => by have := congrArg Complex.re h; norm_num [line] at this
  exact (differentiableAt_riemannZeta nz).continuousAt.comp (by simp only [funext (line_eq (1/2))];fun_prop)
private theorem mcont : Continuous m := zcont.norm.pow 4
private theorem wcont (N : ℕ) : Continuous (w N) := by
  have c : Continuous (fun t : ℝ => 1+Real.exp (t-N)) := by fun_prop
  exact (c.inv₀ (fun t => (show 0<1+Real.exp (t-N) by positivity).ne')).pow 32
theorem integer_moment : ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ), 1≤N →
    (∫ t in (0:ℝ)..N, m t) ≤ C*N*budget N := by
  obtain ⟨A,hA,main⟩ := poly_mean
  obtain ⟨B,hB,contour⟩ := contour_mean
  let k := (1/2:ℝ)^32
  have hk : 0<k := by dsimp [k];positivity
  let low := ∫ t in (0:ℝ)..1,m t
  have low0 : 0≤low := intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => by dsimp [m];positivity)
  refine ⟨low+2*(B+A)/k,by positivity,?_⟩
  intro N hN
  have nr : (1:ℝ)≤N := by exact_mod_cast hN
  have ord : (1:ℝ)≤2*N := by linarith
  let P2 := fun t => ‖P N (line (1/2) t)‖^2
  let Fc := fun t => F N (line (1/2) t)
  have pc : Continuous P2 := by
    unfold P2; apply Continuous.pow; apply Continuous.norm; apply (P_diff N).continuous.comp
    simp only [funext (line_eq (1/2))];fun_prop
  have fc : ContinuousOn Fc (Icc 1 (2*N)) := vertical N (by norm_num) (by norm_num) le_rfl ord
  have fre : IntervalIntegrable (fun t => (Fc t).re) volume 1 (2*N) :=
    (Complex.continuous_re.comp_continuousOn fc).intervalIntegrable_of_Icc ord
  have step (t : ℝ) : w N t*m t ≤ 2*(Fc t).re+2*P2 t := by
    have a := mul_le_mul_of_nonneg_left (real_square_le N t) (w_bounds N t).1
    have b := mul_le_of_le_one_left (sq_nonneg ‖P N (line (1/2) t)‖) (w_bounds N t).2
    dsimp only [Fc,F,P2,m]
    rw [W_center,Complex.re_ofReal_mul]; nlinarith
  have upper : (∫ t in (1:ℝ)..2*N,w N t*m t) ≤ 2*(B+A)*N*budget N := by
    apply (intervalIntegral.integral_mono_on ord (((wcont N).mul mcont).intervalIntegrable _ _)
      ((fre.const_mul 2).add ((pc.intervalIntegrable _ _).const_mul 2)) (fun t _ => step t)).trans
    rw [intervalIntegral.integral_add (fre.const_mul 2) ((pc.intervalIntegrable _ _).const_mul 2),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    have reint : (∫ t in (1:ℝ)..2*N,(Fc t).re) = (∫ t in (1:ℝ)..2*N,Fc t).re :=
      intervalIntegral.intervalIntegral_re (𝕜:=ℂ) (f:=Fc) (fc.intervalIntegrable_of_Icc ord)
    rw [reint]
    have hh := (Complex.re_le_norm (∫ t in (1:ℝ)..2*N,Fc t)).trans (contour N hN)
    have pp : (∫ t in (1:ℝ)..2*N,P2 t) ≤ A*N*budget N := main N hN
    linarith
  have small : k*(∫ t in (1:ℝ)..N,m t) ≤ 2*(B+A)*N*budget N := by
    rw [← intervalIntegral.integral_const_mul]
    apply (intervalIntegral.integral_mono_on nr ((mcont.intervalIntegrable _ _).const_mul k)
      (((wcont N).mul mcont).intervalIntegrable _ _) (fun t ht =>
        mul_le_mul_of_nonneg_right (w_lower N ht.2) (show 0≤ m t by dsimp [m];positivity))).trans
    apply le_trans _ upper
    exact intervalIntegral.integral_mono_interval le_rfl nr (by linarith)
      (Eventually.of_forall fun t => mul_nonneg (w_bounds N t).1 (by dsimp [m];positivity))
      (((wcont N).mul mcont).intervalIntegrable _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=1) (mcont.intervalIntegrable _ _) (mcont.intervalIntegrable _ _)]
  change low+_ ≤ _
  have Q := one_le_mul_of_one_le_of_one_le nr (budget_one hN)
  have sl := (le_div_iff₀ hk).mpr (by simpa only [mul_comm k] using small)
  calc
    _ ≤ low*((N:ℝ)*budget N)+(2*(B+A)*N*budget N)/k := add_le_add (le_mul_of_one_le_right low0 Q) sl
    _ = _ := by ring

/-- Absolute constant, including all sufficiently small displacements of stage ②. -/
theorem shifted_fourth_moment : ∃ C : ℝ, 0<C ∧ ∀ T e : ℝ, 2≤T → 0≤e → e≤1 →
    (∫ t in e..T+e, ‖riemannZeta ((1/2:ℝ)+t*I)‖^4) ≤ C*T*(Real.log T)^4 := by
  obtain ⟨A,hA,bound⟩ := integer_moment
  let L := Real.log 2
  have hL : 0<L := Real.log_pos (by norm_num)
  let D := 2/L+2
  have hD : 0<D := by dsimp [D];positivity
  refine ⟨2*A*Real.exp 1*D^4,by positivity,?_⟩
  intro T e hT he he'
  let N := ⌈T+1⌉₊
  have lower : T+1 ≤ (N:ℝ) := Nat.le_ceil _
  have upper : (N:ℝ) ≤ 2*T := (Nat.ceil_lt_add_one (show 0≤T+1 by linarith)).le.trans (by linarith)
  have nr : (1:ℝ)≤N := by linarith
  have mono := Real.log_le_log (show 0<(N:ℝ) by linarith) upper
  rw [Real.log_mul (by norm_num) (by linarith : T≠0)] at mono
  have logs : L≤Real.log T := Real.log_le_log (by norm_num) hT
  have logfac : 2+Real.log N ≤ D*Real.log T := by
    have hh := (one_le_div hL).mpr logs
    dsimp [D]; rw [add_mul,div_mul_eq_mul_div,mul_div_assoc]; dsimp [L] at *; linarith
  simp_rw [← line_eq]
  change (∫ t in e..T+e,m t) ≤ _
  apply (intervalIntegral.integral_mono_interval he (by linarith) (by linarith : T+e≤(N:ℝ))
    (Eventually.of_forall fun t => show 0≤ m t by dsimp [m];positivity) (mcont.intervalIntegrable _ _)).trans
  apply (bound N (by exact_mod_cast nr)).trans
  unfold budget
  calc
    _ ≤ A*(2*T)*(Real.exp 1*(D*Real.log T)^4) := by
      apply mul_le_mul (by gcongr) _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
      exact pow_le_pow_left₀ (by linarith [Real.log_nonneg nr]) logfac _
    _ = _ := by ring

#print axioms mcont
#print axioms wcont
end Fourth
