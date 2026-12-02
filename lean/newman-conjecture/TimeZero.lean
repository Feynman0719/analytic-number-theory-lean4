import ThetaDecay
import MellinBridge
import HeatBridge

noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace Newman

private def wave (k : ℂ) (u : ℝ) := Complex.exp (k*u)
private def weighted (f : ℝ → ℝ) (k : ℂ) (u : ℝ) := (f u : ℂ) * wave k u

private theorem norm_weighted (f : ℝ → ℝ) (k : ℂ) (u : ℝ) :
    ‖weighted f k u‖ = |f u| * Real.exp (k.re*u) := by simp [weighted,wave,Complex.norm_exp,Real.norm_eq_abs]

private theorem wt_bound (f : ℝ → ℝ) (hf : f = thetaTail ∨ f = thetaSlope) (k : ℂ) :
    ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → ‖weighted f k u‖ ≤ C*Real.exp (-u) := by
  obtain ⟨C,h⟩ := theta_decay k.re
  refine ⟨C,fun u hu => ?_⟩
  rw [norm_weighted]
  rcases hf with rfl|rfl
  · exact (h u hu).1
  · exact (h u hu).2

private theorem wt_int (k : ℂ) : IntegrableOn (weighted thetaTail k) (Ioi 0) := by
  obtain ⟨C,h⟩ := wt_bound thetaTail (.inl rfl) k
  apply ((integrableOn_exp_neg_Ioi 0).const_mul C).mono' ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact h u (le_of_lt hu)
  · have hm : Continuous thetaTail := continuous_iff_continuousAt.mpr (fun u => (thetaTail_deriv u).continuousAt)
    unfold weighted wave
    fun_prop

private theorem wt_limit (f : ℝ → ℝ) (hf : f = thetaTail ∨ f = thetaSlope) (k : ℂ) :
    Tendsto (weighted f k) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := wt_bound f hf k
  apply squeeze_zero_norm' _ (by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  exact h u hu

private theorem phi_int (k : ℂ) : IntegrableOn (weighted Phi k) (Ioi 0) := by
  apply (integrable_phi_exp k.re).norm.mono' ?_
  · filter_upwards with u
    simp [norm_weighted,Real.norm_eq_abs]
  · have hm := measurable_phi
    unfold weighted wave
    fun_prop

private theorem parts (k : ℂ) :
    8 * (∫ u in Ioi 0, weighted Phi k u) =
    (k^2-1)*(∫ u in Ioi 0, weighted thetaTail k u) + k*thetaTail 0 - thetaSlope 0 := by
  let F (u : ℝ) := weighted thetaSlope k u - k*weighted thetaTail k u
  let D (u : ℝ) := 8*weighted Phi k u + (1-k^2)*weighted thetaTail k u
  have hd (u : ℝ) : HasDerivAt F (D u) u := by
    have hw : HasDerivAt (wave k) (k*wave k u) u := by
      unfold wave
      simpa only [id_eq,mul_one,mul_comm] using! (((hasDerivAt_id (u:ℂ)).const_mul k).cexp.comp_ofReal)
    have h := (((thetaSlope_deriv u).ofReal_comp.mul hw).sub
      (((thetaTail_deriv u).ofReal_comp.mul hw).const_mul k))
    change HasDerivAt ((fun u : ℝ => (thetaSlope u : ℂ)) * wave k - (fun u : ℝ => k*((thetaTail u : ℂ)*wave k u))) _ u
    convert h using 1
    unfold D weighted
    push_cast
    ring
  have hi : IntegrableOn D (Ioi 0) := ( (phi_int k).const_mul 8).add ((wt_int k).const_mul _)
  have ht : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (wt_limit thetaSlope (.inr rfl) k).sub ((wt_limit thetaTail (.inl rfl) k).const_mul k)
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd u) hi ht
  dsimp [D] at e
  rw [integral_add ((phi_int k).const_mul _) ((wt_int k).const_mul _),integral_const_mul,integral_const_mul] at e
  simp only [F, weighted,wave,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,zero_sub] at e
  unfold weighted wave
  linear_combination e

private theorem split (k : ℂ) :
    (∫ u : ℝ, Complex.exp (k*u)*thetaTail |u|) =
    (∫ u in Ioi 0, weighted thetaTail (-k) u) + ∫ u in Ioi 0, weighted thetaTail k u := by
  let f (u : ℝ) := Complex.exp (k*u)*thetaTail |u|
  have pos : EqOn f (weighted thetaTail k) (Ioi 0) := by
    intro u hu
    simp [f,weighted,wave,abs_of_pos (show 0 < u from hu),mul_comm]
  have neg : EqOn (f ∘ Neg.neg) (weighted thetaTail (-k)) (Ioi 0) := by
    intro u hu
    simp [f,weighted,wave,abs_of_pos (show 0 < u from hu),mul_comm]
  have hi := (wt_int k).congr_fun pos.symm measurableSet_Ioi
  have hn := (wt_int (-k)).congr_fun neg.symm measurableSet_Ioi
  have hl : IntegrableOn f (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp only [neg_preimage,neg_Iic,neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hn
  change (∫ u : ℝ, f u) = _
  rw [← intervalIntegral.integral_Iic_add_Ioi hl hi, ← setIntegral_congr_fun measurableSet_Ioi neg,
      ← setIntegral_congr_fun measurableSet_Ioi pos]
  simp

theorem time_zero_xi (s : ℂ) : 8 * H 0 (-2*I*(s-1/2)) = xi s := by
  let k := 2*s-1
  have hH : H 0 (-2*I*(s-1/2)) =
      ((∫ u in Ioi 0, weighted Phi k u)+(∫ u in Ioi 0, weighted Phi (-k) u))/2 := by
    rw [← integral_add (phi_int k) (phi_int (-k)),← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    simp only [weighted,wave,Complex.cos,k,zero_mul,Real.exp_zero,one_mul]
    have h : (-2*I*(s-1/2)*u)*I = (2*s-1)*u := by ring_nf; simp [I_sq]; ring
    rw [h,neg_mul, h,neg_mul]
    ring
  rw [hH,xi, completed_regular_theta_integral,split]
  have h1 := parts k
  have h2 := parts (-k)
  rw [thetaSlope_zero] at h1 h2
  push_cast at h1 h2
  dsimp [k] at *
  linear_combination h1/2 + h2/2

theorem heat_xi {ε : ℝ} (he : 0 < ε) (s : ℂ) :
    8 * H (-ε) (-2*I*(s-1/2)) = X ε s :=
  heat_xi_of_time_zero time_zero_xi he s

end Newman
