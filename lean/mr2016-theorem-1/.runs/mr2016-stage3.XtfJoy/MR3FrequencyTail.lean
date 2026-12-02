import MR3Horizontal
import Weighted

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Complex
open scoped Topology
namespace MR2016

private lemma wave_eq (n : ℕ) (y : ℝ) : Ingham.wave n (y*I)=Complex.exp ((-(y*Real.log n):ℝ)*I) := by
  unfold Ingham.wave; congr 1; push_cast; ring

/-- Montgomery–Vaughan on moving intervals for the full absolutely convergent series. -/
theorem series_local_mean : ∃ C : ℝ, 0<C ∧ ∀ b : ℕ → ℂ, b 0=0 → (Summable fun n => ‖b n‖) →
    ∀ T : ℝ, 0<T → Summable (fun n => (T+n)*‖b n‖^2) → ∀ y : ℝ,
    (∫ v in y..y+T, ‖boundarySeries b (fun n => Real.log n) v‖^2) ≤ C*(∑' n : ℕ, (T+n)*‖b n‖^2) := by
  obtain ⟨C,hC,H⟩ := Ingham.weighted_mean
  refine ⟨C,hC,?_⟩
  intro b b0 hb T hT hs y
  let P := fun N v => Ingham.polynomial N b v
  have expnorm (u : ℝ) : ‖Complex.exp ((u:ℂ)*I)‖=1 := by simp [Complex.norm_exp]
  have conv (v : ℝ) : Tendsto (fun N => P N v) atTop (𝓝 (boundarySeries b (fun n => Real.log n) v)) := by
    let w := fun n : ℕ => b n * Complex.exp ((-(v*Real.log n):ℝ)*I)
    have sw : Summable w := Summable.of_norm_bounded hb fun n => by simp only [w,norm_mul,expnorm,mul_one,le_refl]
    have eq (N : ℕ) : P N v=∑ n ∈ Finset.range (N+1), w n := by
      rw [Finset.range_eq_Ico,Finset.sum_eq_sum_Ico_succ_bot (by omega : 0<N+1),Finset.Ico_add_one_right_eq_Icc]
      simp only [w,b0,zero_mul,zero_add]
      simp only [P,Ingham.polynomial,wave_eq]
    simp_rw [eq]
    exact sw.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have maj (N : ℕ) (v : ℝ) : ‖P N v‖≤∑' n, ‖b n‖ := by
    apply (norm_sum_le ..).trans
    simp_rw [wave_eq,norm_mul,expnorm,mul_one]
    exact hb.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  have limit : Tendsto (fun N => ∫ v in y..y+T, ‖P N v‖^2) atTop
      (𝓝 (∫ v in y..y+T, ‖boundarySeries b (fun n => Real.log n) v‖^2)) := by
    simp only [intervalIntegral.integral_of_le (show y≤y+T by linarith)]
    apply tendsto_integral_filter_of_norm_le_const
    · exact .of_forall fun N => (show Continuous (fun v => ‖P N v‖^2) by dsimp [P,Ingham.polynomial,Ingham.wave]; fun_prop).aestronglyMeasurable
    · exact ⟨(∑' n, ‖b n‖)^2,.of_forall fun N => .of_forall fun v => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (maj N v) 2⟩
    · exact .of_forall fun v => (conv v).norm.pow 2
  apply le_of_tendsto_of_tendsto' limit tendsto_const_nhds
  intro N
  have bound := H N b y (y+T) (by linarith)
  rw [add_sub_cancel_left] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (by intros; positivity)) hC.le)

private lemma halves_tail (q : ℝ → ℝ) (hq : Continuous q) (nonneg : ∀ v, 0≤q v) (D : ℝ) (hd : ∀ v, q v≤D)
    (B T : ℝ) (hT : 0<T) (mov : ∀ u, (∫ v in u..u+T, q v)≤B) :
    (∫ v in Ioi T, q v*cauchyWeight v) ≤ (∑' n : ℕ, (((n:ℝ)+1)^2)⁻¹)*(B/(Real.pi*T^2)) := by
  let r := fun n : ℕ => ((n:ℝ)+1)*T
  let J := fun n : ℕ => Ioc (r n) (r (n+1))
  have inc : Monotone r := fun n m h => mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right h 1) hT.le
  have ub : ¬BddAbove (range r) := by
    rintro ⟨d,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (d/T)
    have hd' := h (mem_range_self n)
    change ((n:ℝ)+1)*T≤d at hd'
    rw [div_lt_iff₀ hT] at hn
    linarith
  have cov : ⋃ n, J n = Ioi T := by simpa [J,r] using iUnion_Ioc_map_succ_eq_Ioi (fun n => inc (bot_le : (⊥:ℕ)≤n)) ub
  have qI : Integrable fun v => q v*cauchyWeight v := by
    apply (cauchyWeight_integrable.const_mul D).mono' (by unfold cauchyWeight; fun_prop)
    exact .of_forall fun v => by
      have nn : 0≤cauchyWeight v := by unfold cauchyWeight; positivity
      rw [Real.norm_of_nonneg (mul_nonneg (nonneg v) nn)]
      exact mul_le_mul_of_nonneg_right (hd v) nn
  have js := hasSum_integral_iUnion (f := fun v => q v*cauchyWeight v) (s := J)
    (fun _ => measurableSet_Ioc) inc.pairwise_disjoint_on_Ioc_succ qI.integrableOn
  rw [cov] at js
  have ss : Summable (fun n : ℕ => (((n:ℝ)+1)^2)⁻¹) := by
    simpa using ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1<2)))
  rw [←js.tsum_eq,←tsum_mul_right]
  apply js.summable.tsum_le_tsum _ (ss.mul_right _)
  intro n
  have rn : 0<r n := by dsimp [r]; positivity
  have e : r (n+1)=r n+T := by dsimp [r]; push_cast; ring
  have hJ : MeasurableSet (J n) := measurableSet_Ioc
  have bound : (∫ v in J n, q v*cauchyWeight v) ≤ ∫ v in J n, q v*((r n)^2)⁻¹/Real.pi := by
    apply setIntegral_mono_on qI.integrableOn _ hJ
    · intro v hv
      have hrv := hv.1.le
      have p : (r n)^2 ≤ 1+v^2 := by nlinarith [pow_le_pow_left₀ rn.le hrv 2]
      rw [cauchyWeight,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (inv_anti₀ (sq_pos_of_pos rn) p) Real.pi_pos.le) (nonneg v)
    · exact (((hq.mul continuous_const).div_const _).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  apply bound.trans
  rw [integral_div,integral_mul_const]
  change (∫ v in Ioc (r n) (r (n+1)), q v)*_/_≤_
  rw [←intervalIntegral.integral_of_le (inc (Nat.le_succ _)),e]
  calc
    _ ≤ B*((r n)^2)⁻¹/Real.pi := by gcongr; exact mov _
    _ = _ := by dsimp [r]; rw [mul_pow, mul_inv_rev]; ring

/-- Two-sided high-frequency part of the GS derivative estimate; any log or twist can be included in b. -/
theorem dirichlet_high_tail : ∃ C : ℝ, 0<C ∧ ∀ b : ℕ → ℂ, b 0=0 → (Summable fun n => ‖b n‖) →
    ∀ T : ℝ, 0<T → Summable (fun n => (T+n)*‖b n‖^2) →
    (∫ v in {v : ℝ | T < |v|}, ‖boundarySeries b (fun n => Real.log n) v‖^2*cauchyWeight v) ≤
    (C/T^2)*(∑' n : ℕ, (T+n)*‖b n‖^2) := by
  obtain ⟨C,c,H⟩ := series_local_mean
  let Z := ∑' n : ℕ, (((n:ℝ)+1)^2)⁻¹
  have z : 0≤Z := tsum_nonneg fun _ => by positivity
  refine ⟨1+2*Z*C/Real.pi,by positivity,?_⟩
  intro b b0 hb T hT sm
  let q := fun v => ‖boundarySeries b (fun n => Real.log n) v‖^2
  have qcont : Continuous q := by
    apply Continuous.pow _ 2; apply Continuous.norm
    unfold boundarySeries
    apply continuous_tsum (fun n => by fun_prop) hb
    intro n v; rw [norm_mul,Complex.norm_exp]; simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,sub_self,Real.exp_zero,mul_one,le_refl]
  let D := ∑' n, ‖b n‖
  let S := ∑' n : ℕ, (T+n)*‖b n‖^2
  have sp : 0≤S := tsum_nonneg fun _ => by positivity
  have bd (v : ℝ) : q v≤D^2 := pow_le_pow_left₀ (norm_nonneg _) (boundarySeries_norm b _ hb v) 2
  have hpos := halves_tail q qcont (fun _ => sq_nonneg _) (D^2) bd (C*S) T hT (H b b0 hb T hT sm)
  have rev : ∀ u : ℝ, (∫ v in u..u+T, q (-v))≤C*S := by
    intro u
    rw [intervalIntegral.integral_comp_neg]
    convert H b b0 hb T hT sm (-(u+T)) using 2; ring
  have hneg := halves_tail (fun v => q (-v)) (qcont.comp continuous_neg) (fun _ => sq_nonneg _)
    (D^2) (fun v => bd (-v)) (C*S) T hT rev
  let f := fun v => q v*cauchyWeight v
  have fi : Integrable f := by
    apply (cauchyWeight_integrable.const_mul (D^2)).mono' (by dsimp [f,cauchyWeight]; fun_prop)
    exact .of_forall fun v => by
      have nn : 0≤cauchyWeight v := by unfold cauchyWeight; positivity
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) nn)]
      exact mul_le_mul_of_nonneg_right (bd v) nn
  have seteq : {v : ℝ | T < |v|}=Iio (-T)∪Ioi T := by
    ext v; simp only [mem_ofPred_eq,lt_abs,mem_union,mem_Iio,mem_Ioi]; grind
  change (∫ v in {v : ℝ | T < |v|}, f v)≤_
  have dj : Disjoint (Iio (-T)) (Ioi T) := Set.disjoint_left.mpr fun v hl hr => by
    change v < -T at hl; change T<v at hr; linarith
  rw [seteq,setIntegral_union dj measurableSet_Ioi fi.integrableOn fi.integrableOn]
  have e : (∫ v in Iio (-T), f v)=∫ v in Ioi T, q (-v)*cauchyWeight v := by
    rw [←integral_Iic_eq_integral_Iio,←integral_comp_neg_Ioi]; simp [f,cauchyWeight]
  rw [e]
  apply (add_le_add hneg hpos).trans
  change Z*(C*S/(Real.pi*T^2))+Z*(C*S/(Real.pi*T^2)) ≤ ((1+2*Z*C/Real.pi)/T^2)*S
  field_simp
  nlinarith [mul_nonneg Real.pi_pos.le sp]
end MR2016
