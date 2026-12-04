import MR3PrefixEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Sum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set MeasureTheory Complex
namespace MR2016

/-- The truncated ordinary partial sum with the same endpoint convention as logPrefix. -/
def plainPrefix (X t : ℝ) (f : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, if Real.log n<x then twistedTerm f t n else 0

private lemma norm_twist (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) (t : ℝ) (n : ℕ) :
    ‖twistedTerm f t n‖≤1 := by simpa [twistedTerm,norm_mul,phase_norm,Real.norm_eq_abs] using hf n

/-- Removing a logarithm costs at most twice the length of the original prefix. -/
theorem prefix_remove_log (X t : ℝ) (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) {x : ℝ} (hx : 0≤x) :
    x*‖plainPrefix X t f x‖ ≤ ‖logPrefix X t f x‖+2*Real.exp x := by
  let S := (Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ => Real.log n<x
  let Y := Real.exp x
  have yp : 1≤Y := Real.one_le_exp hx
  have mem {n : ℕ} (h : n∈S) : n∈Finset.Ioc 0 ⌊Y⌋₊ := by
    obtain ⟨hl,hu⟩ := Finset.mem_filter.mp h
    have hn : 0<n := (Finset.mem_Icc.mp hl).1
    refine Finset.mem_Ioc.mpr ⟨hn,Nat.le_floor ?_⟩
    rw [←Real.exp_log (Nat.cast_pos.mpr hn)]
    exact Real.exp_le_exp.mpr hu.le
  have eq : (x:ℂ)*plainPrefix X t f x-logPrefix X t f x =
      ∑ n ∈ S, twistedTerm f t n*((x-Real.log n:ℝ):ℂ) := by
    simp only [plainPrefix,logPrefix,S,←Finset.sum_filter,Finset.mul_sum,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by push_cast; ring
  have e : ‖(x:ℂ)*plainPrefix X t f x-logPrefix X t f x‖≤2*Y := by
    rw [eq]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ n ∈ S, (x-Real.log n) := Finset.sum_le_sum fun n hn => by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hn).2.le)]
        exact mul_le_of_le_one_left (sub_nonneg.mpr (Finset.mem_filter.mp hn).2.le) (norm_twist f hf t n)
      _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, (x-Real.log n) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (fun _ hn => mem hn)
        intro n hn _
        obtain ⟨hp,hn'⟩ := Finset.mem_Ioc.mp hn
        have hny : (n:ℝ)≤Y := (by exact_mod_cast hn' : (n:ℝ)≤(⌊Y⌋₊:ℝ)).trans (Nat.floor_le (by linarith))
        simpa [Y] using sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hp) hny)
      _ ≤ _ := by
        rw [Finset.sum_sub_distrib,Finset.sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
        have hs := Real.le_sum_log' yp
        change Y*Real.log (Real.exp x)-2*Y≤_ at hs
        rw [Real.log_exp] at hs
        linarith [mul_le_mul_of_nonneg_right (Nat.floor_le (show 0≤Y by linarith)) hx]
  have h := norm_le_norm_sub_add ((x:ℂ)*plainPrefix X t f x) (logPrefix X t f x)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hx] at h
  linarith

private lemma prefix_meas (X t : ℝ) (f : ℕ → ℝ) :
    Measurable (plainPrefix X t f) ∧ Measurable (logPrefix X t f) := by
  constructor <;> apply Finset.measurable_fun_sum <;> intro n _ <;>
    exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- A single logarithmic scale with the smoothing parameter chosen to be its reciprocal. -/
theorem prefix_band_bound : ∃ C K : ℝ, 0<C ∧ 0<K ∧ ∀ X : ℝ, 2≤Real.log X → 0<X →
    ∀ f : ℕ → ℝ, RealMultiplicative f → (∀ n, |f n|≤1) →
    ∀ t T v : ℝ, 1≤T → 1≤v → v≤Real.log X →
    (∫ x in Ioc (v/2) v, Real.exp (-x)*‖plainPrefix X t f x‖) ≤
      K*(C*Real.log X*(Real.exp (-minDistance X f t (2*T)) + 2/(v*(Real.pi*T))) + 1+v/T) := by
  obtain ⟨C,D,hC,hD,H⟩ := log_prefix_energy
  refine ⟨C,4*Real.exp 1*(D+1)+4,hC,by positivity,?_⟩
  intro X hX xp f fm hf t T v hT hv upper
  have vp : 0<v := by linarith
  have tp : 0<T := by linarith
  let a := 1/v
  let m := minDistance X f t (2*T)
  let U := C*Real.log X*(Real.exp (-m)+2/(v*(Real.pi*T)))
  let B := U+1+v/T
  have u0 : 0≤U := by dsimp [U]; positivity [show 0≤Real.log X by linarith]
  have bp : 0<B := by dsimp [B]; positivity
  let w := fun x : ℝ => Real.exp (-((1+a)*x))*‖logPrefix X t f x‖
  let J := Ioc (v/2) v
  have sub : J ⊆ Ioc 0 (Real.log X) := fun x hx => ⟨(half_pos vp).trans hx.1,hx.2.trans upper⟩
  have h := H X hX xp f fm hf a T t (by dsimp [a]; positivity) ((div_le_one vp).mpr hv) tp
  have hmin : min (1+1/a) (C*Real.log X*(Real.exp (-m)+2*a/(Real.pi*T))) ≤ U := by
    apply min_le_of_right_le; dsimp [U,a]; apply le_of_eq; ring
  have mpos : 0 ≤ min (1+1/a) (C*Real.log X*(Real.exp (-m)+2*a/(Real.pi*T))) := by
    dsimp [a]; apply le_min <;> positivity [show 0≤Real.log X by linarith]
  have q := pow_le_pow_left₀ mpos hmin 2
  have wall : IntegrableOn (fun x => (w x)^2) (Ioc 0 (Real.log X)) := by
    let n := ∑ i ∈ Finset.Icc 1 ⌊X⌋₊, ‖twistedTerm f t i*(Real.log i:ℝ)‖
    apply Measure.integrableOn_of_bounded (M := n^2) measure_Ioc_lt_top.ne
      (by apply Measurable.aestronglyMeasurable; have hm := (prefix_meas X t f).2; dsimp [w]; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) _ 2
    apply (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by
      dsimp [a]; exact neg_nonpos.mpr (mul_nonneg (by positivity) hx.1.le)))).trans
    apply (norm_sum_le ..).trans
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs <;> simp only [le_refl,norm_zero]; positivity
  have wi : IntegrableOn (fun x => (w x)^2) J := wall.mono_set sub
  have est : (∫ x in J, (w x)^2) ≤ D*v*B^2 := by
    apply (setIntegral_mono_set wall (.of_forall fun x => sq_nonneg _) (Filter.Eventually.of_forall sub)).trans
    apply h.trans
    have main : U^2+(1/(v*T))+v^2/T^2≤B^2 := by
      have one : 1/(v*T) ≤ 1 := (div_le_one (by positivity)).mpr (one_le_mul_of_one_le_of_one_le hv hT)
      dsimp [B]; rw [← div_pow]
      nlinarith [show 0≤v/T by positivity,mul_nonneg u0 (show 0≤v/T by positivity)]
    have id : D*v*B^2 = D*(v*B^2) := by ring
    rw [id]; apply mul_le_mul_of_nonneg_left _ hD.le
    dsimp only [a,m] at q ⊢
    apply (add_le_add (add_le_add (div_le_div_of_nonneg_right q (by positivity)) (le_refl (1/T))) (le_refl (1/((1/v)^3*T^2)))).trans
    calc
      _ = v*(U^2+1/(v*T)+v^2/T^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left main vp.le
  let g := fun x : ℝ => (2/v)*(Real.exp 1*( (w x)^2/B+B)+2)
  have gI : IntegrableOn g J := by
    exact (((wi.div_const B).add (integrableOn_const measure_Ioc_lt_top.ne)).const_mul _ |>.add
      (integrableOn_const measure_Ioc_lt_top.ne)).const_mul _
  have upper' := integral_mono_of_nonneg (μ := volume.restrict J)
    (Filter.Eventually.of_forall (fun x => mul_nonneg (Real.exp_pos (-x)).le (norm_nonneg (plainPrefix X t f x)))) gI
  apply (upper' ?_).trans
  · dsimp only [g]
    rw [integral_const_mul,integral_add (f := fun x => Real.exp 1*((w x)^2/B+B)) (g := fun _ => (2:ℝ)) (((wi.div_const B).add (integrableOn_const measure_Ioc_lt_top.ne)).const_mul _)
      (integrableOn_const measure_Ioc_lt_top.ne),integral_const_mul,integral_add (f := fun x => (w x)^2/B) (g := fun _ => B) (wi.div_const B) (integrableOn_const measure_Ioc_lt_top.ne),
      integral_div, setIntegral_const,setIntegral_const,Real.volume_real_Ioc_of_le (by linarith : v/2≤v)]
    simp only [smul_eq_mul]
    have dz := div_le_div_of_nonneg_right est bp.le
    have eb := Real.add_one_le_exp (1:ℝ)
    change _ ≤ (4*Real.exp 1*(D+1)+4)*B
    have d : (2/v)*(Real.exp 1*(D*v*B^2/B+(v-v/2)*B)+(v-v/2)*2)≤(4*Real.exp 1*(D+1)+4)*B := by
      field_simp
      have b1 : 1≤B := by dsimp [B]; linarith [show 0≤v/T by positivity]
      nlinarith only [b1,mul_nonneg (show 0≤Real.exp 1*D by positivity) bp.le,mul_nonneg (Real.exp_pos 1).le bp.le]
    apply le_trans _ d
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have lo : v/2<x := hx.1
    have hi : x≤v := hx.2
    have x0 : 0≤x := by linarith
    have rem := mul_le_mul_of_nonneg_left (prefix_remove_log X t f hf x0) (Real.exp_pos (-x)).le
    have ex : Real.exp (-x)*Real.exp x = 1 := by rw [←Real.exp_add]; simp
    have ew : Real.exp (-x)*‖logPrefix X t f x‖ ≤ Real.exp 1*w x := by
      dsimp [w]; rw [←mul_assoc,←Real.exp_add]; apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      have ax : a*x≤1 := by dsimp [a]; rw [one_div,inv_mul_le_iff₀ vp]; simpa
      linarith
    have yw : w x≤ (w x)^2/B+B := by
      field_simp [bp.ne']
      nlinarith [sq_nonneg (w x-B),sq_nonneg (w x),sq_nonneg B]
    change _≤g x
    dsimp only [g]; rw [div_mul_eq_mul_div,le_div_iff₀ vp]
    nlinarith [mul_le_mul_of_nonneg_right (show v≤2*x by linarith)
      (mul_nonneg (Real.exp_pos (-x)).le (norm_nonneg (plainPrefix X t f x))),
      mul_le_mul_of_nonneg_left yw (Real.exp_pos 1).le]
end MR2016
