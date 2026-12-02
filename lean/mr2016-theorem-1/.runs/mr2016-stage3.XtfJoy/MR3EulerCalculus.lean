import MR3EulerRemainder

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Complex
namespace MR2016

def attenuate (a : ℝ) (f : ℕ → ℝ) (n : ℕ) := if n=0 then 0 else f n*Real.exp (-(a*Real.log n))

lemma attenuate_mult {f : ℕ → ℝ} (hm : RealMultiplicative f) (a : ℝ) : RealMultiplicative (attenuate a f) := by
  constructor
  · simp [attenuate,hm.1]
  · intro m n h
    rcases eq_or_ne m 0 with rfl|mz
    · simp [attenuate]
    rcases eq_or_ne n 0 with rfl|nz
    · simp [attenuate]
    simp only [attenuate,mul_ne_zero mz nz,mz,nz,ite_false,hm.2 m n h,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr mz) (Nat.cast_ne_zero.mpr nz)]
    rw [mul_add,neg_add,Real.exp_add]; ring

lemma attenuate_bounded {f : ℕ → ℝ} (hf : ∀ n, |f n|≤1) {a : ℝ} (ha : 0≤a) (n : ℕ) :
    |attenuate a f n|≤1 := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [attenuate]
  rw [attenuate,ite_eq_right hn.ne',abs_mul,abs_of_pos (Real.exp_pos _)]
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha (Real.log_nonneg (show 1≤(n:ℝ) by exact_mod_cast hn))))
  simpa using mul_le_mul (hf n) h (Real.exp_pos _).le zero_le_one

def primeWave (a y : ℝ) (p : ℕ) : ℂ := (Real.exp (-(a*Real.log p)):ℝ)*(phase (-y) p/(p:ℂ))

lemma primeWave_norm (p : ℕ) (a y : ℝ) : ‖primeWave a y p‖=Real.exp (-(a*Real.log p))*(p:ℝ)⁻¹ := by
  rw [primeWave,norm_mul,norm_div,Complex.norm_natCast,phase_norm,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,one_div]

lemma primeWave_le {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0≤a) (y : ℝ) : ‖primeWave a y p‖≤1/2 := by
  rw [primeWave_norm]
  have pp : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hl := Real.log_nonneg (show 1≤(p:ℝ) by linarith)
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hl))
  apply (mul_le_of_le_one_left (by positivity) h).trans
  rw [one_div]; exact inv_anti₀ (by norm_num) pp

lemma shifted_product (X a y : ℝ) (ha : 0≤a) (f : ℕ → ℝ) (hm : RealMultiplicative f) (hf : ∀ n, |f n|≤1) :
    dampedSeries (smoothCoeff X f) (fun n => Real.log n) a y =
    ∏ p ∈ primesAt X, localE (fun k => f (p^k)) (primeWave a y p) := by
  have eq : dampedSeries (smoothCoeff X f) (fun n => Real.log n) a y =
      boundarySeries (smoothCoeff X (attenuate a f)) (fun n => Real.log n) y := by
    apply tsum_congr; intro n
    by_cases h : n∈Nat.factoredNumbers (primesAt X)
    · simp only [smoothCoeff,indicator_of_mem h,attenuate,ite_eq_right (Nat.ne_zero_of_mem_factoredNumbers h),Complex.ofReal_mul]; ring
    · simp [smoothCoeff,h]
  rw [eq,(smooth_boundary X _ (attenuate_mult hm a) (attenuate_bounded hf ha) y).2]
  unfold eulerAtOne
  refine Finset.prod_congr rfl fun p hp => ?_
  have pp := (Finset.mem_filter.mp hp).2.1
  have e := (localE_summable (fun k => f (p^k)) (fun _ => hf _) (primeWave_le pp ha y)).of_norm.sum_add_tsum_nat_add 2
  rw [localE,←e]
  have id (k : ℕ) : (attenuate a f (p^k):ℂ)*(phase (-y) p/(p:ℂ))^k = (f (p^k):ℂ)*(primeWave a y p)^k := by
    rw [attenuate,ite_eq_right (pow_ne_zero _ pp.ne_zero),Nat.cast_pow,Real.log_pow]
    simp only [primeWave,Complex.ofReal_mul,mul_pow,←Complex.ofReal_pow,←Real.exp_nat_mul]
    rw [show -(a*(↑k*Real.log p))=(k:ℝ)*(-(a*Real.log p)) by ring]; ring
  have lin := id 1
  simp only [pow_one] at lin
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,hm.1,Complex.ofReal_one,mul_one,zero_add,pow_one,primeEuler,lin,id,add_assoc]

private lemma primeWave_deriv (a y : ℝ) (p : ℕ) :
    HasDerivAt (fun v => primeWave a v p) (primeWave a y p*(-I*(Real.log p:ℝ))) y := by
  let u := Real.log p
  let b : ℂ := (Real.exp (-(a*u)):ℝ)/(p:ℂ)
  have eq (v : ℝ) : primeWave a v p = b*Complex.exp ((-(v*u):ℝ)*I) := by
    dsimp only [primeWave,phase,b,u]; simp only [Complex.ofReal_neg,Complex.ofReal_mul]
    rw [show I*(-(v:ℂ))*↑(Real.log p)= -(↑v*↑(Real.log p))*I by ring]; ring
  simp_rw [eq]
  have h := ((((hasDerivAt_id y).mul_const u).neg.ofReal_comp).mul_const I).cexp.const_mul b
  convert h using 1 <;> simp; dsimp [u]; rw [Complex.natCast_log]; ring

lemma localE_height_derivative (a y : ℝ) (ha : 0≤a) {p : ℕ} (hp : p.Prime)
    (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) :
    HasDerivAt (fun v => localE (fun k => f (p^k)) (primeWave a v p))
      ((-I*(Real.log p:ℝ))*localD (fun k => f (p^k)) (primeWave a y p)) y := by
  let w := fun v => primeWave a v p
  let z := -I*(Real.log p:ℝ)
  let d := fun (k : ℕ) (v : ℝ) => z*((k:ℂ)*((f (p^k):ℂ)*(w v)^k))
  let g := fun (k : ℕ) (v : ℝ) => (f (p^k):ℂ)*(w v)^k
  have h (k : ℕ) (v : ℝ) : HasDerivAt (g k) (d k v) v := by
    have hh := ((primeWave_deriv a v p).pow k).const_mul (f (p^k):ℂ)
    convert hh using 1
    cases k <;> simp [d,w,z,pow_succ]; ring
  let M := fun k : ℕ => ‖z‖*‖(k:ℂ)*((f (p^k):ℂ)*(w 0)^k)‖
  have ms : Summable M := (localD_summable (fun k => f (p^k)) (fun _ => hf _) (primeWave_le hp ha 0)).mul_left _
  have eq (v : ℝ) : ‖w v‖=‖w 0‖ := by simp [w,primeWave_norm]
  have der := hasDerivAt_tsum (g := g) (g' := d) (y₀ := 0) ms h (fun k v => by simp only [d,M,norm_mul,norm_pow,eq,le_refl])
    (localE_summable (fun k => f (p^k)) (fun _ => hf _) (primeWave_le hp ha 0)).of_norm y
  unfold localE localD
  rw [←tsum_mul_left]
  exact der

/-- The derivative of the factored product equals the actual log-weighted Dirichlet series. -/
theorem log_series_product (X a y : ℝ) (ha : 0<a) (hu : a≤1) (f : ℕ → ℝ) (hm : RealMultiplicative f) (hf : ∀ n, |f n|≤1) :
    boundarySeries (logCoeff X f a) (fun n => Real.log n) y =
    ∑ p ∈ primesAt X, (∏ q ∈ (primesAt X).erase p, localE (fun k => f (q^k)) (primeWave a y q)) *
      ((Real.log p:ℝ)*localD (fun k => f (p^k)) (primeWave a y p)) := by
  have hd := damped_height_derivative X f hm hf a y ha hu
  simp_rw [shifted_product X a _ ha.le f hm hf] at hd
  have hp := HasDerivAt.fun_finsetProd (u := primesAt X)
    (fun p h => localE_height_derivative a y ha.le (Finset.mem_filter.mp h).2.1 f hf)
  have e := hd.unique hp
  rw [←mul_right_inj' (show -I≠0 by simp),Finset.mul_sum,e]
  apply Finset.sum_congr rfl; intro p _
  rw [smul_eq_mul]; ring

end MR2016
