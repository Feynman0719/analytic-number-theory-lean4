import MR3OmitPrime
import MR3PrimeEnergy

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Complex
namespace MR2016

def logPrimePoly (X a y : ℝ) (f : ℕ → ℝ) : ℂ :=
  ∑ p ∈ primesAt X, (Real.log p:ℝ)*((f p:ℂ)*primeWave a y p)

private lemma log_square_mass : Summable fun n : ℕ => Real.log n*((n:ℝ)⁻¹)^2 := by
  have h (n : ℕ) : 0≤Real.log n := by cases n with
    | zero => simp
    | succ n => apply Real.log_nonneg; exact_mod_cast Nat.succ_pos n
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (h n) (sq_nonneg _)) _ ((Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ)< -1)).mul_left 2)
  intro n; rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have est := Real.add_one_le_exp (Real.log n*(1/2))
  have e : Real.log n≤2*(n:ℝ)^(1/2:ℝ) := by rw [Real.rpow_def_of_pos np]; linarith
  rw [show -(3/2:ℝ)=1/2+(-2) by norm_num,Real.rpow_add np,Real.rpow_neg np.le,Real.rpow_two,←inv_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right e (sq_nonneg _)

private lemma abs_series (X a y : ℝ) (ha : 0<a) (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) :
    ‖dampedSeries (smoothCoeff X f) (fun n => Real.log n) a y‖ ≤ 1+1/a := by
  rw [damped_eq]
  apply le_trans _ (reciprocal_power_sum ha)
  apply tsum_of_norm_bounded (Real.summable_nat_rpow.mpr (show -1-a< -1 by linarith)).hasSum
  intro n
  rw [norm_mul,show ‖Complex.exp ((-(y*Real.log n):ℝ)*I)‖=1 by rw [Complex.norm_exp]; simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_self,Real.exp_zero],mul_one]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have nz : 0∉Nat.factoredNumbers (primesAt X) := fun h => Nat.ne_zero_of_mem_factoredNumbers h rfl
    simp only [shiftedCoeff,smoothCoeff,indicator_of_notMem nz,zero_mul,norm_zero,Nat.cast_zero]
    exact Real.rpow_nonneg (by norm_num) _
  · exact shifted_major hf hn

set_option maxHeartbeats 1200000 in
/-- Pointwise small-frequency derivative estimate in terms of the twisted prime polynomial.
Both the ordinary zeta bound and the pretentious-distance bound apply to every erased product. -/
theorem interior_log_bound : ∃ C J : ℝ, 0<C ∧ 0≤J ∧ ∀ X : ℝ, 2≤Real.log X →
    ∀ f : ℕ → ℝ, RealMultiplicative f → (∀ n, |f n|≤1) →
    ∀ a T y t : ℝ, 0<a → a≤1 → 0<T → |y-t|≤T →
    ‖boundarySeries (logCoeff X f a) (fun n => Real.log n) y‖ ≤
      min (1+1/a) (C*Real.log X*(Real.exp (-minDistance X f t (2*T))+2*a/(Real.pi*T))) *
      (‖logPrimePoly X a y f‖+J) := by
  obtain ⟨C,c,H⟩ := damped_halasz_bound
  let V := ∑' n : ℕ, Real.log n*((n:ℝ)⁻¹)^2
  have vn : 0≤V := tsum_nonneg fun n => by
    have h : 0≤Real.log n := by cases n with | zero => simp | succ n => apply Real.log_nonneg; exact_mod_cast Nat.succ_pos n
    positivity
  refine ⟨Real.exp 1*C,8*V,by positivity,by positivity,?_⟩
  intro X hx f hm hf a T y t ha hu ht hy
  let P := primesAt X
  let W := fun p => primeWave a y p
  let E := fun p => localE (fun k => f (p^k)) (W p)
  let D := fun p : ℕ => (Real.log p:ℝ)*localD (fun k => f (p^k)) (W p)
  let A := fun p : ℕ => (Real.log p:ℝ)*((f p:ℂ)*W p)
  let M := minDistance X f t (2*T)
  let U := min (1+1/a) (Real.exp 1*C*Real.log X*(Real.exp (-M)+2*a/(Real.pi*T)))
  have CL : 0≤C*Real.log X := mul_nonneg c.le (by linarith)
  have q : 0≤2*a/(Real.pi*T) := by positivity
  have e1 : 1≤Real.exp 1 := Real.one_le_exp (by norm_num)
  have up : 0≤U := le_min (by positivity) (by positivity [show 0≤Real.log X by linarith])
  have hU (g : ℕ → ℝ) (gm : RealMultiplicative g) (gb : ∀ n, |g n|≤1) (d : M-1 ≤ minDistance X g t (2*T)) :
      ‖dampedSeries (smoothCoeff X g) (fun n => Real.log n) a y‖≤U := by
    apply le_min (abs_series X a y ha g gb)
    apply (H X hx g gm gb a T y t ha ht hy).trans
    have ex : Real.exp (-minDistance X g t (2*T)) ≤ Real.exp 1*Real.exp (-M) := by
      rw [←Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
    have qq := mul_le_mul_of_nonneg_right e1 q
    have b := mul_le_mul_of_nonneg_left (add_le_add ex (show 2*a/(Real.pi*T)≤Real.exp 1*(2*a/(Real.pi*T)) by simpa using qq)) CL
    linarith only [b]
  have full : ‖∏ p ∈ P, E p‖≤U := by
    rw [←shifted_product X a y ha.le f hm hf]; apply hU f hm hf; dsimp [M]; linarith
  have erase (p : ℕ) (hp : p∈P) : ‖∏ q ∈ P.erase p, E q‖≤U := by
    rw [erase_product X a y ha.le f hm hf hp]
    have pp := (Finset.mem_filter.mp hp).2.1
    exact hU _ (omit_mult pp hm) (omit_bound p hf) (omit_min_distance pp hf X t (2*T) (by linarith))
  have rem (p : ℕ) (hp : p∈P) : ‖D p-E p*A p‖≤8*(Real.log p*((p:ℝ)⁻¹)^2) := by
    have pp := (Finset.mem_filter.mp hp).2.1
    have ln := Real.log_nonneg (show 1≤(p:ℝ) by exact_mod_cast pp.pos)
    have b := local_log_remainder (fun k => f (p^k)) (by simp [hm.1]) (fun _ => hf _) (primeWave_le pp ha.le y)
    simp only [pow_one] at b
    have wn : ‖W p‖≤(p:ℝ)⁻¹ := by
      rw [show ‖W p‖=_ from primeWave_norm p a y]
      exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le ln)))
    have e : D p-E p*A p=(Real.log p:ℝ)*(localD (fun k => f (p^k)) (W p)-(f p:ℂ)*W p*E p) := by dsimp [D,A]; ring
    rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ln]
    calc
      _ ≤ Real.log p*(8*‖W p‖^2) := mul_le_mul_of_nonneg_left b ln
      _ ≤ Real.log p*(8*((p:ℝ)⁻¹)^2) := by gcongr
      _ = _ := by ring
  have total := product_log_remainder P E D A
  have sbd : (∑ p ∈ P, ‖∏ q ∈ P.erase p, E q‖*‖D p-E p*A p‖)≤U*(8*V) := by
    calc
      _ ≤ ∑ p ∈ P, U*(8*(Real.log p*((p:ℝ)⁻¹)^2)) := Finset.sum_le_sum fun p hp =>
        mul_le_mul (erase p hp) (rem p hp) (norm_nonneg _) up
      _ ≤ _ := by
        simp_rw [←Finset.mul_sum]
        gcongr
        apply log_square_mass.sum_le_tsum; intro n _
        have hl : 0≤Real.log n := by cases n with | zero => simp | succ n => apply Real.log_nonneg; exact_mod_cast Nat.succ_pos n
        positivity
  rw [log_series_product X a y ha hu f hm hf]
  change ‖∑ p ∈ P, (∏ q ∈ P.erase p, E q)*D p‖≤U*(‖∑ p ∈ P, A p‖+8*V)
  have used := norm_add_le ((∑ p ∈ P, (∏ q ∈ P.erase p, E q)*D p) - (∏ p ∈ P, E p)*(∑ p ∈ P, A p)) ((∏ p ∈ P, E p)*(∑ p ∈ P, A p))
  rw [sub_add_cancel,norm_mul] at used
  linarith [total.trans sbd,mul_le_mul_of_nonneg_right full (norm_nonneg (∑ p ∈ P, A p))]
end MR2016
