import MR3GlobalMass
import MR3Distance

noncomputable section
set_option autoImplicit false
open Complex Filter
namespace MR2016

/-- Critical-line Euler factor including every prime power of an ordinary multiplicative function. -/
def primeEuler (f : ℕ → ℝ) (t : ℝ) (p : ℕ) : ℂ :=
  let w := phase (-t) p / (p:ℂ)
  1 + ((f p:ℂ)*w + ∑' k : ℕ, (f (p^(k+2)):ℂ)*w^(k+2))

def eulerAtOne (X t : ℝ) (f : ℕ → ℝ) : ℂ :=
  ∏ p ∈ primes (cutoff (Real.log X)) 0 (Real.log X), primeEuler f t p

private lemma norm_one_add_exp (z : ℂ) : ‖1+z‖ ≤ Real.exp (z.re+‖z‖^2/2) := by
  let a := z.re+‖z‖^2/2
  have e : ‖1+z‖^2=1+2*z.re+‖z‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_add]; simp; ring
  have ee : Real.exp a^2=Real.exp (2*a) := by rw [pow_two,←Real.exp_add]; congr 1; ring
  have et := Real.add_one_le_exp (2*a)
  rw [←ee] at et
  change ‖1+z‖≤Real.exp a
  have sq : ‖1+z‖^2 ≤ Real.exp a^2 := by dsimp [a] at et ⊢; linarith
  nlinarith [Real.exp_pos a,norm_nonneg (1+z)]

lemma primeEuler_bound (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) (t : ℝ) {p : ℕ} (hp : p.Prime) :
    ‖primeEuler f t p‖ ≤ Real.exp ((p:ℝ)⁻¹*(f p*Real.cos (t*Real.log p))+4*((p:ℝ)⁻¹)^2) := by
  let r := (p:ℝ)⁻¹
  let w := phase (-t) p/(p:ℂ)
  have pp : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have rp : 0≤r := by dsimp [r]; positivity
  have rh : r≤1/2 := by dsimp [r]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; exact hp.two_le
  have rr : r<1 := by linarith
  have wn : ‖w‖=r := by simp [w,r,phase_norm,one_div]
  let tail := ∑' k : ℕ, (f (p^(k+2)):ℂ)*w^(k+2)
  have geom := (hasSum_geometric_of_lt_one rp rr).mul_right (r^2)
  have bd : ‖tail‖ ≤ (1-r)⁻¹*r^2 := by
    apply tsum_of_norm_bounded geom
    intro k
    rw [norm_mul,norm_pow,wn,Complex.norm_real,Real.norm_eq_abs,pow_add]
    apply le_trans (mul_le_mul_of_nonneg_right (hf _) (by positivity)); simp [pow_add]
  have bd' : ‖tail‖≤2*r^2 := by
    apply bd.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have zn : ‖(f p:ℂ)*w‖≤r := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,wn]
    simpa using mul_le_mul_of_nonneg_right (hf p) rp
  have un : ‖(f p:ℂ)*w+tail‖≤2*r := by
    have tr := norm_add_le ((f p:ℂ)*w) tail
    nlinarith [mul_nonneg rp (show 0≤1/2-r by linarith)]
  have pres : (phase (-t) p).re=Real.cos (t*Real.log p) := by
    unfold phase
    rw [show I*↑(-t)*(Real.log p:ℝ) = (↑(-(t*Real.log p)):ℂ)*I by push_cast; ring,Complex.exp_ofReal_mul_I_re,Real.cos_neg]
  have zr : ((f p:ℂ)*w).re=r*(f p*Real.cos (t*Real.log p)) := by
    rw [show w=phase (-t) p*(r:ℂ) by simp [w,r,div_eq_mul_inv],Complex.mul_re,Complex.mul_re]
    simp [pres]; ring
  apply (norm_one_add_exp ((f p:ℂ)*w+tail)).trans
  apply Real.exp_le_exp.mpr
  rw [Complex.add_re,zr]
  change _ ≤ r*(f p*Real.cos (t*Real.log p))+4*r^2
  nlinarith [Complex.re_le_norm tail, mul_self_le_mul_self (norm_nonneg _) un]

/-- GS §4 Euler-product input with uniform constants and no complete-multiplicativity hypothesis. -/
theorem euler_distance_bound : ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 2≤Real.log X → ∀ t : ℝ,
    ∀ f : ℕ → ℝ, (∀ n, |f n|≤1) →
    ‖eulerAtOne X t f‖ ≤ C*Real.log X*Real.exp (-primeDistance X f t) := by
  obtain ⟨B,HM⟩ := prime_mass_upper
  let V := ∑' n : ℕ, ((n:ℝ)^2)⁻¹
  refine ⟨Real.exp (B+4*V),Real.exp_pos _,?_⟩
  intro X hX t f hf
  let P := primes (cutoff (Real.log X)) 0 (Real.log X)
  have hsum : ∑ p ∈ P, ((p:ℝ)⁻¹)^2 ≤ V := by
    simp_rw [inv_pow]
    exact (Real.summable_nat_pow_inv.mpr (by norm_num : 1<2)).sum_le_tsum P (by intros; positivity)
  have diff : (∑ p ∈ P, (p:ℝ)⁻¹*(f p*Real.cos (t*Real.log p))) =
      primeMassUpTo (Real.log X)-primeDistance X f t := by
    unfold primeMassUpTo primeDistance
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [eulerAtOne,norm_prod]
  calc
    _ ≤ ∏ p ∈ P, Real.exp ((p:ℝ)⁻¹*(f p*Real.cos (t*Real.log p))+4*((p:ℝ)⁻¹)^2) :=
      Finset.prod_le_prod₀ (by intros; positivity) fun p h => primeEuler_bound f hf t (Finset.mem_filter.mp h).2.1
    _ = _ := (Real.exp_sum ..).symm
    _ ≤ Real.exp ((B+4*V)+Real.log (Real.log X)-primeDistance X f t) := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,diff]
      exact Real.exp_le_exp.mpr (by linarith [HM (Real.log X) hX])
    _ = _ := by rw [Real.exp_sub,Real.exp_add,Real.exp_log (by linarith),Real.exp_neg,div_eq_mul_inv]

end MR2016
