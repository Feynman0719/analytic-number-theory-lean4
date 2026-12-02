import MR3Halasz
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic

noncomputable section
set_option autoImplicit false
open Finset ArithmeticFunction
namespace MR2016

def normalizedAF (f : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n=0 then 0 else f n, by simp⟩

lemma normalizedAF_apply (f : ℕ → ℝ) {n : ℕ} (hn : n≠0) : normalizedAF f n=f n := by simp [normalizedAF,hn]

def mobiusDifference (f : ℕ → ℝ) : ArithmeticFunction ℝ := normalizedAF f * ↑moebius

lemma mobiusDifference_mul {f : ℕ → ℝ} (fm : RealMultiplicative f) :
    (mobiusDifference f).IsMultiplicative := by
  apply IsMultiplicative.mul _ isMultiplicative_moebius.intCast
  apply IsMultiplicative.iff_ne_zero.mpr
  exact ⟨(normalizedAF_apply f one_ne_zero).trans fm.1,fun ha hb cop => by
    rw [normalizedAF_apply _ (mul_ne_zero ha hb),normalizedAF_apply _ ha,normalizedAF_apply _ hb,fm.2 _ _ cop]⟩

theorem mobius_reconstruct (f : ℕ → ℝ) {n : ℕ} (np : n≠0) :
    ∑ d ∈ n.divisors,mobiusDifference f d=f n := by
  rw [←coe_mul_zeta_apply,mobiusDifference,mul_assoc,coe_moebius_mul_coe_zeta,mul_one,normalizedAF_apply _ np]

lemma mobius_prime_power (f : ℕ → ℝ) {p : ℕ} (pp : p.Prime) (k : ℕ) :
    mobiusDifference f (p^(k+1))=f (p^(k+1))-f (p^k) := by
  have a := mobius_reconstruct f (pow_ne_zero k pp.ne_zero)
  have b := mobius_reconstruct f (pow_ne_zero (k+1) pp.ne_zero)
  rw [Nat.sum_divisors_prime_pow pp] at a b
  rw [sum_range_succ,a] at b; linarith

def mobiusWeight (f : ℕ → ℝ) (n : ℕ) : ℝ := |mobiusDifference f n|/n

lemma mobius_local_euler {f : ℕ → ℝ} (fm : RealMultiplicative f) (hf : ∀ n, |f n|≤1)
    {p : ℕ} (pp : p.Prime) :
    Summable (fun k : ℕ => ‖mobiusWeight f (p^k)‖) ∧
      ∑' k : ℕ,mobiusWeight f (p^k) ≤ Real.exp ((1-f p)/p+4*((p:ℝ)⁻¹)^2) := by
  let r := (p:ℝ)⁻¹
  have pr : 2≤(p:ℝ) := by exact_mod_cast pp.two_le
  have rn : 0≤r := by dsimp [r]; positivity
  have rh : r≤1/2 := by dsimp [r]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; exact pp.two_le
  have rs : r<1 := by linarith
  have powbd (k : ℕ) : mobiusWeight f (p^(k+2))≤2*r^(k+2) := by
    unfold mobiusWeight
    rw [mobius_prime_power f pp (k+1),Nat.cast_pow,div_eq_mul_inv,←inv_pow]
    exact mul_le_mul_of_nonneg_right ((abs_sub ..).trans (add_le_add (hf _) (hf _)) |>.trans_eq (by norm_num)) (by positivity)
  have nn (n : ℕ) : 0≤ mobiusWeight f n := by dsimp [mobiusWeight]; positivity
  let v := fun k : ℕ => mobiusWeight f (p^k)
  have geo := ((hasSum_geometric_of_lt_one rn rs).mul_right (r^2)).mul_left 2
  have tail : Summable (fun k : ℕ => v (k+2)) := by
    apply Summable.of_nonneg_of_le (fun k => nn _) _ geo.summable
    intro k; simpa only [v,pow_add] using powbd k
  have all := (summable_nat_add_iff 2).mp tail
  refine ⟨all.congr (fun k => (Real.norm_of_nonneg (nn _)).symm),?_⟩
  have bd := tail.tsum_le_tsum (fun k => by simpa only [v,pow_add] using powbd k) geo.summable
  rw [geo.tsum_eq] at bd
  have coeff : (1-r)⁻¹≤2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have tw := mul_le_mul_of_nonneg_right coeff (sq_nonneg r)
  have v0 : v 0=1 := by simp [v,mobiusWeight,(mobiusDifference_mul fm).1]
  have v1 : v 1=(1-f p)/p := by
    have m := mobius_prime_power f pp 0
    simp only [pow_zero,pow_one,Nat.zero_add,fm.1] at m
    simp only [v,pow_one,mobiusWeight,m,abs_of_nonpos (by linarith [(abs_le.mp (hf p)).2] : f p-1≤0),neg_sub]
  change ∑' k,v k≤_
  rw [←all.sum_add_tsum_nat_add 2,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,v0,v1]
  apply le_trans _ (Real.add_one_le_exp _)
  change _≤(1-f p)/p+4*r^2+1
  linarith
end MR2016
