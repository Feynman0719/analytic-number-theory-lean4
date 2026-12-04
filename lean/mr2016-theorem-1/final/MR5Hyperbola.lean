import MR5MobiusEuler
import MR5PrimePowerMass

noncomputable section
set_option autoImplicit false
open Finset
namespace MR2016

/-- Rearrange all positive factor pairs under an integer hyperbola. -/
lemma divisor_hyperbola (N : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ Ioc 0 N, ∑ z ∈ n.divisorsAntidiagonal,F z.1 z.2) =
    ∑ m ∈ Ioc 0 N,∑ d ∈ Ioc 0 (N/m),F m d := by
  let S := Finset.Ioc 0 N
  let U := (S ×ˢ S).filter fun z : ℕ × ℕ => z.1*z.2≤N
  let prod := fun z : ℕ × ℕ => z.1*z.2
  have mem {m d : ℕ} : (m,d)∈U ↔ 0< m ∧ 0<d ∧ m*d≤N := by
    simp only [U,S,mem_filter,mem_product,mem_Ioc]
    constructor
    · tauto
    · rintro ⟨mp,dp,bd⟩; exact ⟨⟨⟨mp,(Nat.le_mul_of_pos_right m dp).trans bd⟩,
        ⟨dp,(Nat.le_mul_of_pos_left d mp).trans bd⟩⟩,bd⟩
  have fiber (n : ℕ) (hn : n∈S) : U.filter (fun z => prod z=n)=n.divisorsAntidiagonal := by
    ext ⟨m,d⟩
    simp only [mem_filter,mem,prod,Nat.mem_divisorsAntidiagonal]
    obtain ⟨np,nb⟩ := Finset.mem_Ioc.mp hn
    constructor
    · rintro ⟨_,eq⟩; exact ⟨eq,np.ne'⟩
    · rintro ⟨eq,_⟩
      exact ⟨⟨Nat.pos_of_mul_pos_right (eq.symm ▸ np),Nat.pos_of_mul_pos_left (eq.symm ▸ np),eq ▸ nb⟩,eq⟩
  have rows (m : ℕ) (hm : m∈S) : S.filter (fun d => m*d≤N) = Ioc 0 (N/m) := by
    have mp := (mem_Ioc.mp hm).1
    ext d; simp only [S,mem_filter,mem_Ioc,Nat.le_div_iff_mul_le mp]
    rw [Nat.mul_comm d m]
    constructor
    · tauto
    · rintro ⟨dp,b⟩; exact ⟨⟨dp,(Nat.le_mul_of_pos_left d mp).trans b⟩,b⟩
  calc
    _ = ∑ n ∈ S,∑ z ∈ U with prod z=n,F z.1 z.2 :=
      Finset.sum_congr rfl fun n m => by rw [fiber n m]
    _ = ∑ z ∈ U,F z.1 z.2 := Finset.sum_fiberwise_of_maps_to (fun ⟨m,d⟩ h =>
      Finset.mem_Ioc.mpr ⟨Nat.mul_pos (mem.mp h).1 (mem.mp h).2.1,(mem.mp h).2.2⟩) _
    _ = ∑ m ∈ S,∑ d ∈ S with m*d≤N,F m d := by
      simp only [U,Finset.sum_filter,Finset.sum_product]
    _ = _ := Finset.sum_congr rfl fun m hm => by rw [rows m hm]

lemma mobius_log_term (f : ℕ → ℝ) (fm : RealMultiplicative f) (hf : ∀ n, |f n|≤1)
    {n : ℕ} (np : 0<n) :
    |mobiusDifference f n| *Real.log n ≤
      ∑ z ∈ n.divisorsAntidiagonal,2*|mobiusDifference f z.1| *primePowerLog z.2 := by
  let D := fun p : ℕ => p^n.factorization p
  let E := fun p : ℕ => (n/D p,D p)
  have divi (p) : D p ∣ n := Nat.ordProj_dvd n p
  have prime {p : ℕ} (m : p∈n.primeFactors) := Nat.prime_of_mem_primeFactors m
  have nz {p : ℕ} (m : p∈n.primeFactors) : n.factorization p≠0 :=
    ((prime m).factorization_pos_of_dvd np.ne' (Nat.dvd_of_mem_primeFactors m)).ne'
  have logId : Real.log n = ∑ p ∈ n.primeFactors,Real.log (D p) := by
    have id : (n:ℝ)=∏ p ∈ n.primeFactors,(D p:ℝ) := by exact_mod_cast Nat.prod_primeFactors_pow_factorization np.ne'
    rw [id,Real.log_prod (fun p hp => by exact_mod_cast pow_ne_zero _ (prime hp).ne_zero)]
  rw [logId,Finset.mul_sum]
  apply Finset.sum_le_sum_of_injOn E
  · intro p mp q mq eq
    exact ((prime mp).pow_inj' (prime mq) (nz mp) (nz mq) (congrArg Prod.snd eq)).1
  · intro z mz; obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp mz
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel (divi p),np.ne'⟩
  · intro p mp
    have pp := prime mp
    have pw := pp.prime.isPrimePow.pow (nz mp)
    have cop := (Nat.coprime_ordCompl pp np.ne').pow_left (n.factorization p)
    have eq := (mobiusDifference_mul fm).2 cop
    rw [Nat.ordProj_mul_ordCompl_eq_self] at eq
    have small : |mobiusDifference f (D p)|≤2 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (nz mp)
      dsimp [D]; rw [hk,mobius_prime_power f pp k]
      linarith [abs_sub (f (p^(k+1))) (f (p^k)),hf (p^(k+1)),hf (p^k)]
    change _ ≤ 2*|mobiusDifference f (n/D p)| *primePowerLog (D p)
    rw [primePowerLog,ite_eq_left pw,eq,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right small (abs_nonneg _))
      (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ pp.pos))
  · intro z _ _; exact mul_nonneg (by positivity) (primePowerLog_nonneg _)
end MR2016
