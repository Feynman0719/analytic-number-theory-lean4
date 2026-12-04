import MR5Mobius

noncomputable section
set_option autoImplicit false
open Finset
namespace MR2016

/-- The reciprocal divisor mass of μ*f is governed by the untwisted distance. -/
theorem mobius_reciprocal_bound : ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 0<N → ∀ f : ℕ → ℝ,
    RealMultiplicative f → (∀ n, |f n|≤1) →
    ∑ n ∈ Finset.Ioc 0 N,mobiusWeight f n ≤ C*Real.exp (primeDistance N f 0) := by
  let V := ∑' n : ℕ, ((n:ℝ)^2)⁻¹
  refine ⟨Real.exp (4*V),Real.exp_pos _,?_⟩
  intro N np f fm hf
  let w := mobiusWeight f
  have nn (n : ℕ) : 0≤w n := by dsimp [w,mobiusWeight]; positivity
  have one : w 1=1 := by simp [w,mobiusWeight,(mobiusDifference_mul fm).1]
  have mult {x y : ℕ} (cop : x.Coprime y) : w (x*y)=w x*w y := by
    simp only [w,mobiusWeight,(mobiusDifference_mul fm).2 cop,Nat.cast_mul,abs_mul]; ring
  have E := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum one
    (fun cop => mult cop) (fun pp => (mobius_local_euler fm hf pp).1) (N+1)).2
  let S := Finset.Ioc 0 N
  let em : {n // n∈S} ↪ (N+1).smoothNumbers :=
    ⟨fun n => ⟨n, Nat.mem_smoothNumbers_of_lt (Finset.mem_Ioc.mp n.2).1
      (Nat.lt_succ_of_le (Finset.mem_Ioc.mp n.2).2)⟩,fun _ _ h => Subtype.ext (congrArg (fun y : (N+1).smoothNumbers => y.val) h)⟩
  let P := (N+1).primesBelow
  have pr {p : ℕ} (m : p∈P) : p.Prime := (Nat.mem_primesBelow.mp m).2
  have eq : P=primes (cutoff (Real.log N)) 0 (Real.log N) := by
    ext p; rw [distance_primes (Nat.cast_pos.mpr np)]
    simp only [P,Nat.mem_primesBelow,Nat.lt_succ_iff,Nat.cast_le]; tauto
  have mass : (∑ p ∈ P,(1-f p)/p)=primeDistance N f 0 := by
    rw [eq]; unfold primeDistance; simp only [zero_mul,Real.cos_zero,mul_one,div_eq_mul_inv,mul_comm]
  have sq : (∑ p ∈ P,((p:ℝ)⁻¹)^2)≤V := by
    simp_rw [inv_pow]; exact (Real.summable_nat_pow_inv.mpr (by norm_num : 1<2)).sum_le_tsum P (by intros; positivity)
  calc
    ∑ n ∈ S,w n = ∑ m ∈ S.attach.map em,w m.val := by
      rw [Finset.sum_map]
      change _=∑ n ∈ S.attach,w n.val
      exact (Finset.sum_attach S w).symm
    _ ≤ ∑' m : (N+1).smoothNumbers,w m.val := E.summable.sum_le_tsum _ (fun _ _ => nn _)
    _ = ∏ p ∈ P,∑' k : ℕ,w (p^k) := E.tsum_eq
    _ ≤ ∏ p ∈ P,Real.exp ((1-f p)/p+4*((p:ℝ)⁻¹)^2) := Finset.prod_le_prod₀
      (fun _ _ => tsum_nonneg (fun _ => nn _)) (fun _ h => (mobius_local_euler fm hf (pr h)).2)
    _ = Real.exp ((∑ p ∈ P,(1-f p)/p)+4*∑ p ∈ P,((p:ℝ)⁻¹)^2) := by
      rw [←Real.exp_sum,Finset.sum_add_distrib,←Finset.mul_sum]
    _ ≤ _ := by rw [mass,←Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
end MR2016
