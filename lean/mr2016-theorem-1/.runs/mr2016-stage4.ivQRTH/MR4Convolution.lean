import MR4Divisors

noncomputable section
set_option autoImplicit false
open Finset Complex
namespace MR2016

def dirBlock (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, a n/(n:ℂ)^(1+(t:ℂ)*I)

def words (P B : Finset ℕ) (k : ℕ) := (Fintype.piFinset (fun _ : Fin k => P)) ×ˢ B

def wordIndex {k : ℕ} (u : (Fin k → ℕ) × ℕ) : ℕ := (∏ i, u.1 i)*u.2

def wordCoeff {k : ℕ} (c a : ℕ → ℂ) (u : (Fin k → ℕ) × ℕ) := (∏ i, c (u.1 i))*a u.2

def mixedCoeff (P B : Finset ℕ) (k : ℕ) (c a : ℕ → ℂ) (n : ℕ) :=
  ∑ u ∈ (words P B k).filter (fun u => wordIndex u=n), wordCoeff c a u

private lemma cpow_prod {ι : Type*} (S : Finset ι) (v : ι → ℕ) (s : ℂ) :
    ((∏ i ∈ S, v i : ℕ):ℂ)^s = ∏ i ∈ S,(v i:ℂ)^s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [Finset.prod_insert hi,Finset.prod_insert hi,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,ih]

theorem mixed_expansion (P B : Finset ℕ) (k : ℕ) (c a : ℕ → ℂ) (t : ℝ) :
    dirBlock P c t^k*dirBlock B a t = dirBlock ((words P B k).image wordIndex) (mixedCoeff P B k c a) t := by
  classical
  let s := 1+(t:ℂ)*I
  unfold dirBlock
  rw [Finset.sum_pow',Finset.sum_mul_sum,←Finset.sum_product']
  change (∑ u ∈ words P B k, (∏ i, c (u.1 i)/(u.1 i:ℂ)^s)*(a u.2/(u.2:ℂ)^s)) = _
  have eq (u : (Fin k → ℕ) × ℕ) :
      (∏ i, c (u.1 i)/(u.1 i:ℂ)^s)*(a u.2/(u.2:ℂ)^s) = wordCoeff c a u/(wordIndex u:ℂ)^s := by
    rw [Finset.prod_div_distrib,wordIndex,wordCoeff,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,cpow_prod]; ring
  simp_rw [eq]
  rw [←Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem (s := words P B k) wordIndex hu)
    (fun u => wordCoeff c a u/(wordIndex u:ℂ)^s)]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold mixedCoeff; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [(Finset.mem_filter.mp hu).2]

theorem mixed_coeff_bound (P B : Finset ℕ) (k : ℕ) (c a : ℕ → ℂ)
    (hp : ∀ p ∈ P, p.Prime) (hc : ∀ p ∈ P, ‖c p‖≤1) (ha : ∀ m ∈ B, ‖a m‖≤1) (n : ℕ) :
    ‖mixedCoeff P B k c a n‖ ≤ (k.factorial:ℝ)*3^(blockDivisors P n).card := by
  classical
  let D := blockDivisors P n
  let F := (words P B k).filter (fun u => wordIndex u=n)
  have mem {u : (Fin k → ℕ) × ℕ} (h : u∈F) : ∀ i, u.1 i∈P :=
    Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
  have inj : (F.card:ℝ) ≤ (D.card:ℝ)^k := by
    have h := Finset.card_le_card_of_injOn (s := F) (t := Fintype.piFinset (fun _ : Fin k => D)) Prod.fst (by
      intro u hu; apply Fintype.mem_piFinset.mpr; intro i
      have hh := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨mem hu i,?_⟩
      rw [←hh]; exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i => u.1 i) (Finset.mem_univ i)) _) (by
      intro u hu v hv equ
      apply Prod.ext equ
      have e := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
      change (∏ i, u.1 i)*u.2=(∏ i, v.1 i)*v.2 at e
      change u.1=v.1 at equ
      rw [←equ] at e
      exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i _ => (hp _ (mem hu i)).pos) e)
    simpa only [Fintype.card_piFinset_const,Fintype.card_fin,Nat.cast_pow] using (show (F.card:ℝ) ≤ ((Fintype.piFinset (fun _ : Fin k => D)).card:ℝ) by exact_mod_cast h)
  have b : ‖mixedCoeff P B k c a n‖≤(F.card:ℝ) := by
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun u (hu : u∈F) => ?_)).trans_eq (by simp)
    have g : ‖∏ i, c (u.1 i)‖≤1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hc _ (mem hu i))
    exact (norm_mul ..).le.trans ((mul_le_of_le_one_left (norm_nonneg _) g).trans (ha _ (Finset.mem_product.mp (Finset.mem_filter.mp hu).1).2))
  apply (b.trans inj).trans
  have e := (div_le_iff₀ (show 0<(k.factorial:ℝ) by positivity)).mp (Real.pow_div_factorial_le_exp (x := (D.card:ℝ)) (by positivity) k)
  rw [show (D.card:ℝ) = D.card*(1:ℝ) by simp,Real.exp_nat_mul] at e
  simp only [mul_one] at e
  apply e.trans
  rw [mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _) (by positivity)
end MR2016
