import MR5Brun
import MR5Mertens

noncomputable section
set_option autoImplicit false
open Finset Set Filter
namespace MR2016

def sieveProduct (S : Finset ℕ) := ∏ p ∈ S,p

private lemma trunc_euler (P : Finset ℕ) (k : ℕ) :
    (∑ S ∈ smallSubsets P k, (-1:ℝ)^S.card/(sieveProduct S:ℝ)) ≤
    (∏ p ∈ P, (1-(p:ℝ)⁻¹)) + (∏ p ∈ P,(1+2/(p:ℝ)))/(2:ℝ)^k := by
  classical
  let D := smallSubsets P k
  let wc := fun S : Finset ℕ => (-1:ℝ)^S.card/(sieveProduct S:ℝ)
  let w := fun S : Finset ℕ => (2:ℝ)^S.card/(sieveProduct S:ℝ)
  have sub : D⊆P.powerset := Finset.filter_subset ..
  have full : (∏ p ∈ P,(1-(p:ℝ)⁻¹))=∑ S ∈ P.powerset,wc S := by
    simp only [sub_eq_add_neg,Finset.prod_one_add]; apply Finset.sum_congr rfl; intro S _
    simp [wc,sieveProduct,Finset.prod_neg,div_eq_mul_inv,Finset.prod_inv_distrib]
  have wt : (∏ p ∈ P, (1+2/(p:ℝ)))=∑ S ∈ P.powerset,w S := by
    rw [Finset.prod_one_add]; apply Finset.sum_congr rfl; intro S _
    simp [w,sieveProduct,Finset.prod_div_distrib]
  have small (S : Finset ℕ) (hs : S ∈ P.powerset\D) : -wc S ≤ w S/(2:ℝ)^k := by
    have above : k≤S.card := by
      have m := Finset.mem_sdiff.mp hs
      by_contra! h; exact m.2 (Finset.mem_filter.mpr ⟨m.1,h.le⟩)
    have pow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) above
    have sign := neg_abs_le ((-1:ℝ)^S.card)
    have ab : |(-1:ℝ)^S.card|=1 := by simp
    dsimp [wc,w]; rw [←neg_div,div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [pow,mul_le_mul_of_nonneg_right (by linarith only [sign,ab] : -((-1:ℝ)^S.card)≤1) (by positivity : 0≤(2:ℝ)^k)]
  change (∑ S ∈ D,wc S) ≤ _
  rw [full,←Finset.sum_sdiff sub,wt,Finset.sum_div]
  have all := Finset.sum_le_sum small
  rw [Finset.sum_neg_distrib] at all
  have enlarged := all.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset : P.powerset\D⊆P.powerset) (fun S _ _ => by dsimp [w]; positivity))
  linarith

/-- Upper sieve for integers in the closed interval [X,2X].
The level and truncation errors are explicit, including floor endpoints. -/
theorem brun_interval (P : Finset ℕ) (q X : ℝ) (k : ℕ) (q1 : 1≤q) (xp : 0<X)
    (pr : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤q) (level : q^(2*k)≤X) :
    (((dyadicNaturals X).filter (fun n => ∀ p ∈ P, ¬p∣n)).card:ℝ) ≤
    X*((∏ p ∈ P, (1-(p:ℝ)⁻¹)) + (∏ p ∈ P,(1+2/(p:ℝ)))/(2:ℝ)^(2*k)) + q^(2*k) := by
  classical
  let D := smallSubsets P (2*k)
  let S := dyadicNaturals X
  have prime {E : Finset ℕ} (m : E∈D) {p : ℕ} (hp : p∈E) := pr p ((Finset.mem_powerset.mp (Finset.mem_filter.mp m).1) hp)
  have pos {E : Finset ℕ} (m : E∈D) : 0<sieveProduct E := Finset.prod_pos (fun _ h => (prime m h).1.pos)
  have ub {E : Finset ℕ} (m : E∈D) : (sieveProduct E:ℝ) ≤ q^(2*k) := by
    simp only [sieveProduct,Nat.cast_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun _ h => (prime m h).2)).trans ((Finset.prod_const q).le.trans (pow_le_pow_right₀ q1 (Finset.mem_filter.mp m).2))
  have card : (D.card:ℝ)≤q^(2*k) := by
    have small : D.image sieveProduct⊆Finset.Icc 1 ⌊q^(2*k)⌋₊ := by
      intro n m; obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp m; exact Finset.mem_Icc.mpr ⟨pos hE,Nat.le_floor (ub hE)⟩
    have id := Finset.card_image_of_injOn (f := sieveProduct) (s := D) (fun u hu v hv eq => by
      have fac {e : Finset ℕ} (m : e∈D) : (sieveProduct e).primeFactors=e := Nat.primeFactors_prod (fun p mp => (prime m mp).1)
      rw [←fac hu,←fac hv,eq])
    have bd := Finset.card_le_card small
    rw [id,Nat.card_Icc] at bd; simp only [Nat.add_sub_cancel] at bd
    exact (by exact_mod_cast bd : (D.card:ℝ)≤(⌊q^(2*k)⌋₊:ℝ)).trans (Nat.floor_le (pow_nonneg (zero_le_one.trans q1) _))
  have mcount (E : Finset ℕ) (m : E∈D) : |((S.filter (sieveProduct E∣·)).card:ℝ)-X/(sieveProduct E:ℝ)|≤1 := by
    let d := sieveProduct E
    rw [←multiples_dyadic X xp d (pos m), Finset.card_image_of_injective _ (fun _ _ eq => Nat.eq_of_mul_eq_mul_left (pos m) eq)]
    have y1 : 1≤X/(d:ℝ) := (one_le_div (Nat.cast_pos.mpr (pos m))).mpr ((ub m).trans level)
    have b := window_card (zero_le_one.trans y1) y1
    simpa only [window,dyadicNaturals,←two_mul] using b
  have summed := Finset.sum_le_sum (fun n (m : n∈S) => brun_pointwise P k n
    (Nat.cast_pos.mp (xp.trans_le ((mem_dyadic _ xp.le n).mp m).1)) (fun p hp => (pr p hp).1))
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_comm] at summed
  have inner (E : Finset ℕ) (m : E∈D) :
      (∑ n ∈ S, if sieveProduct E∣n then (-1:ℝ)^E.card else 0) ≤ X*((-1:ℝ)^E.card/(sieveProduct E:ℝ))+1 := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    let N : ℝ := (S.filter (sieveProduct E∣·)).card
    have sign : |(-1:ℝ)^E.card|=1 := by simp
    have bd := abs_le.mp (show |(N-X/(sieveProduct E:ℝ))*(-1:ℝ)^E.card|≤1 by rw [abs_mul,sign,mul_one]; exact mcount E m)
    change N*(-1:ℝ)^E.card ≤ _
    linarith only [bd.2,show (N-X/(sieveProduct E:ℝ))*(-1:ℝ)^E.card=N*(-1:ℝ)^E.card-X*((-1:ℝ)^E.card/(sieveProduct E:ℝ)) by ring]
  apply summed.trans ((Finset.sum_le_sum inner).trans ?_)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_left (trunc_euler P (2*k)) xp.le) card
end MR2016
