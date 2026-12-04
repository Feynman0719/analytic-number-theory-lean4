import MR5MobiusMean
import MR5LargeDistance

noncomputable section
set_option autoImplicit false
open Finset Filter
namespace MR2016

def fullPrefix (f : ℕ → ℝ) (m : ℕ) := ∑ d ∈ Finset.Ioc 0 m,f d
def divisorCenter (f : ℕ → ℝ) (N : ℕ) := ∑ d ∈ Finset.Ioc 0 N,mobiusDifference f d/d

lemma prefix_from_divisors (f : ℕ → ℝ) {m N : ℕ} (mn : m≤N) :
    fullPrefix f m = ∑ d ∈ Ioc 0 N, mobiusDifference f d*((m/d:ℕ):ℝ) := by
  have identity (n : ℕ) (np : n∈Ioc 0 m) :
      f n=∑ z ∈ n.divisorsAntidiagonal,mobiusDifference f z.1 := by
    rw [Nat.sum_divisorsAntidiagonal (fun d _ => mobiusDifference f d),mobius_reconstruct _ (Finset.mem_Ioc.mp np).1.ne']
  rw [fullPrefix,Finset.sum_congr rfl identity,divisor_hyperbola m (fun d _ => mobiusDifference f d)]
  simp only [Finset.sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_comm (↑_ : ℝ) (mobiusDifference f _)]
  apply Finset.sum_subset_zero_on_sdiff (Finset.Ioc_subset_Ioc_right mn) _ (fun _ _ => rfl)
  intro d hd
  obtain ⟨hN,hm⟩ := Finset.mem_sdiff.mp hd
  have md : m<d := by have := (Finset.mem_Ioc.mp hN).1; grind
  simp [Nat.div_eq_of_lt md]

theorem prefix_floor_error (f : ℕ → ℝ) {m N : ℕ} (mn : m≤N) :
    |fullPrefix f m-m*divisorCenter f N| ≤ ∑ d ∈ Ioc 0 N,|mobiusDifference f d| := by
  rw [prefix_from_divisors f mn,divisorCenter,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum; intro d hd
  have dp := (Finset.mem_Ioc.mp hd).1
  have dr : 0<(d:ℝ) := Nat.cast_pos.mpr dp
  have lo : ((m/d:ℕ):ℝ)≤ m/(d:ℝ) := by rw [le_div_iff₀ dr]; exact_mod_cast Nat.div_mul_le_self m d
  have hi : (m:ℝ)/d<((m/d:ℕ):ℝ)+1 := by rw [div_lt_iff₀ dr,mul_comm]; exact_mod_cast Nat.lt_mul_div_succ m dp
  rw [show mobiusDifference f d*((m/d:ℕ):ℝ)-m*(mobiusDifference f d/d)=
    mobiusDifference f d*(((m/d:ℕ):ℝ)-m/d) by ring,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)

lemma distance_gap {m N : ℕ} (mp : 0< m) (mn : m≤N) (scale : N≤8*m)
    (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) :
    primeDistance N f 0 ≤ primeDistance m f 0+16 := by
  let P := fun k : ℕ => primes (cutoff (Real.log k)) 0 (Real.log k)
  have np := mp.trans_le mn
  have sub : P m⊆P N := by
    intro p h; obtain ⟨pp,b⟩ := (distance_primes (Nat.cast_pos.mpr mp)).mp h
    exact (distance_primes (Nat.cast_pos.mpr np)).mpr ⟨pp,b.trans (by exact_mod_cast mn)⟩
  let w := fun p : ℕ => (p:ℝ)⁻¹*(1-f p)
  have eq (k : ℕ) : primeDistance k f 0=∑ p ∈ P k,w p := by simp [primeDistance,P,w]
  rw [eq,eq,←Finset.sum_sdiff sub]
  suffices ∑ p ∈ P N\P m,w p≤16 by linarith
  have dr : 0<(m:ℝ) := Nat.cast_pos.mpr mp
  have point (p : ℕ) (h : p∈P N\P m) : w p≤2/(m:ℝ) := by
    obtain ⟨n,o⟩ := Finset.mem_sdiff.mp h
    obtain ⟨prime,_⟩ := (distance_primes (Nat.cast_pos.mpr np)).mp n
    have b : (m:ℝ)<p := lt_of_not_ge fun le => o ((distance_primes dr).mpr ⟨prime,le⟩)
    dsimp [w]; rw [←div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hf p)).1] : 1-f p≤2) (dr.trans b).le).trans
      (div_le_div_of_nonneg_left (by norm_num) dr b.le)
  have card : (P N\P m).card≤N := by
    calc
      _ ≤ (Ioc 0 N).card := Finset.card_le_card (fun p h => by
        have ⟨pp,b⟩ := (distance_primes (Nat.cast_pos.mpr np)).mp (Finset.mem_sdiff.mp h).1
        exact Finset.mem_Ioc.mpr ⟨pp.pos,by exact_mod_cast b⟩)
      _ = _ := by simp
  have total := Finset.sum_le_sum point
  rw [Finset.sum_const,nsmul_eq_mul] at total
  apply total.trans
  rw [←mul_div_assoc,div_le_iff₀ dr]
  have ub : ((P N\P m).card:ℝ) ≤ 8*m := by exact_mod_cast card.trans scale
  linarith

end MR2016
