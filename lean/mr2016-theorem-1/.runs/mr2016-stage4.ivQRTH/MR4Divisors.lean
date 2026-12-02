import MR3SectionThree
import RamareMean

noncomputable section
set_option autoImplicit false
open Finset Set
namespace MR2016

private lemma inv_square_tail (S : Finset ℕ) {X : ℝ} (hx : 0<X)
    (hs : ∀ n ∈ S, X≤(n:ℝ)) :
    ∑ n ∈ S, 1/(n:ℝ)^2 ≤ 2/X := by
  let m := ⌈X⌉₊
  let N := max m (S.sup id)+1
  have hm : 0 < m := Nat.ceil_pos.mpr hx
  have r : m≤N := by dsimp [N]; omega
  have sub : S ⊆ Finset.Ico m N := by
    intro n hn
    exact Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr (hs n hn),by
      have : n≤S.sup id := Finset.le_sup (f := id) hn
      dsimp [N]; omega⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
  let w := fun n : ℕ => 2/(n:ℝ)
  calc
    _ ≤ ∑ n ∈ Finset.Ico m N, (w n-w (n+1)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have np : 0<n := hm.trans_le (Finset.mem_Ico.mp hn).1
      have pr : 0<(n:ℝ) := Nat.cast_pos.mpr np
      have one : 1≤(n:ℝ) := by exact_mod_cast np
      dsimp [w]; push_cast; field_simp; nlinarith
    _ = w m-w N := by rw [Finset.sum_Ico_eq_sub _ r,Finset.sum_range_sub',Finset.sum_range_sub']; ring
    _ ≤ 2/X := by
      dsimp [w]; have b := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) hx (Nat.le_ceil X)
      linarith [show 0≤2/(N:ℝ) by positivity]

/-- Summing the divisibility weight over a moving finite cutoff produces one Euler factor per prime. -/
theorem block_divisor_tail (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (S : Finset ℕ)
    (X : ℝ) (hx : 0<X) (hs : ∀ n ∈ S, X≤(n:ℝ)) :
    ∑ n ∈ S, (9:ℝ)^(blockDivisors P n).card/(n:ℝ)^2 ≤
      (2/X)*∏ p ∈ P,(1+8/(p:ℝ)) := by
  classical
  induction P using Finset.induction_on generalizing S X with
  | empty => simpa [blockDivisors] using inv_square_tail S hx hs
  | @insert p P fresh ih =>
    have pp := hp p (Finset.mem_insert_self ..)
    have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
    have hP : ∀ q ∈ P, q.Prime := fun q h => hp q (Finset.mem_insert_of_mem h)
    let w := fun n : ℕ => (9:ℝ)^(blockDivisors P n).card/(n:ℝ)^2
    let D := S.filter fun n => p∣n
    let U := D.image fun n => n/p
    have b := ih hP S X hx hs
    have divs (n : ℕ) (h : n∈D) : n/p*p=n := Nat.div_mul_cancel (Finset.mem_filter.mp h).2
    have u := ih hP U (X/p) (div_pos hx p0) (by
      intro m hm; obtain ⟨n,hd,rfl⟩ := Finset.mem_image.mp hm
      rw [div_le_iff₀ p0,←Nat.cast_mul,divs n hd]; exact hs n (Finset.mem_filter.mp hd).1)
    have e (n : ℕ) (hn : n∈D) : w n = w (n/p)/(p:ℝ)^2 := by
      have seteq : blockDivisors P n = blockDivisors P (n/p) := by
        ext q; simp only [blockDivisors,Finset.mem_filter]
        constructor
        · rintro ⟨hq,hdiv⟩
          rw [←divs n hn] at hdiv
          exact ⟨hq,((hP q hq).dvd_mul.mp hdiv).resolve_right (fun h => fresh ((Nat.prime_dvd_prime_iff_eq (hP q hq) pp).mp h ▸ hq))⟩
        · rintro ⟨hq,hdiv⟩; exact ⟨hq,(divs n hn) ▸ (dvd_mul_of_dvd_left hdiv p)⟩
      dsimp [w]; rw [seteq,div_div,←mul_pow,←Nat.cast_mul,divs n hn]
    have du : (∑ n ∈ D, w n)=(∑ m ∈ U,w m)/(p:ℝ)^2 := by
      rw [Finset.sum_congr rfl e,←Finset.sum_div]
      unfold U
      rw [Finset.sum_image (fun n hn m hm eq => by rw [←divs n hn,←divs m hm,eq])]
    have one (n : ℕ) : (9:ℝ)^(blockDivisors (insert p P) n).card/(n:ℝ)^2 =
        w n + if p∣n then 8*w n else 0 := by
      by_cases hd : p∣n
      · have hh : p∉blockDivisors P n := fun h => fresh (Finset.mem_filter.mp h).1
        simp only [blockDivisors,Finset.filter_insert,hd,ite_true] at *
        rw [Finset.card_insert_of_notMem hh,pow_succ]; dsimp [w,blockDivisors]; ring
      · simp [w,blockDivisors,Finset.filter_insert,hd]
    simp_rw [one]; rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.mul_sum]
    change (∑ n ∈ S,w n)+8*(∑ n ∈ D,w n)≤_
    rw [du,Finset.prod_insert fresh]
    apply (add_le_add b (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right u (sq_nonneg _)) (by norm_num : (0:ℝ)≤8))).trans_eq
    field_simp

theorem dyadic_divisor_tail {Y X : ℝ} (hy : 1≤Y) (hx : 0<X) (P S : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ Y≤(p:ℝ) ∧ (p:ℝ)≤2*Y) (hs : ∀ n ∈ S, X≤(n:ℝ)) :
    ∑ n ∈ S, (9:ℝ)^(blockDivisors P n).card/(n:ℝ)^2 ≤ (2/X)*Real.exp 16 := by
  apply (block_divisor_tail P (fun p h => (hp p h).1) S X hx hs).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Real.prod_one_add_le_exp_sum P (fun p => by positivity : ∀ p : ℕ, 0≤8/(p:ℝ))).trans
  apply Real.exp_le_exp.mpr
  have sub : P ⊆ Finset.Ioc 0 ⌊2*Y⌋₊ := fun p h => Finset.mem_Ioc.mpr ⟨(hp p h).1.pos,Nat.le_floor (hp p h).2.2⟩
  have card : (P.card:ℝ) ≤ 2*Y :=
    (by exact_mod_cast ((Finset.card_le_card sub).trans_eq (by simp) : P.card≤⌊2*Y⌋₊) : (P.card:ℝ)≤(⌊2*Y⌋₊:ℝ)).trans (Nat.floor_le (by linarith))
  have yp : 0<Y := by linarith
  calc
    _ ≤ ∑ _p ∈ P, 8/Y := Finset.sum_le_sum fun p h => div_le_div_of_nonneg_left (by norm_num) yp (hp p h).2.1
    _ = (P.card:ℝ)*(8/Y) := by simp
    _ ≤ (2*Y)*(8/Y) := mul_le_mul_of_nonneg_right card (by positivity)
    _ = 16 := by field_simp; norm_num

end MR2016
