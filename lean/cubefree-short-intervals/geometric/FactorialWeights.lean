import Mathlib
open Nat hiding log
open Finset Real
open ArithmeticFunction hiding log id
namespace Cubefree

private noncomputable def F (n : ℕ) : ℝ := Real.log n.factorial

private theorem expansion (N n : ℕ) (hn : n≤N) :
    F n = ∑ d ∈ Ioc 0 N, ((n/d:ℕ):ℝ)*Λ d := by
  unfold F
  rw [← Real.sum_log_eq_log_factorial]
  have row (i : ℕ) (hi : i∈Ioc 0 n) : log i = ∑ d ∈ Ioc 0 N, if d∣i then Λ d else 0 := by
    rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
    congr 1
    ext d
    have h := mem_Ioc.mp hi
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hd,_⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd h.1,(Nat.le_of_dvd h.1 hd).trans (h.2.trans hn)⟩,hd⟩
    · exact fun h' => ⟨h'.2,h.1.ne'⟩
  rw [sum_congr rfl row,sum_comm]
  apply sum_congr rfl
  intro d _
  rw [←sum_filter,sum_const,Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul]

private theorem weight_nat (v : ℕ) :
    v/2+v/3+v/5 ≤ v+v/30 := by omega

private theorem weight_high (v : ℕ) (h1 : 1≤v) (h6 : v<6) :
    v/2+v/3+v/5+1 ≤ v+v/30 := by omega

private theorem quotient (n d k : ℕ) :
    n/k/d=n/d/k := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm]

theorem theta_step (n : ℕ) :
    Chebyshev.theta n ≤ Chebyshev.theta (n/6:ℕ) + Real.log n.factorial +
      Real.log (n/30).factorial - Real.log (n/2).factorial - Real.log (n/3).factorial -
      Real.log (n/5).factorial := by
  let S := Ioc 0 n
  let high (d : ℕ) := if d.Prime ∧ n/6<d then Real.log d else 0
  have htheta : Chebyshev.theta n = Chebyshev.theta (n/6:ℕ) + ∑ d ∈ S, high d := by
    unfold Chebyshev.theta
    simp only [Nat.floor_natCast,sum_filter]
    have sub : Ioc 0 (n/6) ⊆ S := fun _ h => mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans (Nat.div_le_self ..)⟩
    let low (d : ℕ) := if d.Prime ∧ d≤n/6 then log d else 0
    have hlow : ∑ d ∈ S, low d = ∑ d ∈ Ioc 0 (n/6), if d.Prime then log d else 0 := by
      rw [← Finset.sum_subset sub (f:=low) (by
        intro d hd he
        have l := (mem_Ioc.mp hd).1
        have h : ¬d≤n/6 := fun h => he (mem_Ioc.mpr ⟨l,h⟩)
        simp [low,h])]
      apply sum_congr rfl
      intro d hd
      simp [low,(mem_Ioc.mp hd).2]
    rw [←hlow,← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    by_cases h : d.Prime <;> by_cases k : d≤n/6 <;> simp [high,low,h,k,show (n/6<d)↔¬d≤n/6 by omega]
  have bound (d : ℕ) (hd : d∈S) :
      high d + ((n/2/d:ℕ):ℝ)*Λ d + ((n/3/d:ℕ):ℝ)*Λ d + ((n/5/d:ℕ):ℝ)*Λ d ≤
      ((n/d:ℕ):ℝ)*Λ d + ((n/30/d:ℕ):ℝ)*Λ d := by
    have pos := (mem_Ioc.mp hd).1
    have le := (mem_Ioc.mp hd).2
    rw [quotient n d 2,quotient n d 3,quotient n d 5,quotient n d 30]
    by_cases h : d.Prime ∧ n/6<d
    · have e := weight_high (n/d) ((Nat.le_div_iff_mul_le pos).mpr (by simpa using le))
        ((Nat.div_lt_iff_lt_mul pos).2 (by have h6 := (Nat.div_lt_iff_lt_mul (by decide : 0<6)).1 h.2; omega))
      have er : ((n/d/2:ℕ):ℝ)+(n/d/3:ℕ)+(n/d/5:ℕ)+1≤(n/d:ℕ)+(n/d/30:ℕ) := by exact_mod_cast e
      have H := mul_le_mul_of_nonneg_right er (ArithmeticFunction.vonMangoldt_nonneg (n:=d))
      dsimp [high]
      rw [ite_eq_left h,← ArithmeticFunction.vonMangoldt_apply_prime h.1]
      linarith only [H]
    · have e := weight_nat (n/d)
      have er : ((n/d/2:ℕ):ℝ)+(n/d/3:ℕ)+(n/d/5:ℕ)≤(n/d:ℕ)+(n/d/30:ℕ) := by exact_mod_cast e
      have H := mul_le_mul_of_nonneg_right er (ArithmeticFunction.vonMangoldt_nonneg (n:=d))
      dsimp [high]
      rw [ite_eq_right h]
      linarith only [H]
  have total := sum_le_sum bound
  simp only [sum_add_distrib] at total
  change _ ≤ _+F n+F (n/30)-F (n/2)-F (n/3)-F (n/5)
  rw [htheta,expansion n n le_rfl,expansion n _ (Nat.div_le_self ..),expansion n _ (Nat.div_le_self ..),
    expansion n _ (Nat.div_le_self ..),expansion n _ (Nat.div_le_self ..)]
  dsimp only [S] at total ⊢
  linarith only [total]
end Cubefree
