import Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Set Real Finset
noncomputable section
namespace SplineGap

def cellCoeff : ℕ → ℤ → ℕ → ℚ
  | 0,k,i => if k=0 ∧ i=0 then 1 else 0
  | n+1,k,0 => ∑ i ∈ range (n+1), cellCoeff n (k-1) i / (i+1)
  | n+1,k,i+1 => (cellCoeff n k i - cellCoeff n (k-1) i) / (i+1)

def val (n : ℕ) (a : ℕ → ℚ) (x : ℝ) : ℝ := ∑ i ∈ range (n+1), (a i:ℝ)*x^i
def prim (n : ℕ) (a : ℕ → ℚ) (x : ℝ) : ℝ := ∑ i ∈ range (n+1), (a i:ℝ)*x^(i+1)/(i+1)

theorem integrateVal (n : ℕ) (a : ℕ → ℚ) (u v : ℝ) :
    ∫ t in u..v, val n a t = prim n a v - prim n a u := by
  unfold val prim
  rw [intervalIntegral.integral_finsetSum (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul,integral_pow]
  ring

theorem nextVal (n : ℕ) (k : ℤ) (x : ℝ) :
    val (n+1) (cellCoeff (n+1) k) x = prim n (cellCoeff n (k-1)) 1 -
      prim n (cellCoeff n (k-1)) x + prim n (cellCoeff n k) x := by
  unfold val prim
  rw [Finset.sum_range_succ']
  simp only [cellCoeff,Rat.cast_sum,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_natCast,
    Rat.cast_one,pow_zero,mul_one,one_pow]
  rw [add_comm (∑ _ ∈ _, _),sub_add_eq_add_sub,add_sub_assoc]
  congr 1
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem shiftCellInt (n : ℕ) (k : ℤ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1)
    (h : ∀ v : ℝ, 0<v → v<1 → spline n ((k:ℝ)+v-(n+1)/2) = val n (cellCoeff n k) v) :
    ∫ t in (k:ℝ)+a-(n+1)/2..(k:ℝ)+b-(n+1)/2, spline n t =
      prim n (cellCoeff n k) b - prim n (cellCoeff n k) a := by
  rw [←integrateVal]
  have h' := intervalIntegral.integral_comp_add_right (a := a) (b := b) (spline n) ((k:ℝ)-(n+1)/2)
  rw [show (k:ℝ)+a-(n+1)/2 = a+((k:ℝ)-(n+1)/2) by ring,
      show (k:ℝ)+b-(n+1)/2 = b+((k:ℝ)-(n+1)/2) by ring,←h']
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro x hx
  dsimp only
  rw [show x+((k:ℝ)-(n+1)/2) = (k:ℝ)+x-(n+1)/2 by ring]
  exact h x (lt_of_le_of_lt ha hx.1) (lt_of_lt_of_le hx.2 hb)

theorem splineCell (n : ℕ) (k : ℤ) (v : ℝ) (hv : 0<v) (hv' : v<1) :
    spline n ((k:ℝ)+v-(n+1)/2) = val n (cellCoeff n k) v := by
  induction n generalizing k v with
  | zero =>
    by_cases hk : k=0
    · subst k
      have ht : (0:ℝ)+v-(0+1)/2 ∈ Icc (-(1/2)) (1/2:ℝ) := ⟨by linarith,by linarith⟩
      change box ((0:ℝ)+v-(0+1)/2) = _
      rw [box,indicator_of_mem ht]
      norm_num [val,cellCoeff,Finset.sum_range_succ]
    · have ht : (k:ℝ)+v-(0+1)/2 ∉ Icc (-(1/2)) (1/2:ℝ) := by
        rintro ⟨h₁,h₂⟩
        rcases (show k ≤ -1 ∨ 1 ≤ k by omega) with h | h
        · have : (k:ℝ) ≤ -1 := by exact_mod_cast h
          linarith
        · have : (1:ℝ) ≤ k := by exact_mod_cast h
          linarith
      change box ((k:ℝ)+v-(0+1)/2) = _
      rw [box,indicator_of_notMem ht]
      norm_num [val,cellCoeff,hk,Finset.sum_range_succ]
  | succ n ih =>
    rw [splineWindow,nextVal]
    let a := ((k:ℝ)-1)+v-(n+1)/2
    let b := (k:ℝ)-(n+1)/2
    let c := (k:ℝ)+v-(n+1)/2
    have h₁ := shiftCellInt n (k-1) hv.le hv'.le le_rfl (ih (k-1))
    have h₂ := shiftCellInt n k (a := 0) le_rfl hv.le hv'.le (ih k)
    simp only [Int.cast_sub,Int.cast_one,sub_add_cancel] at h₁
    change (∫ t in a..b, spline n t) = _ at h₁
    simp only [add_zero] at h₂
    change (∫ t in b..c, spline n t) = _ at h₂
    have he := intervalIntegral.integral_add_adjacent_intervals (a := a) (b := b) (c := c)
      (splineIntegrable n).intervalIntegrable (splineIntegrable n).intervalIntegrable
    rw [h₁,h₂] at he
    have hlo : (k:ℝ)+v-((n+1:ℕ)+1:ℝ)/2-1/2 = a := by dsimp [a]; push_cast; ring
    have hhi : (k:ℝ)+v-((n+1:ℕ)+1:ℝ)/2+1/2 = c := by dsimp [c]; push_cast; ring
    rw [hlo,hhi,←he]
    simp [prim]
end SplineGap
