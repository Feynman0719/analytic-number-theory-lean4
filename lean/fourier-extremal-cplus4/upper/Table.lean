import Cells
open Finset
namespace SplineGap

theorem cellOutside (n : ℕ) (k : ℤ) (h : k<0 ∨ (n:ℤ)<k) (i : ℕ) : cellCoeff n k i = 0 := by
  induction n generalizing k i with
  | zero =>
    have hk : k ≠ 0 := by push_cast at h; omega
    simp [cellCoeff,hk]
  | succ n ih =>
    have ha : k-1<0 ∨ (n:ℤ)<k-1 := by omega
    have hb : k<0 ∨ (n:ℤ)<k := by omega
    cases i with
    | zero => simp [cellCoeff,ih (k-1) ha]
    | succ j => simp [cellCoeff,ih (k-1) ha,ih k hb]

def fromTable (rows : List (List ℚ)) (k : ℤ) (i : ℕ) : ℚ :=
  if k<0 then 0 else ((rows[k.toNat]?.getD [])[i]?).getD 0

def validRow (n : ℕ) (rows next : List (List ℚ)) (k i : ℕ) : Bool :=
  let t := fromTable rows
  let v := if i=0 then ∑ j ∈ range (n+1), t ((k:ℤ)-1) j / (j+1)
      else (t k (i-1)-t ((k:ℤ)-1) (i-1)) / i
  decide (fromTable next k i = v)

theorem tableStep (n : ℕ) (rows next : List (List ℚ))
    (h : ∀ k : ℤ, ∀ i ≤ n, fromTable rows k i = cellCoeff n k i)
    (hlen : next.length = n+2)
    (checks : (List.range (n+2)).all (fun k => (List.range (n+2)).all (validRow n rows next k)) = true)
    (k : ℤ) (i : ℕ) (hi : i ≤ n+1) : fromTable next k i = cellCoeff (n+1) k i := by
  by_cases hk : k<0
  · rw [cellOutside _ _ (Or.inl hk),fromTable,ite_eq_left hk]
  by_cases hk' : (n+1:ℕ)<k
  · rw [cellOutside _ _ (Or.inr hk'),fromTable]
    simp [hk,List.getElem?_eq_none (show next.length ≤ k.toNat by omega)]
  have hm := List.all_eq_true.mp checks k.toNat (List.mem_range.mpr (by omega))
  have hv := List.all_eq_true.mp hm i (List.mem_range.mpr (by omega))
  have he := of_decide_eq_true hv
  have ek : (k.toNat:ℤ)=k := Int.toNat_of_nonneg (by omega)
  cases i with
  | zero =>
    simp only [↓reduceIte,ek] at he
    rw [he,cellCoeff]
    apply Finset.sum_congr rfl
    intro j hj
    rw [h _ j (by have := mem_range.mp hj; omega)]
  | succ j =>
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_one_sub_one,ek] at he
    rw [he,cellCoeff,h _ j (by omega),h _ j (by omega)]
    push_cast
    rfl
end SplineGap
