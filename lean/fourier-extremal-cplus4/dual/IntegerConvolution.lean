import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic
open Polynomial Finset
namespace SplineGap.Dual
private theorem zeroDigits {B : ℤ} (hB : 0<B) (p : ℤ[X])
    (small : ∀ i,(p.coeff i).natAbs<B.natAbs) (he : p.eval B=0) : p=0 := by
  suffices ∀ d : ℕ, ∀ q : ℤ[X], q.natDegree≤d → (∀ i,(q.coeff i).natAbs<B.natAbs) →
      q.eval B=0 → q=0 from this p.natDegree p le_rfl small he
  intro d
  induction d with
  | zero =>
    intro q h _ hq
    have eq := eq_C_of_natDegree_eq_zero (by omega : q.natDegree=0)
    rw [eq,eval_C] at hq
    rw [eq,hq,C_0]
  | succ d ih =>
    intro q hd hs hh
    have e := congrArg (Polynomial.eval B) (X_mul_divX_add q)
    simp only [eval_add,eval_mul,eval_X,eval_C,hh] at e
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (show B ∣ q.coeff 0 from ⟨-q.divX.eval B,by linarith⟩) (hs 0)
    rw [hz,add_zero] at e
    have hq := (mul_eq_zero.mp e).resolve_left hB.ne'
    have d' : q.divX.natDegree≤d := by rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    have zero := ih q.divX d' (fun i => by rw [coeff_divX]; exact hs _) hq
    rw [←X_mul_divX_add q,zero,hz]; simp

theorem packedProduct {B : ℤ} (hB : 0<B) (p q c : ℤ[X])
    (he : p.eval B*q.eval B=c.eval B)
    (small : ∀ i, ((p*q).coeff i-c.coeff i).natAbs<B.natAbs) : p*q=c := by
  apply sub_eq_zero.mp
  apply zeroDigits hB
  · simpa only [coeff_sub] using small
  · simp only [eval_sub,eval_mul,he,sub_self]
end SplineGap.Dual
