import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
noncomputable section
namespace RMap
abbrev G := ℚ × ℚ
namespace G
def val (z : G) : ℂ := ⟨z.1,z.2⟩
def add (a b : G) : G := (a.1+b.1,a.2+b.2)
def sub (a b : G) : G := (a.1-b.1,a.2-b.2)
def mul (a b : G) : G := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def scale (a : ℚ) (z : G) : G := (a*z.1,a*z.2)
def size (z : G) := |z.1| + |z.2|
@[simp] lemma val_add (a b) : val (add a b) = val a + val b := by apply Complex.ext <;> simp [val,add]
@[simp] lemma val_sub (a b) : val (sub a b) = val a - val b := by apply Complex.ext <;> simp [val,sub]
@[simp] lemma val_mul (a b) : val (mul a b) = val a * val b := by apply Complex.ext <;> simp [val,mul,Complex.mul_re,Complex.mul_im]
@[simp] lemma val_scale (a z) : val (scale a z) = (a:ℂ) * val z := by apply Complex.ext <;> simp [val,scale,Complex.mul_re,Complex.mul_im]
lemma norm_le_size (a : G) : ‖val a‖ ≤ (size a : ℝ) := by
  simpa [size,val] using Complex.norm_le_abs_re_add_abs_im (val a)
def term (z : G) : ℕ → G
| 0 => (1,0)
| n+1 => scale (1/(n+1:ℚ)) (mul (term z n) z)
def poly (z : G) : ℕ → G
| 0 => (0,0)
| n+1 => add (poly z n) (term z n)
lemma term_eq (z n) : val (term z n) = val z ^ n / (n.factorial:ℂ) := by
  induction n with
  | zero => simp [term,val,Complex.ext_iff]
  | succ n ih =>
    simp only [term,val_scale,val_mul,ih,Nat.factorial_succ,pow_succ]
    push_cast
    simp [div_eq_mul_inv, mul_inv_rev]; ring
lemma poly_eq (z n) : val (poly z n) = ∑ j ∈ Finset.range n, val z^j / (j.factorial:ℂ) := by
  induction n with
  | zero => simp [poly,val,Complex.ext_iff]
  | succ n ih => simp [poly,ih,term_eq,Finset.sum_range_succ]
end G
end RMap
