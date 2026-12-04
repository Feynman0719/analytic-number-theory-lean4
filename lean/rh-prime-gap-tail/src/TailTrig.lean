import TailPoly
import TailPacked
open W8Bernstein
namespace PrimeTail
noncomputable section

theorem sum_add (p q : List ℤ) (t : ℝ) (n : ℕ) :
    trigSum (add p q) t n = trigSum p t n + trigSum q t n := by
  induction p generalizing q n with
  | nil => simp [add,trigSum]
  | cons a p ih =>
    cases q with
    | nil => simp [add,trigSum]
    | cons b q => simp only [add,trigSum,Int.cast_add,ih]; ring

theorem sum_scale (a : ℤ) (p : List ℤ) (t : ℝ) (n : ℕ) :
    trigSum (scale a p) t n = a*trigSum p t n := by
  induction p generalizing n with
  | nil => simp [scale,trigSum]
  | cons c cs ih =>
    change ((a*c:ℤ):ℝ)*Real.cos (n*t)+trigSum (scale a cs) t (n+1) = _
    rw [ih]
    simp only [Int.cast_mul,trigSum]; ring

theorem eval_one (cs : List ℤ) : eval cs 1 = (Packed.val 1 cs : ℤ) := by
  induction cs with
  | nil => simp [eval,Packed.val]
  | cons a cs ih => simp [eval,Packed.val,ih]

theorem spectral_nonneg (c p : List ℤ) (he : trigPoly c = p)
    (hl : ∀ x : ℝ, -1 ≤ x → x < 1 → 0 ≤ eval p x) (hu : 0 ≤ Packed.val 1 p)
    (t : ℝ) : 0 ≤ trigSum c t 0 := by
  rw [← trigPoly_eval,he]
  rcases (Real.cos_le_one t).lt_or_eq with h|h
  · exact hl _ (Real.neg_one_le_cos t) h
  · rw [h,eval_one]
    exact_mod_cast hu

def primalTrig : List ℤ := match Data.primal with
  | [] => []
  | c::cs => c :: scale 2 cs

end
end PrimeTail
