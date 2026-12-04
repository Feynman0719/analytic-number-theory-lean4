import Reflect
open MeasureTheory Set
namespace SplineGap
def zval : List ℤ → ℝ → ℝ
  | [],_ => 0
  | a::p,x => (a:ℝ)+x*zval p x
theorem zval_eq (p : List ℤ) (x : ℝ) :
    zval p x = peval (p.map (fun i : ℤ => (i:ℚ))) x := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [zval,peval,ih]
def zadd : List ℤ → List ℤ → List ℤ
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::zadd p q
def zmulC (k : ℤ) (p : List ℤ) := p.map (k*·)
theorem zaddSpec (p q : List ℤ) (x : ℝ) :
    zval (zadd p q) x = zval p x + zval q x := by
  induction p generalizing q with
  | nil => simp [zadd,zval]
  | cons a p ih =>
    cases q with
    | nil => simp [zadd,zval]
    | cons b q => simp [zadd,zval,ih]; ring
theorem zmulCSpec (p : List ℤ) (k : ℤ) (x : ℝ) :
    zval (zmulC k p) x = (k:ℝ)*zval p x := by
  induction p with
  | nil => simp [zmulC,zval]
  | cons a p ih => simp only [zmulC,List.map_cons,zval,Int.cast_mul] at ih ⊢; rw [ih]; ring
def zmul : List ℤ → List ℤ → List ℤ
  | [],_ => []
  | a::p,q => zadd (zmulC a q) (0::zmul p q)
theorem zmulSpec (p q : List ℤ) (x : ℝ) :
    zval (zmul p q) x = zval p x * zval q x := by
  induction p with
  | nil => simp [zmul,zval]
  | cons a p ih => simp [zmul,zaddSpec,zmulCSpec,zval,ih]; ring
def zcomp (q : List ℤ) : List ℤ → List ℤ
  | [] => []
  | a::p => zadd [a] (zmul q (zcomp q p))
theorem zcompSpec (p q : List ℤ) (x : ℝ) : zval (zcomp q p) x = zval p (zval q x) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [zcomp,zval,zaddSpec,zmulSpec,ih]
def zpwr (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n+1 => zmul p (zpwr p n)
theorem zpwrSpec (p : List ℤ) (n : ℕ) (x : ℝ) : zval (zpwr p n) x = (zval p x)^n := by
  induction n with
  | zero => simp [zpwr,zval]
  | succ n ih => rw [zpwr,zmulSpec,ih,pow_succ,mul_comm]
def zabsSum (p : List ℤ) := (p.map Int.natAbs).sum
theorem zvalBound (p : List ℤ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |zval p x| ≤ (zabsSum p : ℝ) := by
  induction p with
  | nil => simp [zabsSum,zval]
  | cons a p ih =>
    simp only [zabsSum,List.map_cons,List.sum_cons,Nat.cast_add,zval,Nat.cast_natAbs,Int.cast_abs]
    apply (abs_add_le _ _).trans
    apply add_le_add_right
    rw [abs_mul,abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_left ih hx).trans ((mul_le_mul_of_nonneg_right hx' (Nat.cast_nonneg _)).trans_eq (one_mul _))
def zscaleVar (N : ℕ) (d : ℕ) : List ℤ → List ℤ
  | [] => []
  | a::p => a*(N:ℤ)^d :: zscaleVar N (d-1) p
termination_by p => p.length
theorem zscaleSpec (p : List ℤ) (N d : ℕ) (hn : 0 < N) (hd : p.length ≤ d+1) (x : ℝ) :
    zval (zscaleVar N d p) x = (N:ℝ)^d * zval p (x/N) := by
  induction p generalizing d with
  | nil => simp [zscaleVar,zval]
  | cons a p ih =>
    cases d with
    | zero =>
      obtain rfl : p=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hd; omega)
      simp [zscaleVar,zval]
    | succ d =>
      rw [zscaleVar,zval,zval]
      simp only [Nat.add_one_sub_one,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
      rw [ih d (by simpa using hd),pow_succ]
      field_simp
end SplineGap
