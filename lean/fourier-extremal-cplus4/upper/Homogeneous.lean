import ChebData
open Real Polynomial MeasureTheory Set
noncomputable section
namespace SplineGap

def zHom (a b : List ℤ) : ℕ → List ℤ → List ℤ
  | 0,p => [p.head?.getD 0]
  | _+1,[] => []
  | n+1,c::p => zadd (zmulC c (zpwr b (n+1))) (zmul a (zHom a b n p))

theorem homSpec (a b p : List ℤ) (d : ℕ) (x : ℝ) (h : p.length≤d+1) (hb : zval b x ≠ 0) :
    zval (zHom a b d p) x = zval p (zval a x / zval b x) * zval b x ^ d := by
  induction d generalizing p with
  | zero =>
    cases p with
    | nil => simp [zHom,zval]
    | cons c p =>
      obtain rfl : p=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
      simp [zHom,zval]
  | succ n ih =>
    cases p with
    | nil => simp [zHom,zval]
    | cons c p =>
      rw [zHom,zaddSpec,zmulCSpec,zpwrSpec,zmulSpec,ih p (by simpa using h),zval,pow_succ]
      field_simp

def zequal (p q : List ℤ) := (zadd p (zmulC (-1) q)).all (· == 0)
theorem zequalSpec {p q : List ℤ} (h : zequal p q = true) (x : ℝ) : zval p x = zval q x := by
  have aux (l : List ℤ) (hl : l.all (· == 0) = true) : zval l x = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih => simp at hl; simp [zval,hl.1,ih (by simpa using hl.2)]
  have he := aux _ h
  rw [zaddSpec,zmulCSpec] at he
  norm_num at he
  linarith

def bottomZ : List ℤ := [1,0,1]
def topZ (neg : Bool) : List ℤ := if neg then [-1,0,1] else [1,0,-1]
def coord (neg : Bool) (u : ℝ) := if neg then -rationalNode u else rationalNode u
theorem nodeRatio (neg : Bool) (u : ℝ) : coord neg u = zval (topZ neg) u / zval bottomZ u := by
  cases neg <;> simp [coord,rationalNode,topZ,bottomZ,zval] <;> ring
def fraction (neg : Bool) (u : ℝ) := massPolynomial.eval (coord neg u) * (2/(1+u^2))

theorem numeratorSpec (q num den : List ℤ) (neg : Bool)
    (hq : zequal q (zmul pInt kInt) = true) (hlen : q.length ≤ 164)
    (hn : zequal num (zmulC 2 (zHom (topZ neg) bottomZ 163 q)) = true)
    (hd : zequal den (zpwr bottomZ 164) = true) (u : ℝ) :
    fraction neg u = zval num u / ((6227020800 * 10^15) * zval den u) := by
  have hb : zval bottomZ u = 1+u^2 := by simp [bottomZ,zval]; ring
  have hpos : 0 < 1+u^2 := by positivity
  have e := zequalSpec hn u
  rw [zmulCSpec,homSpec _ _ _ _ _ hlen (hb ▸ hpos.ne'),← nodeRatio,zequalSpec hq,
    zmulSpec,pIntSpec,kIntSpec,hb] at e
  rw [fraction,massPolynomial,eval_mul,e,zequalSpec hd,zpwrSpec,hb]
  push_cast
  field_simp
end SplineGap
