import Taylor
import Reflect
open Real MeasureTheory Set SplineGap
noncomputable section
namespace CMQR

def coeff (p : List ℚ) (i : Fin p.length) : ℝ := (p.get i : ℚ)
def ev {K : Type*} [DivisionRing K] [CharZero K] (p : List ℚ) (x : K) : K :=
  p.foldr (fun (a : ℚ) (y : K) => (a:K) + x*y) 0

theorem evReal (p : List ℚ) (x : ℝ) : ev p x = peval p x := by
  induction p with
  | nil => rfl
  | cons a p ih => change (a:ℝ) + x*ev p x = _; rw [ih]; rfl

theorem evComplexReal (p : List ℚ) (x : ℝ) : ev p (x:ℂ) = (peval p x:ℂ) := by
  induction p with
  | nil => simp [ev,peval]
  | cons a p ih => change (a:ℂ) + (x:ℂ)*ev p (x:ℂ) = _; rw [ih]; simp [peval]

theorem asPoly (p : List ℚ) (z : ℂ) : polyValue (coeff p) z = ev p z := by
  induction p with
  | nil => simp [polyValue,ev]
  | cons a p ih =>
    change (∑ j : Fin (p.length+1), (coeff (a::p) j:ℂ)*z^j.val) = (a:ℂ)+z*ev p z
    rw [Fin.sum_univ_succ,←ih]
    simp only [Fin.val_zero,pow_zero,mul_one,polyValue,Finset.mul_sum]
    simp only [coeff,List.get_eq_getElem,List.getElem_cons_succ,Fin.val_zero,List.getElem_cons_zero,Fin.val_succ,Complex.ofReal_ratCast,add_right_inj]
    apply Finset.sum_congr rfl; intro j _; rw [pow_succ]; ring

def factorialCoeffs : List ℚ → ℕ → List ℚ
  | [], _ => []
  | a::p,n => a/n.factorial :: factorialCoeffs p (n+1)

private theorem factorialSpec (p : List ℚ) (n : ℕ) (x : ℝ) :
    (∑ j : Fin p.length, coeff p j * x^(n+j.val) / (n+j.val).factorial) =
     x^n * peval (factorialCoeffs p n) x := by
  induction p generalizing n with
  | nil => simp [peval,factorialCoeffs]
  | cons a p ih =>
    change (∑ j : Fin (p.length+1), coeff (a::p) j * x^(n+j.val) / (n+j.val).factorial) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,add_zero,Fin.val_succ,factorialCoeffs,peval,Rat.cast_div,Rat.cast_natCast]
    have e (j : Fin p.length) : n+(j.val+1) = n+1+j.val := by omega
    simp_rw [e]
    change (a:ℝ)*_/_ + (∑ j : Fin p.length, coeff p j * x^(n+1+j.val)/(n+1+j.val).factorial) = _
    rw [ih,pow_succ]; ring

theorem asPower (p : List ℚ) (x : ℝ) :
    powerPoly (coeff p) x = peval (0::factorialCoeffs p 1) x := by
  have h := factorialSpec p 1 x
  simpa only [powerPoly,add_comm 1,peval,Rat.cast_zero,zero_add,pow_one] using h

def addP : List ℚ → List ℚ → List ℚ
  | [],q => q
  | a::p,[] => a::p
  | a::p,b::q => (a+b)::addP p q

def mulP : List ℚ → List ℚ → List ℚ
  | [],_ => []
  | a::p,q => addP (q.map (a*·)) (0::mulP p q)

theorem evAdd {K : Type*} [Field K] [CharZero K] (p q : List ℚ) (x : K) :
    ev (addP p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [addP,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [addP,ev]
    | cons b q =>
      change ((a+b:ℚ):K) + x*ev (addP p q) x = ((a:K)+x*ev p x)+((b:K)+x*ev q x)
      rw [ih,Rat.cast_add]; ring

theorem evScale {K : Type*} [Field K] [CharZero K] (a : ℚ) (p : List ℚ) (x : K) :
    ev (p.map (a*·)) x = (a:K)*ev p x := by
  induction p with
  | nil => simp [ev]
  | cons b p ih =>
    change ((a*b:ℚ):K)+x*ev (p.map (a*·)) x = (a:K)*((b:K)+x*ev p x)
    rw [ih,Rat.cast_mul]; ring

theorem evMul {K : Type*} [Field K] [CharZero K] (p q : List ℚ) (x : K) :
    ev (mulP p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mulP,ev]
  | cons a p ih =>
    rw [mulP,evAdd,evScale]
    change _ + (((0:ℚ):K)+x*ev (mulP p q) x) = ((a:K)+x*ev p x)*ev q x
    rw [ih,Rat.cast_zero]; ring

def compP : List ℚ → List ℚ → List ℚ
  | [],_ => []
  | a::p,q => addP [a] (mulP q (compP p q))

theorem evComp {K : Type*} [Field K] [CharZero K] (p q : List ℚ) (x : K) :
    ev (compP p q) x = ev p (ev q x) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [compP,evAdd,evMul,ih]
    change ((a:K)+x*0)+_ = (a:K)+ev q x*ev p (ev q x); rw [mul_zero,add_zero]
end CMQR
