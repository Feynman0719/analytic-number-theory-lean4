import Stair
import ZPoly
open Real SplineGap ComplexConjugate
noncomputable section
namespace CMQR
def evalZC : List ℤ → ℂ → ℂ
  | [], _ => 0
  | a::p,z => a+z*evalZC p z

def ab : List ℤ → List ℤ × List ℤ
  | [] => ([],[])
  | d::p => let (A,B) := ab p
            (zadd [d] (zmulC (-1) B),zadd A (zmul [2,-4] B))

theorem abValue (p : List ℤ) {z : ℂ} {u : ℝ} (unit : ‖z‖=1) (re : z.re=1-2*u) :
    evalZC p z = (zval (ab p).1 u:ℂ) + z*(zval (ab p).2 u:ℂ) := by
  have sq : z*z = (2*(1-2*(u:ℂ)))*z-1 := by
    have nc : z*conj z = 1 := by rw [Complex.mul_conj,←Complex.sq_norm,unit]; norm_num
    have e := Complex.add_conj z
    rw [re] at e; push_cast at e
    linear_combination z*e-nc
  induction p with
  | nil => simp [ab,zval,evalZC]
  | cons d p ih =>
    simp only [evalZC,ab,zaddSpec,zmulCSpec,zmulSpec,ih]
    simp only [zval,Int.cast_neg,Int.cast_one,Int.cast_ofNat,mul_zero,add_zero]
    push_cast
    linear_combination (zval (ab p).2 u : ℂ)*sq

def normPoly (A B : List ℤ) : List ℤ :=
  zadd (zadd (zmul A A) (zmul B B)) (zmul [2,-4] (zmul A B))

theorem normPolyValue (p : List ℤ) {z : ℂ} {u : ℝ} (unit : ‖z‖=1) (re : z.re=1-2*u) :
    ‖evalZC p z‖^2 = zval (normPoly (ab p).1 (ab p).2) u := by
  rw [abValue p unit re,Complex.sq_norm]
  have us : z.re^2+z.im^2=1 := by
    have h := Complex.sq_norm z; rw [unit] at h
    simp only [Complex.normSq_apply,pow_two] at h ⊢; linarith
  simp only [normPoly,zaddSpec,zmulSpec,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,zero_add]
  simp only [zval,Int.cast_ofNat,Int.cast_neg,mul_zero,add_zero]
  linear_combination (zval (ab p).2 u)^2*us + 2*zval (ab p).1 u*zval (ab p).2 u*re

def gap (A B : List ℤ) : List ℤ :=
  let K : ℤ := (1680*40840709)^2
  let H := [1680,280,126,75]
  zadd (zmulC ((122861*100000:ℤ)^2)
    (zadd [K] (zmulC (4*2400000000^2) (0::zmul H H)))) (zmulC (-4*K) (normPoly A B))

def delta : ℝ := 13/2400
def osc (x : ℝ) := Complex.exp (-2*(π:ℂ)*delta*x*Complex.I)

theorem gridMajorant (p : List ℤ) (positive : ∀ u, 0≤u → u≤1 → 0≤zval (gap (ab p).1 (ab p).2) u)
    (x : ℝ) : 4*‖evalZC p (osc x)‖^2 ≤ (122861*100000:ℝ)^2 * (1+4*x^2) := by
  let t := π*delta*x
  let u := sin t^2
  have hu : 0≤u := sq_nonneg _
  have hu' : u≤1 := by dsimp [u]; nlinarith [sin_sq_add_cos_sq t,sq_nonneg (cos t)]
  have ph : osc x = Complex.exp ((-2*t:ℝ)*Complex.I) := by unfold osc t; push_cast; ring_nf
  have un : ‖osc x‖=1 := by rw [ph,Complex.norm_exp_ofReal_mul_I]
  have re : (osc x).re=1-2*u := by rw [ph,Complex.exp_ofReal_mul_I_re]; dsimp [u]; rw [show -2*t=-(2*t) by ring,cos_neg,cos_two_mul]; nlinarith [sin_sq_add_cos_sq t]
  rw [normPolyValue _ un re]
  have cert := positive u hu hu'
  simp only [gap,zaddSpec,zmulCSpec,zmulSpec,zval,Int.cast_zero,Int.cast_ofNat,Int.cast_mul,Int.cast_pow,Int.cast_neg,mul_zero,add_zero] at cert
  have squeeze := chordBound t
  change u*chord u^2 ≤ t^2 at squeeze
  have d : π*delta ≤ (40840709:ℝ)/2400000000 := by unfold delta; linarith [Real.pi_lt_d6]
  have d0 : 0≤π*delta := mul_nonneg pi_pos.le (by norm_num [delta])
  have hh := mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith : -((40840709:ℝ)/2400000000) ≤ π*delta) d) (sq_nonneg x)
  dsimp [t,chord] at squeeze; rw [mul_pow] at squeeze
  nlinarith only [cert,squeeze,hh]
end CMQR
