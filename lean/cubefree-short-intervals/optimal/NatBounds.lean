import Mathlib
namespace Cubefree.Compact
def unit : ℕ := 1000000
def ceilQ (a b : ℕ) := a/b+1
def root (a d : ℕ) := Nat.nthRoot.go (d-2) a 20 (2^(a.log2/d+1))
def p₂ (U z : ℕ) := root (10000*unit^3*U^2/(4995*25^3*z^2)) 3+1
def p₃ (p U z : ℕ) := root (32*2500*15*unit^5*U/(25^5*16*(5000*z-329*p))) 5+1
def baseScore (p L U z : ℕ) :=
  let b := ceilQ unit L
  let pair := b+ceilQ (400*unit*U^3) (3333*z^3)
  let a := p₂ U z
  let two := if 10000*U^2*unit^3≤4995*(25*a)^3*z^2 then min pair (b+a) else pair
  let v := p₃ p U z
  if 32*2500*15*U*unit^5≤(25*v)^5*16*(5000*z-329*p) then min two (2*b+v) else two

def widths : List ℕ := [10,12,20,30,40,45,50,60,70,80,90,100,120,140,160,200,300,500,900]
def rGap (p U z : ℕ) := root ((16*(5000*z-329*p)*z^5-1)/(2500*15*U)) 5/2
def dGap (p z : ℕ) := root (350*p^3*z^11) 3+1
def invCost (L r d : ℕ) :=
  let v := 2*(r+1)
  min (ceilQ (unit*2*d*677) (10000*L)) (ceilQ (unit*2*d*(v+6)) (6*v^4*L))
def den (p z : ℕ) := (625*z-4056*p)*z^5
def five (B v : ℕ) := B^7+28*B^5-7*(B-v)*v^6
def one (B r : ℕ) := B^3+12*B-4*r*(r+1)*(3*B-2*(2*r+1))
def trial (p L z r d : ℕ) (inv current w : ℕ) :=
  let B := w*z/100
  if 2*r<B then min current (2*ceilQ unit L+ceilQ (2*z*unit) (25*B)+inv+
    ceilQ (unit*(B-2*r)^2) (2*B*L)+ceilQ (150*unit*(five B (2*r)+7*d*one B r)) (84*B*den p z)) else current
def score (p L U z : ℕ) :=
  let base := baseScore p L U z
  if 8*p≤z then
    let r := rGap p U z
    let d := dGap p z
    let iv := invCost L r d
    if iv<base ∧ (2*r)^5*(2500*15)*U<16*(5000*z-329*p)*z^5 ∧ 350*p^3*z^11≤d^3 then
      widths.foldl (trial p L z r d iv) base else base
  else base

def charge (p L U z : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => score p L U z + charge p L U (z+z/25) j
def terminal (z : ℕ) : ℕ → ℕ
  | 0 => z
  | j+1 => terminal (z+z/25) j
theorem ceilQ_bound (a : ℕ) {b : ℕ} (h : 0<b) : a≤ceilQ a b*b := by
  unfold ceilQ
  have H := Nat.mod_lt a h
  have E := Nat.mod_add_div a b
  rw [Nat.mul_comm b] at E
  rw [Nat.add_mul]
  omega
end Cubefree.Compact
