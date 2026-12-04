module

public import Init

@[expose] public section

/-! Fixed-point integer certificate. Coefficients are unnormalized period-one-cell
numerators. No real trigonometric identity is assumed or concluded in this module. -/
namespace W10DualFixedPoint

def scale : Int := 10^44
def piDen : Int := 10^20
def piFloor : Int := 314159265358979323846
def err : Int := 10^28

def liftAngle : Nat → Int → Int
  | 0, z => z
  | k+1, z => liftAngle k ((2*z*z)/scale - scale)

/-- Fold a residue in 0,…,N−1 to the stored closed half-period. -/
def foldIndex (n j : Nat) : Nat := min j (n-j)

def fixedSeed (a b : Int) : Int :=
  (scale * (2*b*b-a*a))/(2*b*b)

def fixedCos (n j : Nat) : Int :=
  let a : Int := 2 * (foldIndex n j : Int) * piFloor
  let b : Int := (n : Int) * piDen * 2^30
  liftAngle 30 (fixedSeed a b)

/-- Integer lower bound on scale times the unnormalized DFT of a half-array. -/
def dotLower (n r : Nat) (weights : Array Nat) (centers : Array Int) : Nat → Int
  | 0 => 0
  | k+1 =>
      dotLower n r weights centers k
        + (weights[foldIndex n k]! : Int) *
          (centers[foldIndex n ((r*k)%n)]! - err)

/-- Lower bound on A, followed by a bound on A+D. The tent factor upper
endpoint multiplies min(V_lower,0). All denominator factors are positive in
the supplied ranges. The comparison is with 1/10^8 in original units. -/
def finiteMargin (n s denominator : Nat) (a v : Array Nat)
    (centers : Array Int) (r : Nat) : Bool :=
  let atom := dotLower n r a centers n
  let knot := dotLower n r v centers n
  let b : Int := denominator
  let fnum := 2 * (scale-centers[r]!+err) * ((n : Int)*piDen)^2
  let fden := (s : Int) * scale * (2*(r : Int)*piFloor)^2
  decide (0 < fden ∧ 0 ≤ fnum ∧
    1*b*scale < 10^8*atom ∧
    1*b*scale*fden < 10^8*(atom*fden + min knot 0*fnum))

end W10DualFixedPoint
