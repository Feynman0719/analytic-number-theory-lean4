import PhaseLookup
import DualWeights
import AmpInt
import XReal
import XImag
import HReal
import HImag
import ChirpAC
import ChirpBE
import ChirpBoth
namespace SplineGap.Dual.Witness
def wnum (k : ℕ) : ℤ := if k<200 then 10^12 else (digit k:ℤ)-3*10^12
def plo : ℤ := 314159265358979323846
def tden : ℤ := 131072*10^20
def amplitudeCheck (k : ℕ) : Bool :=
  let m : ℤ := 2*k+1
  let s := (phaseAt m).2
  let q := denominator
  let test := fun (p t : ℤ) =>
    |AmpInt k*10^12*(tden*t)^2 - q*wnum k*(p*m*q)^2| *10^10 ≤ q*10^12*(tden*t)^2
  decide (errUnits<s ∧ |AmpInt k|≤8*q ∧ test plo (s+errUnits) ∧ test (plo+1) (s-errUnits))
def xvec (k : ℕ) : GaussianInt := (XReal k,XImag k)
def hvec (k : ℕ) : GaussianInt := (HReal k,HImag k)
def xCheck (k : ℕ) : Bool :=
  let q := denominator
  let p := phaseAt (2*(k*k:ℕ))
  decide (|XReal k|≤2^87 ∧ |XImag k|≤2^87 ∧ |q*(xvec k).1-AmpInt k*p.1|+|q*(xvec k).2-AmpInt k*p.2|≤q)
def hCheck (i : ℕ) : Bool := decide (|HReal i|≤2^87 ∧ |HImag i|≤2^87 ∧ (i<65535 → hvec i=phaseAt (-2*((i:ℤ)-32767)^2)))
def postVec (j : ℕ) := phaseAt (2*(j*j+j:ℕ))
def convVec (j : ℕ) : GaussianInt :=
  let i := j+32767
  (ChirpAC i-ChirpBE i,ChirpBoth i-ChirpAC i-ChirpBE i)
def realNum (j : ℕ) := 2*(imul (postVec j) (convVec j)).1
def scaledMass : ℤ := 200*denominator^3
def envNum (k : ℕ) : ℤ := if k=0 then 1 else ((phaseAt (2*k:ℕ)).2+errUnits)*tden
def envDen (k : ℕ) : ℤ := if k=0 then 1 else denominator*2*k*plo
def finalCheck (j : ℕ) : Bool :=
  decide (0 ≤ envNum (j-1) ∧
    envNum (j-1)*(|realNum j| *10^7+scaledMass)*5319 < envDen (j-1)*scaledMass*10^7*6250)
end SplineGap.Dual.Witness
