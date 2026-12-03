import Mathlib
namespace Cubefree
namespace GeometricBand

def low (k i : ℕ) := (8+i)*2^(k-3)
def high (k i : ℕ) := low k (i+1)
private def approxRoot (n d : ℕ) := Nat.nthRoot.go (d-2) n 20 (2^(n.log2/d+1))
def root (k i : ℕ) := approxRoot (low k i / 2) 7
def length (k i : ℕ) := k*root k i
def coef (k i : ℕ) := 1+approxRoot (high k i / (8*length k i)) 5
def periods (k : ℕ) := 6*(k+2)
def bits (k i : ℕ) := (4*length k i).log2
def check (k i : ℕ) : Bool :=
  let h := length k i
  let Z := coef k i
  let b := bits k i
  let D := 69*b
  decide (2*(root k i)^7 ≤ low k i ∧ h^3≤(low k i)^2 ∧
    16384≤4*h ∧ 0<Z ∧ 0<b ∧ 2^b ≤ 4*h ∧
    high k i ≤ 8*h*Z^5 ∧ high k i+h ≤ 2^(k+2) ∧
    171*h*D^2+(2511+2*periods k)*1000*D^2+452000*h*D+58760000*h+
      10260*Z*D^2 ≤ 1000*h*D^2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (List.range 132).all (fun j => (List.range 8).all (check (59+j)))=true := by decide

end GeometricBand
end Cubefree
