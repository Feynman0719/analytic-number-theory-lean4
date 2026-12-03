import Group
import NatBounds
namespace Cubefree.Improved
structure Setup where
  c : ℚ
  t : ℕ
  m : ℕ
  step : ℕ
  ds : List ℕ
  last : ℕ
  margin : ℕ
deriving DecidableEq

def Setup.P (s : Setup) : ℚ := s.c*s.t
def Setup.q (s : Setup) (j : ℕ) : ℚ := s.m*(26/25:ℚ)^(s.step*j)
def Setup.δ (s : Setup) (j : ℕ) : ℚ := (s.ds[j]?.getD s.last : ℚ)/100
def Setup.K (s : Setup) (j : ℕ) : ℚ := (s.q j/25)/(s.q j/3-2*(26/25:ℚ)^2)
def Setup.Z (s : Setup) (j : ℕ) : ℚ := (Compact.root ⌊1000000*(s.q j*s.P)⌋₊ 3 : ℚ)/100
def Setup.A (s : Setup) (j : ℕ) : ℚ := 2/(25*s.δ j)+s.K j*(s.δ j)^6/(4185/100)
def Setup.a (s : Setup) := s.A s.ds.length
def Setup.G (s : Setup) : ℚ := (1-(9871/10000:ℚ)^s.step)/(1-9871/10000)
def Setup.W (s : Setup) (j : ℕ) : ℚ := s.q (j+1)/(1000000000000*s.t)
def Setup.F (s : Setup) (j : ℕ) : ℚ :=
  max (s.A j-s.a) 0*s.step/s.P+119/100*s.K j*(s.δ j)^2*s.G/(s.Z j)+13*s.δ j*s.W j
def Setup.tailFee (s : Setup) : ℚ :=
  let j := s.ds.length
  119/100*s.K j*(s.δ j)^2*78/s.Z j+13*s.δ j/s.P
def Setup.mass (s : Setup) : ℚ := (∑ j∈Finset.range s.ds.length,s.F j)+s.tailFee
def Setup.N (s : Setup) : ℚ := 51/14+1/(s.t:ℚ)
def Setup.logH (s : Setup) : ℚ := (s.t:ℚ)/7+69/100*⌊(s.m:ℚ)*s.P⌋₊.log2
def Setup.total (s : Setup) : ℚ :=
  (1748/10000-1/216)+113/100*s.m/s.logH*(1+(13/10)/s.logH)+
  (2*s.N+11+2511/s.t)/1000000000000+20*s.N/s.margin+s.a*s.N/s.c+s.mass+2/s.P
def Setup.row (s : Setup) (j : ℕ) : Prop :=
  8  ≤  s.q j ∧ 0 < s.δ j ∧ 3/25  ≤  s.K j ∧ 0 < s.Z j ∧
  (s.Z j)^3  ≤  s.q j*s.P ∧ 100  ≤  s.δ j*(s.q j*s.P) ∧
  s.q j/25  ≤  s.K j*(s.q j/3-2*(26/25:ℚ)^2)
instance rowDec (s : Setup) (j : ℕ) : Decidable (s.row j) := by unfold Setup.row; infer_instance

def Setup.valid (s : Setup) :=
  decide (0<s.c ∧ s.c ≤ 2 ∧ 300 ≤ s.t ∧ 8 ≤ s.m ∧ 1 ≤ s.P ∧ 0<s.margin ∧ 0<s.logH ∧
    0 ≤ s.a ∧ 0<s.N ∧ s.c*s.q s.ds.length<1000000000000 ∧ s.total ≤ 1) &&
  (List.range (s.ds.length+1)).all (fun j => decide (s.row j))

def unitCase : Setup := ⟨1,300,8,16,[14,21,25,28,31,34,36,39,42,45,48,52,55,59,63,68],116,4000⟩
def halfCase : Setup := ⟨1/2,1100,10,24,[15,22,26,29,33,37,41,45,50,56,62,69,76,83,91,98],124,100000000⟩
def thirdCase : Setup := ⟨33/100,1000000,20,38,[5,7,8,10,11,13,16,19,22,26,31,36,43,50,59,70],125,100000000⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem setups_valid : unitCase.valid=true ∧ halfCase.valid=true ∧ thirdCase.valid=true := by decide +kernel
end Cubefree.Improved
