import Cells
import Cubefree
namespace Cubefree.Improved
open _root_.Cubefree.Compact
def X (i : ℕ) := (32+i%32)*2^(i/32-5)
def logCut (z L : ℕ) :=
  let b := (z*L).log2
  (6931*b)/100+(100*(z*L-2^b))/(z*L)
def numerator (i : ℕ) := i/32*693147*(32+i%32)+1000000*(i%32)
def lengthN (i d t : ℕ) := max (t/d) (numerator i/(1000000*(32+i%32)*d))
def extraCheck (i j d t z total : ℕ) : Bool :=
  let p := lengthN i d t
  let L := root (X i) 7
  let U := root (X j) 7+1
  let D := logCut z L
  let b := (z*L).log2
  let small := ceilQ (16918*p*unit) 100000+ceilQ (2512*unit) L+ceilQ (113*z*unit) D+
    ceilQ (14690*z*unit) (D^2)
  decide (0<p ∧ 0<d ∧ (d*p≤t ∨ d*p*1000000*(32+i%32)≤numerator i) ∧
    0<L ∧ L^7≤X i ∧ X j≤U^7 ∧ p≤L ∧ 4*p≤z ∧ 16384≤z*L ∧ 0<D ∧ 2^b≤z*L ∧ small+total≤p*unit)
def goodRow (i j d t : ℕ) : Prop :=
  ∀ x : ℝ, (X i:ℝ)≤x → x≤X j → (t:ℝ)≤Real.log x → Good (1/(d:ℝ)) x
end Cubefree.Improved
