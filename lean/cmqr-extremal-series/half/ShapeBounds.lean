import PackedChart
import DualPolynomial
open SplineGap
namespace CMQR
def productMass (a b : List ℤ) := zabsSum a*zabsSum b
theorem productBound (p q : List ℤ) : zabsSum (zmul p q) ≤ zabsSum p*zabsSum q := by
  induction p with
  | nil => simp [zmul,zabsSum]
  | cons a p ih =>
    apply (sumAdd _ _).trans
    rw [sumScale]
    change a.natAbs*zabsSum q + (0+zabsSum (zmul p q)) ≤ (a.natAbs+zabsSum p)*zabsSum q
    rw [zero_add,Nat.add_mul]
    exact Nat.add_le_add_left ih _

theorem shapeMass (A B : List ℤ) :
    zabsSum (normPoly A B) ≤ zabsSum A*zabsSum A+zabsSum B*zabsSum B+6*(zabsSum A*zabsSum B) := by
  apply (sumAdd _ _).trans
  apply Nat.add_le_add
  · exact (sumAdd _ _).trans (Nat.add_le_add (productBound _ _) (productBound _ _))
  · exact (productBound _ _).trans (Nat.mul_le_mul_left 6 (productBound _ _))

def frontGap : List ℤ :=
  let K : ℤ := (1680*40840709)^2
  let H := [1680,280,126,75]
  zmulC ((122861*100000:ℤ)^2) (zadd [K] (zmulC (4*2400000000^2) (0::zmul H H)))

theorem gapMass (a b : List ℤ) : zabsSum (gap a b) ≤ zabsSum frontGap+
    (4*(1680*40840709)^2)*(zabsSum a*zabsSum a+zabsSum b*zabsSum b+6*(zabsSum a*zabsSum b)) := by
  apply (sumAdd _ _).trans
  apply Nat.add_le_add_left
  rw [sumScale]
  exact Nat.mul_le_mul_left _ (shapeMass a b)

theorem packEquality (p q : List ℤ) (R : ℤ) (hMass : zabsSum p+zabsSum q<R.natAbs)
    (hValue : zval p (R:ℝ)=zval q (R:ℝ)) (x : ℝ) : zval p x=zval q x := by
  let diff := zadd p (zmulC (-1) q)
  have m : zabsSum diff<R.natAbs := by
    apply lt_of_le_of_lt (sumAdd _ _); rw [sumScale]; simpa using hMass
  have vz : zval diff (R:ℝ)=0 := by simp [diff,zaddSpec,zmulCSpec,hValue]
  rw [packAt] at vz
  have e := packZero diff R (by exact_mod_cast vz) m x
  simp [diff,zaddSpec,zmulCSpec] at e
  linarith
end CMQR
