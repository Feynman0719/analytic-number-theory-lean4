import FixedComplex
import SeedPhase
import PhaseRealBlocks
import PhaseImagBlocks
import FiniteCells
namespace SplineGap.Dual.Witness
def denominator : ℤ := 2^80
def unpackPhase (a : Nat → Nat) (i : ℕ) : ℤ :=
  ((((a (i/128)) >>> (83*(i%128)))%2^83:ℕ):ℤ)-2*denominator
def phaseVec (i : ℕ) : GaussianInt := (unpackPhase PhaseRealBlocks i,unpackPhase PhaseImagBlocks i)
def seedInt : GaussianInt := (1208925819267373341105299,28976077829534096696)
def phaseCheck (i : ℕ) : Bool := decide (
  |(phaseVec i).1|+|(phaseVec i).2|≤2*denominator ∧
  (i+1<262144 → |denominator*(phaseVec (i+1)).1-(imul (phaseVec i) seedInt).1|+
    |denominator*(phaseVec (i+1)).2-(imul (phaseVec i) seedInt).2|≤denominator))
private theorem qCast : (denominator:ℝ)=scale := by unfold denominator scale; rw [Int.cast_pow,Int.cast_ofNat]
private theorem seedCast : interpret denominator seedInt=seed := by
  apply Complex.ext <;> simp only [interpret,seedInt,seed,pair,qCast]
theorem tableControls (allSteps : ∀ i<262144, phaseCheck i=true)
    (origin : phaseVec 0=(denominator,0)) :
    ∀ i<262144, ‖interpret denominator (phaseVec i)-rotation 32768 i‖ ≤ i*(5/scale) := by
  intro i hi
  refine phaseTableError (n:=32768) (fun j => interpret denominator (phaseVec j)) (interpret denominator seedInt) (a:=2/scale) (b:=1/scale) (e:=5/scale) ?_ ?_ ?_ ?_ ?_ i (by omega)
  · rw [origin]; apply Complex.ext <;> norm_num [interpret,denominator]
  · rw [seedCast]; exact seedError
  · intro j hj
    have h := of_decide_eq_true (allSteps j hj)
    exact normPairBound (by norm_num [denominator]) _ h.1
  · intro j hj
    have h := of_decide_eq_true (allSteps j (by omega))
    rw [←qCast]; exact residualBound (by norm_num [denominator]) _ _ _ (h.2 hj)
  · norm_num [scale]
end SplineGap.Dual.Witness
