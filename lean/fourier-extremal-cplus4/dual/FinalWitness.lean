import CellSound
import CertifiedWindow
import MidpointBound
import InputChirp
import EnvelopeData
import NodeChecks
import NodalTarget
open Real Finset
noncomputable section
namespace SplineGap.Dual.Witness
attribute [local irreducible] node weight S Cplus4 phaseAt
theorem establish {ph : ∀ i<262144,phaseCheck i=true} (cells : ∀ i<32768,cellCheck i=true) :
    (5319:ℝ)/6250 < 1/Cplus4 ∧ 1/Cplus4 < 8510511196544499/10^16 := by
  have h := fun i hi => cellParts (cells i hi)
  have xs := fun i hi => (h i hi).2.1
  have hs : ∀ i<65536,hCheck i=true := by
    intro i hi
    by_cases b : i<32768
    · exact (h i b).2.2.1
    · have e := (h (i-32768) (by omega)).2.2.2.1
      have le : 32768 ≤ i := by omega
      simpa only [Nat.sub_add_cancel le] using e
  apply fromCertificate
  have nodes := rightEndpointEnvelope (L:=200) (n:=32768) (by decide) weight
    (fun j => (realNum j:ℝ)/scaledMass) (fun _ => 1/10^7)
    (fun j => (envNum (j-1):ℝ)/envDen (j-1)) (q:=6250/5319) (by norm_num)
  have goal := nodes (by
    intro j hj
    rw [scaledEval xs hs j hj]
    have hk (k : ℕ) (hk : k<32768) :
        hvec (j+32767-k)=phaseAt (-2*((j:ℤ)-k)^2) := by
      have b := (of_decide_eq_true (hs (j+32767-k) (by omega))).2.2 (by omega)
      rw [show ((j+32767-k:ℕ):ℤ)-32767=(j:ℤ)-k by omega] at b
      exact b
    apply fixedWindowError
    · exact fun k h' => inputChirp ph (h k h').1 (xs k h')
    · exact fun k h' => (inputAmp ph (h k h').1).2
    · intro k h'; rw [hk k h']; exact tinyPhase ph _
    · intro k h'; rw [hk k h']; exact phaseNorm ph _
    · exact tinyPhase ph _
    · exact phaseNorm ph _) (fun j hj => (envelopeData ph j (h j hj).2.2.2.2).1)
      (fun j hj => (envelopeData ph j (h j hj).2.2.2.2).2)
  intro j hj
  change _ < 1/((5319:ℝ)/6250)
  rw [show 1/((5319:ℝ)/6250)=6250/5319 by norm_num]
  exact goal j hj
end SplineGap.Dual.Witness
