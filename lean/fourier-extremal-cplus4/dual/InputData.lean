import WitnessData
import InputBounds
open Real
noncomputable section
set_option maxHeartbeats 3500000
namespace SplineGap.Dual.Witness
attribute [local irreducible] digit phaseAt AmpInt weight amp
private theorem weightRat (i : ℕ) : weight i=(wnum i:ℝ)/10^12 := by
  unfold weight wnum
  split_ifs <;> push_cast <;> ring
private theorem piBox : (plo:ℝ)/tden ≤ π/131072 ∧ π/131072 ≤ ((plo:ℝ)+1)/tden := by
  norm_num [plo,tden]
  constructor <;> linarith only [pi_gt_d20,pi_lt_d20]
theorem inputAmp {k : ℕ} (ph : ∀ i<262144,phaseCheck i=true) (h : amplitudeCheck k=true) :
    |(AmpInt k:ℝ)/denominator-amp 32768 weight k|≤1/10^10 ∧ |amp 32768 weight k|≤9 := by
  let m : ℤ := 2*k+1
  let s := (phaseAt m).2
  have hc := of_decide_eq_true h
  have qpos : 0<denominator := by norm_num [denominator]
  have qp : (0:ℝ)<denominator := by exact_mod_cast qpos
  have mp : 0<m := by dsimp [m]; omega
  have mp' : (0:ℝ)≤m := by exact_mod_cast mp.le
  have em := sineBracket ph m
  norm_num only [show (4:ℝ)*32768=131072 by norm_num] at em
  change |(s:ℝ)/denominator-sin (π/131072*(m:ℝ))|≤(errUnits:ℝ)/denominator at em
  have vv : ((s:ℝ)-errUnits)/denominator≤sin (π/131072*(m:ℝ)) ∧
      sin (π/131072*(m:ℝ))≤((s:ℝ)+errUnits)/denominator := by
    rw [sub_div,add_div]
    rcases abs_le.mp em with ⟨h1,h2⟩
    constructor <;> linarith
  have uu : (plo:ℝ)*m/tden≤π/131072*(m:ℝ) ∧ π/131072*(m:ℝ)≤((plo:ℝ)+1)*m/tden := by
    constructor
    · convert mul_le_mul_of_nonneg_right piBox.1 mp' using 1; ring
    · convert mul_le_mul_of_nonneg_right piBox.2 mp' using 1; ring
  have z := ampIntervalBound (a:=AmpInt k) (d:=wnum k) (m:=m) (s:=s) qpos
    (by norm_num : (0:ℤ)<10^12) mp (by norm_num [tden]) (by norm_num [plo]) (by norm_num [errUnits])
    hc.1 uu vv hc.2.2.1 hc.2.2.2
  have arg : π*oddMode k/131072=π/131072*(m:ℝ) := by
    dsimp [oddMode,m]; push_cast; ring
  rw [ampFormula (by decide : 0<(32768:ℕ)),weightRat]
  norm_num only [Nat.cast_ofNat]
  rw [arg]
  norm_num only [Int.cast_pow,Int.cast_ofNat] at z
  refine ⟨z,?_⟩
  have ha : |(AmpInt k:ℝ)|≤8*(denominator:ℝ) := by exact_mod_cast hc.2.1
  have hb : |(AmpInt k:ℝ)/denominator|≤8 := by rwa [abs_div,abs_of_pos qp,div_le_iff₀ qp]
  rw [abs_le] at z hb ⊢
  constructor <;> linarith
end SplineGap.Dual.Witness
