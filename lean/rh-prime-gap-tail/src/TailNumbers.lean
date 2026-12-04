import TailData
import Mathlib.Tactic

namespace PrimeTail.Data
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Homogenized evaluation at a positive rational point. -/
def horner (p q : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0,1)
  | c :: cs =>
    let (v,d) := horner p q cs
    (c*q*d + p*v,q*d)

def ratEval (y : ℚ) : List ℤ → ℚ
  | [] => 0
  | c :: cs => c + y * ratEval y cs

theorem horner_correct (p q : ℤ) (hq : 0 < q) (cs : List ℤ) :
    0 < (horner p q cs).2 ∧
    ((horner p q cs).1 : ℚ) = (horner p q cs).2 * ratEval ((p:ℚ)/q) cs := by
  induction cs with
  | nil => simp [horner,ratEval]
  | cons c cs ih =>
    simp only [horner,ratEval]
    refine ⟨mul_pos hq ih.1, ?_⟩
    push_cast
    rw [ih.2]
    field_simp

def dualNumerator : ℤ := 2 * 2449 * (mass.take 13).sum

theorem dual_ratio_strict :
    (7402109216 / 1000000000 : ℚ) * ratEval
      (((482626543:ℚ)/500000000)^2) majorant < (dualNumerator : ℚ)/1000 := by
  let p : ℤ := 482626543^2
  let q : ℤ := 500000000^2
  have hv := horner_correct p q (by decide) majorant
  have e : (((482626543:ℚ)/500000000)^2) = (p:ℚ)/q := by norm_num [p,q]
  rw [e]
  have hz : (7402109216 : ℤ) * (horner p q majorant).1 * 1000 <
      1000000000 * dualNumerator * (horner p q majorant).2 := by decide +kernel
  have hz' := (Int.cast_lt (R := ℚ)).mpr hz
  push_cast at hz'
  rw [hv.2] at hz'
  have hd : (0:ℚ) < (horner p q majorant).2 := by exact_mod_cast hv.1
  apply (mul_lt_mul_iff_left₀ hd).mp
  linarith only [hz']

theorem dual_den_positive :
    0 < ratEval (((482626543:ℚ)/500000000)^2) majorant := by
  have hv := horner_correct (482626543^2) (500000000^2) (by decide) majorant
  have h : 0 < (horner (482626543^2) (500000000^2) majorant).1 := by decide +kernel
  have h' : (0:ℚ) < _ := (Int.cast_pos (R := ℚ)).mpr h
  rw [hv.2] at h'
  convert pos_of_mul_pos_right h' (show (0:ℚ) ≤ _ by exact_mod_cast hv.1.le) using 1; norm_num

theorem grid_primal : (965239147:ℕ)^(4*12*20)*2^49 ≤ 1000000000^(4*12*20) := by decide +kernel
theorem grid_dual : (482626543:ℕ)^(4*12*1000)*2^2449 ≥ 500000000^(4*12*1000) := by decide +kernel

theorem transfer_constants :
    (4*(1.393+0.290)^2 / (0.499*0.982^2) : ℚ) = 2832489000/120299419 ∧
    (2832489000/120299419 : ℚ) < 24 ∧
    (4 * (9.942 * 1.001 * 7.44969616587 / (153/4)) / 0.499 * (7/24) : ℚ) < 4.54 := by
  norm_num

end PrimeTail.Data
