import GridInterpolation
import PrimalBernstein
open Real Set MeasureTheory FourierTransform
noncomputable section
namespace CMQR.Mesh
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem meshNode (j : ℤ) (_hj : -67000≤j ∧ j≤67000) :
    ‖wave ((j:ℝ)/1000)‖ ≤ 122865/100000 := by
  have h : 2*π*‖𝓕 Q ((j:ℝ)/1000)‖ ≤ 122865/100000 := stairNumerical _
  simpa [wave,abs_of_pos pi_pos] using h

def variationQ : List ℚ → ℚ
  | [] => 0
  | j::js => |j|+rHi*variationQ js

private theorem varBound (js : List ℚ) :
    variation js (exp (π*delta)) ≤ (variationQ js:ℝ) := by
  have pos (js : List ℚ) : 0≤variationQ js := by
    induction js with
    | nil => simp [variationQ]
    | cons j l ih => exact add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num [rHi]) ih)
  induction js with
  | nil => simp [variation,variationQ]
  | cons j l ih =>
    simp only [variation,variationQ,Rat.cast_add,Rat.cast_abs,Rat.cast_mul]
    simpa only [mul_comm] using add_le_add_right (mul_le_mul ih radiusBox.2 (exp_pos _).le (by exact_mod_cast pos l)) |(j:ℝ)|

theorem beyond (x : ℝ) (hx : 67≤|x|) : ‖wave x‖≤122867/100000 := by
  have check : variationQ (jumps Staircase.vs 1)≤75 := by decide +kernel
  have v : variation (jumps Staircase.vs 1) (exp (π*delta)) ≤ 75 :=
    (varBound _).trans (by exact_mod_cast check)
  have rt := Real.sq_sqrt (by positivity : 0≤1+4*x^2)
  have xx : (67:ℝ)^2 ≤ x^2 := by
    rw [←sq_abs x]; exact pow_le_pow_left₀ (by norm_num) hx 2
  have hs : 134≤sqrt (1+4*x^2) := by nlinarith [Real.sqrt_nonneg (1+4*x^2)]
  have bound := stairTail delta Staircase.vs x
  change ‖(2*(π:ℂ))*𝓕 (fun t => (stair delta Staircase.vs 1 0 t:ℂ)) x‖≤_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  norm_num
  apply bound.trans
  apply (div_le_iff₀ (by linarith)).2; linarith

theorem fullMesh (x : ℝ) : ‖wave x‖≤122867/100000 := by
  by_cases h : 67≤|x|
  · exact beyond x h
  have inside := abs_lt.mp (lt_of_not_ge h)
  let j : ℤ := ⌊1000*x⌋
  have left : (j:ℝ)≤1000*x := Int.floor_le _
  have right : 1000*x<(j:ℝ)+1 := Int.lt_floor_add_one _
  have ja : -67000≤j := Int.le_floor.mpr (by push_cast; linarith [inside.1])
  have jb : j < 67000 := by exact_mod_cast (show (j:ℝ)<67000 by linarith [inside.2])
  let s := 1000*x-j
  let a := (j:ℝ)/1000
  let b := ((j+1:ℤ):ℝ)/1000
  have e : (1-s)*a+s*b=x := by dsimp [s,a,b]; push_cast; ring
  have width : b-a=1/1000 := by dsimp [a,b]; push_cast; ring
  have h := cellBound a b s (122865/100000) (by dsimp [s]; linarith)
    (by dsimp [s]; linarith) (meshNode j ⟨ja,jb.le⟩) (meshNode (j+1) ⟨by omega,by omega⟩)
  rw [e,width] at h; linarith

theorem D_half_Bernstein_mesh :
    6624/10000 < D (1/2) ∧ D (1/2) < 664360599/1000000000 := by
  have box := stairBox delta (by norm_num [delta]) Staircase.vs (1/2) (by norm_num)
    (by decide +kernel : ∀ v∈Staircase.vs, -(1/2:ℚ)≤v ∧ v≤1)
  have hc : C (1/2)≤2*π*((122867/100000)/(2*π)) := by
    apply weakDual (stairInt delta Staircase.vs 1 0)
    · intro t; simpa using box t
    · intro x; apply (le_div_iff₀ (by positivity)).2
      have h := fullMesh x
      simp [wave,abs_of_pos pi_pos] at h
      change ‖𝓕 Q x‖ * (2*π) ≤ _
      linarith
  have top : C (1/2)≤122867/100000 := by convert hc using 1; field_simp [pi_pos.ne']
  have hp : (0:ℝ)<HalfInteger.L := by exact_mod_cast (by decide +kernel : 0<HalfInteger.L)
  have pos : 0<C (1/2) := by simpa [HalfInteger.k] using hp.trans_le Bernstein.lower
  refine ⟨?_,by simpa [HalfInteger.k] using Bernstein.numerical⟩
  rw [D,lt_inv_comm₀ (by norm_num) (sq_pos_of_pos pos)]
  have sq := sq_le_sq' (by linarith : -(122867/100000:ℝ)≤C (1/2)) top
  norm_num at sq ⊢; linarith
end CMQR.Mesh
