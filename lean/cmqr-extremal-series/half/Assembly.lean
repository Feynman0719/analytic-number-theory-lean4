import ClosedTail
import Amplitude
import Half
open Real FourierTransform
noncomputable section
namespace CMQR
theorem stairNormOfData (vs : List ℚ) (p : List ℤ)
    (len : (jumps vs 1).length=p.length)
    (chk : errors (jumps vs 1) p 0 ≤ 1/100000)
    (positive : ∀ u, 0≤u → u≤1 → 0≤SplineGap.zval (gap (ab p).1 (ab p).2) u)
    (x : ℝ) :
    2*π*‖𝓕 (fun t => (stair delta vs 1 0 t:ℂ)) x‖ ≤ 122865/100000 := by
  let z := osc x
  have un : ‖z‖=1 := by simp [z,osc,Complex.norm_exp,Complex.mul_re]
  have err := errorsSound (jumps vs 1) p 0 len _ radiusBox.1 radiusBox.2 z un
  have chk' : (errors (jumps vs 1) p 0:ℝ) ≤ 1/100000 := by
    have h := (Rat.cast_le (K:=ℝ)).2 chk
    push_cast at h; exact h
  change ‖_ ^ 0 * ev _ ((exp (π*delta):ℂ)*osc x) - _‖ ≤ _ at err
  rw [pow_zero,one_mul,← radialPolar] at err
  have triangle := norm_le_insert' (ev (jumps vs 1) (radial delta x)) (evalZC p z/10000000000)
  have dn : ‖dir x‖^2 = 1+4*x^2 := by
    rw [Complex.sq_norm]; simp [dir,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring
  have dn1 : 1≤‖dir x‖ := by nlinarith [norm_nonneg (dir x),sq_nonneg x]
  have m := gridMajorant p positive x
  have ma : 2*‖evalZC p z‖ ≤ (122861*100000)*‖dir x‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,dn]; exact_mod_cast m
  rw [stairTransform,pow_zero,one_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  rw [norm_div] at triangle
  norm_num at triangle
  rw [←mul_div_assoc,div_le_iff₀ (mul_pos pi_pos (by linarith))]
  have small : 2*‖ev (jumps vs 1) (radial delta x)‖ ≤ (122865/100000)*‖dir x‖ := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left small pi_pos.le]

theorem twoSidedOfStair (vs : List ℚ)
    (vbox : ∀ v∈vs, -(1/2:ℚ)≤v ∧ v≤1)
    (enclosure : ∀ x, 2*π*‖𝓕 (fun t => (stair delta vs 1 0 t:ℂ)) x‖ ≤ 122865/100000) : 6624/10000 < D (1/2) ∧ D (1/2) < 664360599/1000000000 := by
  have pos : 0<C (1/2) := by
    have l := Half.lower
    have hp : (0:ℝ)<Half.L := by exact_mod_cast (by decide +kernel : 0<Half.L)
    simpa [Half.k,HalfInteger.k] using hp.trans_le l
  have hd : 0≤delta := by norm_num [delta]
  have box := stairBox delta hd vs (1/2) (by norm_num)
    vbox
  have bound : C (1/2) ≤ 2*π*((122865/100000)/(2*π)) := by
    apply weakDual (stairInt delta vs 1 0)
    · intro t; simpa using box t
    · intro x; apply (le_div_iff₀ (by positivity)).2; linarith [enclosure x]
  have h : C (1/2) ≤ 122865/100000 := by convert bound using 1; field_simp [pi_pos.ne']
  refine ⟨?_,by simpa [Half.k,HalfInteger.k] using Half.numerical⟩
  rw [D,lt_inv_comm₀ (by norm_num) (sq_pos_of_pos pos)]
  have sq := sq_le_sq' (by linarith : -(122865/100000:ℝ)≤C (1/2)) h
  norm_num at sq ⊢; linarith
end CMQR
