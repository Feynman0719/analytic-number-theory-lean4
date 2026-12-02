import Trig
open Complex Real ZMod
noncomputable section
namespace RMap
private lemma charDiff (j : ℤ) :
    stdAddChar (↑(-j) : ZMod 5) - stdAddChar (↑j : ZMod 5) =
    -I * ↑(2 * Real.sin (2 * Real.pi * j / 5)) := by
  rw [stdAddChar_coe, stdAddChar_coe]
  push_cast
  rw [show 2 * (Real.pi:ℂ) * I * -(j:ℂ) / 5 = -(2 * Real.pi * j / 5 : ℂ) * I by ring,
    show 2 * (Real.pi:ℂ) * I * (j:ℂ) / 5 = (2 * Real.pi * j / 5 : ℂ) * I by ring,
    ← Complex.cos_sub_sin_I, ← Complex.cos_add_sin_I]
  ring
private lemma sum5 (g : ZMod 5 → ℂ) :
    ∑ j, g j = g 0 + g 1 + g 2 + g 3 + g 4 := by
  rw [show (Finset.univ : Finset (ZMod 5)) = {0,1,2,3,4} by decide]
  simp only [Finset.sum_insert (by decide : (0:ZMod 5) ∉ ({1,2,3,4}:Finset _)),
    Finset.sum_insert (by decide : (1:ZMod 5) ∉ ({2,3,4}:Finset _)),
    Finset.sum_insert (by decide : (2:ZMod 5) ∉ ({3,4}:Finset _)),
    Finset.sum_insert (by decide : (3:ZMod 5) ∉ ({4}:Finset _)), Finset.sum_singleton]
  abel
private lemma matrix (k : ℝ) :
    dft (coeff k) 1 = -I * ↑(b * phi + b * k) ∧
    dft (coeff k) 2 = -I * ↑(b - b * phi * k) := by
  have u := charDiff 1
  have v := charDiff 2
  have hu : stdAddChar (4 : ZMod 5) - stdAddChar (1 : ZMod 5) = -I * ↑(b * phi) := by
    calc
      _ = -I * ↑(2 * Real.sin (2 * Real.pi * ((1:ℤ):ℝ) / 5)) := u
      _ = _ := by rw [Int.cast_one, mul_one, doubleSin]
  have hv : stdAddChar (3 : ZMod 5) - stdAddChar (2 : ZMod 5) = -I * ↑b := by
    calc
      _ = -I * ↑(2 * Real.sin (2 * Real.pi * ((2:ℤ):ℝ) / 5)) := v
      _ = _ := by rw [show 2 * Real.pi * ((2:ℤ):ℝ) / 5 = Real.pi - Real.pi/5 by push_cast; ring, Real.sin_pi_sub]; rfl
  constructor <;> rw [dft_apply, sum5]
  · change stdAddChar (0:ZMod 5) * (0:ℂ) + stdAddChar (4:ZMod 5)*1 + stdAddChar (3:ZMod 5)*↑k +
      stdAddChar (2:ZMod 5)*(-↑k) + stdAddChar (1:ZMod 5)*(-1) = _
    push_cast at *; linear_combination hu + (k:ℂ)*hv
  · change stdAddChar (0:ZMod 5) * (0:ℂ) + stdAddChar (3:ZMod 5)*1 + stdAddChar (1:ZMod 5)*↑k +
      stdAddChar (4:ZMod 5)*(-↑k) + stdAddChar (2:ZMod 5)*(-1) = _
    push_cast at *; linear_combination hv - (k:ℂ)*hu
private lemma eigen (e : ℝ) (he : e^2 = 1) :
    dft (coeff (slope e)) = fun j ↦ (-I * ↑(e * Real.sqrt 5)) * coeff (slope e) j := by
  let k := slope e
  have h1 : b * phi + b * k = e * Real.sqrt 5 := by
    rw [← lengthEq]; dsimp [k, slope]; ring
  have h2 : b - b * phi * k = e * Real.sqrt 5 * k := by
    rw [← lengthEq]; dsimp [k, slope]
    have hs := Real.sq_sqrt (show 0 ≤ 1+phi^2 by positivity)
    linear_combination -b * (Real.sqrt (1+phi^2))^2 * he - b * hs
  obtain ⟨hu,hv⟩ := matrix k
  rw [h1] at hu
  rw [h2, ofReal_mul] at hv
  have ho := dft_odd_iff.mpr (oddCoeff k)
  funext j
  change dft (coeff k) j = _ * coeff k j
  fin_cases j
  · change dft (coeff k) 0 = _ * 0
    rw [ho.map_zero, mul_zero]
  · change dft (coeff k) 1 = _ * 1; simpa using hu
  · change dft (coeff k) 2 = _ * ↑k; rw [hv]; ring
  · change dft (coeff k) (-(2:ZMod 5)) = _ * (-↑k); rw [ho, hv]; ring
  · change dft (coeff k) (-(1:ZMod 5)) = _ * (-1); rw [ho, hu]; ring

private lemma reflect (e : ℝ) (he : e^2 = 1) (s : ℂ) :
    xi (slope e) (1-s) = ↑e * xi (slope e) s := by
  unfold xi
  rw [completedLFunction_one_sub_odd (oddCoeff _), eigen e he, completedLFunction_const_mul]
  have h : (5:ℂ) ^ ((1-s)/2) * 5^(s-1) * ↑(Real.sqrt 5) = 5^(s/2) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num : (0:ℝ) ≤ 5)]
    push_cast
    rw [← Complex.cpow_add _ _ (by norm_num : (5:ℂ) ≠ 0), ← Complex.cpow_add _ _ (by norm_num : (5:ℂ) ≠ 0)]
    congr 1; ring
  push_cast
  linear_combination (e:ℂ) * completedLFunction (coeff (slope e)) s * h -
    ((5:ℂ)^((1-s)/2) * 5^(s-1) * ↑e * ↑(Real.sqrt 5) *
    completedLFunction (coeff (slope e)) s) * Complex.I_sq
theorem plusFE (s : ℂ) : xi (slope 1) s = xi (slope 1) (1-s) := by
  simpa using (reflect 1 (by norm_num) s).symm
theorem minusFE (s : ℂ) : xi (slope (-1)) s = -xi (slope (-1)) (1-s) := by
  rw [reflect (-1) (by norm_num)]; simp
end RMap
