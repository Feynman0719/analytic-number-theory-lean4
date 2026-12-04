import InputData
open Real
noncomputable section
namespace SplineGap.Dual.Witness
attribute [local irreducible] phaseAt amp AmpInt xvec
theorem inputChirp {k : ℕ} (ph : ∀ i<262144,phaseCheck i=true)
    (ha : amplitudeCheck k=true) (hx : xCheck k=true) :
    ‖interpret denominator (xvec k)-(amp 32768 weight k:ℂ)*rotation 32768 (2*(k*k:ℕ))‖≤1001/10^13 := by
  let m : ℤ := 2*(k*k:ℕ)
  let p := interpret denominator (phaseAt m)
  let a : ℂ := ((AmpInt k:ℝ)/(denominator:ℝ):ℝ)
  let b : ℂ := (amp 32768 weight k:ℝ)
  let t := rotation 32768 m
  have ha' := inputAmp ph ha
  have hr := (of_decide_eq_true hx).2.2
  have approx := residualBound (by norm_num [denominator] : 0<denominator) (xvec k)
      (AmpInt k,0) (phaseAt m) (by simpa only [imul,zero_mul,sub_zero,zero_add,add_zero] using hr)
  have e : interpret denominator (AmpInt k,0)=a := by
    apply Complex.ext <;> simp [a,interpret]
  rw [e] at approx
  have forward : ‖p-t‖≤1/10^15 := tinyPhase ph m
  have ha1 : ‖a-b‖≤1/10^10 := by
    simpa only [a,b,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using ha'.1
  have hA : ‖p‖≤1+1/10^15 := phaseNorm ph m
  have hB : ‖b‖≤9 := by simpa only [b,Complex.norm_real,Real.norm_eq_abs] using ha'.2
  have prod : ‖a*p-b*t‖≤1/10^10*(1+1/10^15)+9*(1/10^15) := by
    rw [show a*p-b*t=(a-b)*p+b*(p-t) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul ha1 hA (norm_nonneg _) (by positivity))
      (mul_le_mul hB forward (norm_nonneg _) (by norm_num))
  change ‖interpret denominator (xvec k)-b*t‖≤_
  calc
    _ ≤ ‖interpret denominator (xvec k)-a*p‖+‖a*p-b*t‖ := by
      have z := norm_add_le (interpret denominator (xvec k)-a*p) (a*p-b*t)
      rwa [sub_add_sub_cancel] at z
    _ ≤ _ := (add_le_add approx prod).trans (by norm_num [denominator])
end SplineGap.Dual.Witness
