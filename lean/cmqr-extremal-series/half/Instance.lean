import Certificate
open Real MeasureTheory Set SplineGap FourierTransform
noncomputable section
namespace CMQR
theorem scoresBounded {k : ℝ} (hk : 0 ≤ k) : BddAbove (scores k) := by
  let q := (Iic (0:ℝ)).indicator weight
  have hqi : Integrable q := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Iic
    exact integrableOn_exp_mul_Iic pi_pos _
  refine ⟨2*π*(∫ t, ‖(q t:ℂ)‖),fun _ hr => weakDualScore hqi (fun t => ?_) (Real.norm_fourier_le_integral_norm _) hr⟩
  by_cases ht : t ≤ 0
  · simp [q,ht]
  · simp [q,ht,weight]; exact ⟨mul_nonneg hk (exp_pos _).le,(exp_pos _).le⟩

def squares (p : List ℚ) : ℚ := (p.map (·^2)).sum
private theorem squaresSpec (p : List ℚ) : (∑ j, coeff p j ^2) = (squares p:ℝ) := by
  induction p with
  | nil => simp [squares]
  | cons a p ih =>
    change (∑ j : Fin (p.length+1), coeff (a::p) j ^2) = _
    rw [Fin.sum_univ_succ]
    change (a:ℝ)^2+(∑ j, coeff p j^2) = _
    rw [ih]; simp [squares]

private theorem totalSpec (p : List ℚ) (b : ℚ) :
    total (coeff p) b = ((b⁻¹^2*ev p b⁻¹:ℚ):ℝ) := by
  have e (z : ℝ) : (∑ j, coeff p j*z^j.val) = peval p z := by
    apply Complex.ofReal_injective
    simpa only [polyValue,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,evComplexReal] using asPoly p (z:ℂ)
  have ep : peval p ((b⁻¹:ℚ):ℝ) = (ev p b⁻¹:ℚ) := by
    clear e
    induction p with
    | nil => simp [ev,peval]
    | cons a p ih => change (a:ℝ)+_*peval p _ = (↑(a+b⁻¹*ev p b⁻¹:ℚ):ℝ); rw [ih]; push_cast; rfl
  rw [Rat.cast_mul, Rat.cast_pow,←ep,←e,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  push_cast; rw [pow_add]; simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]; ring

def lowerValue (k a c T costBound massBound : ℚ) :=
  4*a*ev (exponentialPoly 20 c) (1:ℚ)*(T-(1+k)*costBound)/massBound

theorem fromCertificate (h p : List ℚ) (k a c T U L : ℚ)
    (ha : 0<a) (hc : 0<c) (hk : 0≤k) (hn : 0<squares h)
    (hexp : ∀ z : ℂ, ev p z = ev h (2*z-1)^2)
    (ht : T=(1+a)⁻¹^2*ev p (1+a)⁻¹)
    (hb : cost (coeff p) a c ≤ (U:ℝ))
    (hpos : 0 < T-(1+k)*U)
    (hl : L=lowerValue k a c T U (squares h)) :
    (L:ℝ) ≤ C k := by
  have hn' : 0 < ∑ j, coeff h j ^2 := by rw [squaresSpec]; exact_mod_cast hn
  have e := witnessScore (coeff h) (coeff p) (by exact_mod_cast ha : 0<(a:ℝ)) c k hn'
    (fun z => by rw [asPoly,asPoly,hexp])
  have base := le_csSup (scoresBounded (by exact_mod_cast hk : 0≤(k:ℝ))) e
  rw [squaresSpec,show 1+(a:ℝ) = ((1+a:ℚ):ℝ) by push_cast; rfl,totalSpec,←ht] at base
  apply le_trans _ base
  have ep : ((ev (exponentialPoly 20 c) (1:ℚ):ℚ):ℝ) ≤ exp (c:ℝ) := by
    have castEval (q : List ℚ) : ((ev q (1:ℚ):ℚ):ℝ) = ev q (1:ℝ) := by
      induction q with
      | nil => simp [ev]
      | cons a q ih => change ((a+1*ev q 1:ℚ):ℝ) = (a:ℝ)+1*ev q 1; push_cast; rw [ih]
    rw [castEval,expSpecAux, mul_one]
    exact truncLower _ (by exact_mod_cast hc.le)
  rw [hl,lowerValue]; push_cast
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hn.le)
  have delta : (0:ℝ) ≤ T-(1+(k:ℝ))*U := by exact_mod_cast hpos.le
  have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha.le
  have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
  apply mul_le_mul _ _ delta (by positivity)
  · exact mul_le_mul_of_nonneg_left ep (by positivity)
  · linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+(k:ℝ) by positivity)]
end CMQR
