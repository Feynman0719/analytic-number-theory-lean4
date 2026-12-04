import Polys
open Real MeasureTheory Set SplineGap
noncomputable section
namespace CMQR

def exponentialPoly (n : ℕ) (s : ℚ) : List ℚ :=
  (List.range (n+1)).map (fun j => s^j / j.factorial)

theorem expSpecAux (n : ℕ) (s : ℚ) (x : ℝ) :
    ev (exponentialPoly n s) x = trunc n ((s:ℝ)*x) := by
  have aux (p : List ℚ) (q : ℚ) : ev (p++[q]) x = ev p x + (q:ℝ)*x^p.length := by
    induction p with
    | nil => simp [ev]
    | cons a p ih =>
      change (a:ℝ)+x*ev (p++[q]) x = (a:ℝ)+x*ev p x + (q:ℝ)*x^(p.length+1)
      rw [ih,pow_succ]; ring
  induction n with
  | zero => simp [trunc,exponentialPoly,ev]
  | succ n ih =>
    unfold exponentialPoly at ih ⊢
    rw [List.range_succ,List.map_append, List.map_singleton,aux,ih]
    unfold trunc; conv_rhs => rw [Finset.sum_range_succ]
    simp only [List.length_map,List.length_range,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,mul_pow]
    ring

def major (p : List ℚ) (R s : ℚ) : List ℚ :=
  mulP (compP (0::factorialCoeffs p 1) [0,R]) (exponentialPoly 28 (-s))

theorem costBound (p : List ℚ) (a c : ℚ) (ha : 0<a) (hc : 0<c) :
    cost (coeff p) a c ≤ (c/a:ℚ) * positiveArea (major p (c/a) ((1+a)*(c/a))) := by
  let R : ℝ := (c:ℝ)/a
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hc' : (0:ℝ)<c := by exact_mod_cast hc
  have hR : 0<R := div_pos hc' ha'
  let f := fun u => max (model (coeff p) (1+a) u) 0
  change (∫ u in Ioo 0 R, f u) ≤ _
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le hR.le]
  have sc := intervalIntegral.integral_comp_mul_left (a:=0) (b:=1) f hR.ne'
  simp only [mul_zero,mul_one,smul_eq_mul] at sc
  rw [show (∫ u in 0..R, f u) = R*(∫ u in (0:ℝ)..1, f (R*u)) by rw [sc]; field_simp]
  push_cast; apply mul_le_mul_of_nonneg_left _ hR.le
  apply intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by dsimp [f,model,powerPoly]; fun_prop) _ _)
    (((pevalContinuous _).max continuous_const).intervalIntegrable _ _)
  intro x hx
  let s := (1+(a:ℝ))*R
  have hs : 0 ≤ s*x := mul_nonneg (mul_nonneg (by positivity) hR.le) hx.1
  have em := truncUpper hs
  have tt : 0 ≤ trunc 28 (-(s*x)) := (exp_pos _).le.trans em
  change max (powerPoly (coeff p) (R*x)*exp (-(1+(a:ℝ))*(R*x))) 0 ≤ _
  rw [show -(1+(a:ℝ))*(R*x) = -(s*x) by dsimp [s]; ring]
  have maj : peval (major p (c/a) ((1+a)*(c/a))) x =
      powerPoly (coeff p) (R*x)*trunc 28 (-(s*x)) := by
    rw [← evReal,major,evMul,evComp,expSpecAux,asPower]
    change ev _ (((0:ℚ):ℝ)+x*(((c/a:ℚ):ℝ)+x*0)) * _ = _
    rw [evReal]; push_cast; dsimp [s,R]; ring_nf
  rw [maj]
  by_cases hp : 0 ≤ powerPoly (coeff p) (R*x)
  · exact max_le_max_right _ (mul_le_mul_of_nonneg_left em hp)
  · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (exp_pos _).le)]
    exact le_max_right _ _
end CMQR
