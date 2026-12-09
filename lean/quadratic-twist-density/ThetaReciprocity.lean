import QuadTwistThetaMean
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
open Complex HurwitzZeta Real
open scoped FourierTransform

namespace QuadTwistZeroDetect
noncomputable section

private abbrev g (j : Fin 2) (x : ℝ) : ℂ := QuadTwist.gaussianMonomial j x

/-- Poisson summation on one residue class, with the odd Gaussian phase included. -/
private theorem lattice_poisson (j : Fin 2) (a : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ K : ℂ, HasSum (fun k : ℤ ↦ g j ((k+a)*x)) K ∧
      HasSum (fun n : ℤ ↦ (x:ℂ)⁻¹ * (-I)^j.val *
        Complex.exp (2*π*I*a*n) * g j (n/x)) K := by
  have ht : 0 < x^2 := sq_pos_of_pos hx
  have hv : 0 < 1 / x^2 := by positivity
  have sq (n : ℤ) : -π*(n/x)^2 = -π*(n:ℝ)^2*(1/x^2) := by ring
  have shift (n : ℤ) : -π*((n+a)*x)^2 = -π*((n:ℝ)+a)^2*x^2 := by ring
  have half : (x^2)^(1/2:ℝ) = x := by rw [← Real.sqrt_eq_rpow,Real.sqrt_sq hx.le]
  fin_cases j
  · refine ⟨_,(hasSum_ofReal.mpr (hasSum_int_evenKernel a ht)).congr_fun (fun n ↦ ?_),?_⟩
    · simp [g,QuadTwist.gaussianMonomial,shift]
    · rw [evenKernel_functional_equation,half, ofReal_mul,ofReal_div,ofReal_one]
      apply ((hasSum_int_cosKernel a hv).mul_left (1/(x:ℂ))).congr_fun
      intro n; simp [g,QuadTwist.gaussianMonomial,sq,one_div,mul_assoc]
  · refine ⟨_,((hasSum_ofReal.mpr (hasSum_int_oddKernel a ht)).mul_left (x:ℂ)).congr_fun
      (fun n ↦ ?_),?_⟩
    · simp [g,QuadTwist.gaussianMonomial,shift]; ring
    · have three : (x^2)^(3/2:ℝ) = x^3 := by
        rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add ht,half,Real.rpow_one]; ring
      rw [oddKernel_functional_equation,three, ofReal_mul,ofReal_div,ofReal_one,ofReal_pow]
      rw [← mul_assoc]
      apply ((hasSum_int_sinKernel a hv).mul_left ((x:ℂ)*(1/x^3))).congr_fun
      intro n
      simp [g,QuadTwist.gaussianMonomial,sq,Complex.ofReal_div]
      field_simp [ofReal_ne_zero.mpr hx.ne']

private def raw {q : ℕ} (j : Fin 2) (χ : DirichletCharacter ℂ q) (u : ℝ) : ℂ :=
  ∑' n : ℕ+, χ (n : ℕ) * g j ((n:ℝ)*u)

private theorem bilateral {q : ℕ} [NeZero q] (hq : q ≠ 1) (j : Fin 2)
    (χ : DirichletCharacter ℂ q) (hp : χ (-1) = (-1:ℂ)^j.val) {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℤ ↦ χ n * g j ((n:ℝ)*u)) (2*raw j χ u) := by
  let f := fun n : ℤ ↦ χ n * g j ((n:ℝ)*u)
  have fz : f 0 = 0 := by simp [f,χ.map_zero' hq]
  have even (n : ℕ) : f (-(n:ℤ)) = f n := by
    dsimp [f]; push_cast
    rw [← neg_one_mul (n : ZMod q),map_mul,hp]
    fin_cases j <;> simp [g,QuadTwist.gaussianMonomial,neg_mul]
  have sn : Summable (fun n : ℕ ↦ f n) := summable_pnat_iff_summable_nat.mp
    (by simpa [f,g] using QuadTwist.summable_theta_terms j (fun n ↦ χ.norm_le_one n) hu)
  have p : HasSum (fun n : ℕ ↦ f n) (raw j χ u) := by
    apply sn.hasSum_iff.mpr
    rw [sn.tsum_eq_zero_add, Nat.cast_zero, fz,zero_add,raw,tsum_pnat_eq_tsum_succ (f:=fun n : ℕ ↦ χ n * g j ((n:ℝ)*u))]
    simp [f]
  have e := p.of_nat_of_neg (p.congr_fun fun n ↦ (even n))
  simpa only [fz,sub_zero,two_mul] using e

private theorem additive_sum {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (n : ℤ) :
    ∑ r : Fin q, χ (r.val : ZMod q) *
      Complex.exp (2*π*I*((r.val:ℝ)/(q:ℝ):ℝ)*n) =
      χ⁻¹ n * gaussSum χ ZMod.stdAddChar := by
  have eq (r : Fin q) : (ZMod.finEquiv q r) = (r.val : ZMod q) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact (ZMod.natCast_zmod_val (n:=q+1) r).symm
  have e := hp.fourierTransform_eq_inv_mul_gaussSum (-(n:ZMod q))
  rw [ZMod.dft_apply,neg_neg] at e
  rw [← e, ← (ZMod.finEquiv q).toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro r _
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,eq,mul_neg,neg_neg,smul_eq_mul]
  rw [mul_comm (χ _)]
  congr 1
  have h := ZMod.stdAddChar_coe (N:=q) ((r.val:ℤ)*n)
  push_cast at h ⊢
  rw [h]; congr 1; ring

theorem theta_reciprocity {q : ℕ} [NeZero q] (hq : q ≠ 1) (j : Fin 2)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hj : χ (-1) = (-1:ℂ)^j.val) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ u : ℝ, 0 < u →
      QuadTwist.thetaSeries j (fun n ↦ χ n) u =
        ε * QuadTwist.thetaSeries j (fun n ↦ χ⁻¹ n) (1/(q*u)) := by
  have hq₀ : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  let τ := gaussSum χ ZMod.stdAddChar
  let phase := (-I)^j.val * τ
  refine ⟨phase/(Real.sqrt q:ℝ),?_,?_⟩
  · simp [phase,τ,norm_pow,DirichletCharacter.norm_gaussSum_stdAddChar hp,
      abs_of_nonneg (Real.sqrt_nonneg _),(Real.sqrt_pos.mpr hq₀).ne']
  intro u hu
  let x : ℝ := q*u
  have hx : 0 < x := mul_pos hq₀ hu
  let f := fun n : ℤ ↦ χ n * g j ((n:ℝ)*u)
  let a := fun r : Fin q ↦ (r.val:ℝ)/(q:ℝ)
  choose K hK hP using fun r : Fin q ↦ lattice_poisson j (a r) hx
  let e := (Int.divModEquiv q).symm
  have hrows (r : Fin q) : HasSum (fun k : ℤ ↦ f (e (k,r))) (χ (r.val : ZMod q)*K r) := by
    apply ((hK r).mul_left (χ (r.val : ZMod q))).congr_fun
    intro k
    simp [e,f,Int.divModEquiv_symm_apply,a,x]
    left
    apply congrArg (QuadTwist.gaussianMonomial j)
    field_simp [hq₀.ne']
  have htot : HasSum (fun p : Fin q × ℤ ↦ f (e (p.2,p.1))) (2*raw j χ u) := by
    exact ((Equiv.prodComm (Fin q) ℤ).trans e).hasSum_iff.mpr (bilateral hq j χ hj hu)
  have hsum := (htot.prod_fiberwise hrows).tsum_eq
  rw [tsum_fintype] at hsum
  let v := 1/x
  have hv : 0 < v := by dsimp [v]; positivity
  have hj' : χ⁻¹ (-1) = (-1:ℂ)^j.val := by
    rw [MulChar.inv_apply_eq_inv',hj]; fin_cases j <;> norm_num
  have hp' := (bilateral hq j χ⁻¹ hj' hv).mul_left ((x:ℂ)⁻¹ * phase)
  have hP' := hasSum_sum (s := Finset.univ) fun (r : Fin q) _ ↦
    (hP r).mul_left (χ (r.val : ZMod q))
  have heq := hp'.unique (hP'.congr_fun (fun n ↦ by
    symm
    change _ = (x:ℂ)⁻¹ * phase * (χ⁻¹ n * g j ((n:ℝ)*v))
    simp only [v,div_eq_mul_inv]
    have step (r : Fin q) : χ (r.val : ZMod q) *
        ((x:ℂ)⁻¹ * (-I)^j.val * Complex.exp (2*π*I*(a r)*n) * g j ((n:ℝ)*x⁻¹)) =
        ((x:ℂ)⁻¹ * (-I)^j.val * g j ((n:ℝ)*x⁻¹)) *
          (χ (r.val : ZMod q)*Complex.exp (2*π*I*(a r)*n)) := by ring
    simp_rw [step,← Finset.mul_sum]
    rw [show (∑ r : Fin q, χ (r.val : ZMod q)*Complex.exp (2*π*I*(a r)*n)) =
        χ⁻¹ n * τ from additive_sum hp n]
    dsimp [phase]; ring))
  change (Real.sqrt u:ℂ) * raw j χ u = (phase/(Real.sqrt q:ℝ)) *
    ((Real.sqrt v:ℂ)*raw j χ⁻¹ v)
  rw [hsum] at heq
  have hv' : Real.sqrt v = 1/(Real.sqrt q * Real.sqrt u) := by
    simp [v,x]
  rw [hv']; push_cast
  have hraw : raw j χ u = (x:ℂ)⁻¹ * phase * raw j χ⁻¹ v := by linear_combination -heq/2
  rw [hraw]
  dsimp [x]
  have eqr : (Real.sqrt q : ℂ)^2 = q := by exact_mod_cast Real.sq_sqrt hq₀.le
  have eur : (Real.sqrt u : ℂ)^2 = u := by exact_mod_cast Real.sq_sqrt hu.le
  push_cast
  field_simp [ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq₀).ne',
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu).ne',ofReal_ne_zero.mpr hu.ne']
  ring_nf
  simp [eqr,eur,mul_assoc, (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q:ℂ) ≠ 0)]
  ring

end
end QuadTwistZeroDetect
