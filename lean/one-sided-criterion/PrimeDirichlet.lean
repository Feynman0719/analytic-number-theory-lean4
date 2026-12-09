import PrimeErrorData
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
open Complex DirichletCharacter QuadTwist QuadTwistFinal ArithmeticFunction
open scoped LSeries.notation Classical Topology
namespace OneSided
noncomputable section
variable (d : Nat.Primes) {q : ℕ} [NeZero q]

theorem twist_ne_one (hd : 2 < d.val) (hc : d.val.Coprime q) (χ : DirichletCharacter ℂ q) :
    quadTwist χ d.val ≠ 1 := by
  let A := changeLevel (dvd_mul_right q d.val) χ
  let B := changeLevel (dvd_mul_left d.val q) (jacobiChar d.val)
  have ha : A.conductor ∣ q := by rw [conductor_changeLevel]; exact χ.conductor_dvd_level
  have hb : B.conductor = d.val := (conductor_changeLevel _ _).trans
    (jacobiChar_primitive (d.property.odd_of_ne_two (ne_of_gt hd)) d.property.squarefree)
  intro h
  change A*B = 1 at h
  have eq : A⁻¹=B := by rw [← mul_one A⁻¹,← h,← mul_assoc,inv_mul_cancel,one_mul]
  rw [← conductor_inv,eq,hb] at ha
  have := Nat.eq_one_of_dvd_coprimes hc dvd_rfl ha
  omega

def coeff {N : ℕ} (χ : DirichletCharacter ℂ N) : ℕ → ℂ := ↗χ * ↗vonMangoldt

theorem weight_characters :
    (fun n ↦ (weight d q n:ℂ)) = (q.totient:ℂ)⁻¹ •
      ∑ χ : DirichletCharacter ℂ q, (coeff χ - coeff (quadTwist χ d.val)) := by
  funext n
  have h := sum_characters_eq ℂ (n:ZMod q)
  have he (χ : DirichletCharacter ℂ q) : (coeff χ - coeff (quadTwist χ d.val)) n =
      χ n * (vonMangoldt n:ℂ) * (1 - (jacobiSym n d.val:ℂ)) := by
    simp only [coeff,Pi.sub_apply,Pi.mul_apply,quadTwist,productChar_nat,jacobiChar_nat]; ring
  simp only [Pi.smul_apply,Finset.sum_apply,he,← Finset.sum_mul,h,smul_eq_mul]
  have hφ : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  by_cases hn : (n:ZMod q)=1 <;> simp [weight,hn,field]

theorem weight_series {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (weight d q n:ℂ)) s = (q.totient:ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, (logDeriv (quadTwist χ d.val).LFunction s - logDeriv χ.LFunction s) := by
  have hc {N : ℕ} (χ : DirichletCharacter ℂ N) : LSeriesSummable (coeff χ) s :=
    LSeriesSummable_twist_vonMangoldt χ hs
  have he {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : LSeries (coeff χ) s = - logDeriv χ.LFunction s := by
    rw [coeff,LSeries_twist_vonMangoldt_eq _ hs,logDeriv_apply,deriv_LFunction_eq_deriv_LSeries _ hs,
      LFunction_eq_LSeries _ hs,neg_div]
  rw [weight_characters,LSeries_smul,LSeries_sum (fun χ _ ↦ (hc χ).sub (hc _))]
  congr 1; apply Finset.sum_congr rfl; intro χ _
  rw [LSeries_sub (hc _) (hc _),he,he]; ring

theorem regular_log {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1<s.re) :
    logDeriv χ.LFunction s = logDeriv (entireL χ) s - (if χ=1 then 1/(s-1) else 0) := by
  by_cases h : χ=1
  · subst χ
    have h1 : s ≠ 1 := by intro e; simp [e] at hs
    have hn := (1 : DirichletCharacter ℂ N).LFunction_ne_zero_of_one_le_re (.inr h1) hs.le
    simp only [entireL,ite_true]
    rw [logDeriv_apply,logDeriv_apply,deriv_LFunctionTrivChar₁_apply_of_ne_one N h1]
    rw [LFunctionTrivChar₁,Function.update_of_ne h1]
    change _ = ((s-1)*deriv (LFunction (1:DirichletCharacter ℂ N)) s + _) / ((s-1)*(LFunction (1:DirichletCharacter ℂ N)) s) - _
    field_simp [sub_ne_zero.mpr h1,hn]; ring
  · simp [entireL,h]

theorem weight_series_regular (hd : 2<d.val) (hc : d.val.Coprime q) {s : ℂ} (hs : 1<s.re) :
    LSeries (fun n ↦ (weight d q n:ℂ)) s =
      (q.totient:ℂ)⁻¹ * (regularSum d q s + 1/(s-1)) := by
  rw [weight_series d hs]; congr 1
  have e (χ : DirichletCharacter ℂ q) : logDeriv (quadTwist χ d.val).LFunction s - logDeriv χ.LFunction s =
      (logDeriv (entireL (quadTwist χ d.val)) s - logDeriv (entireL χ) s) + (if χ=1 then 1/(s-1) else 0) := by
    rw [regular_log _ hs,regular_log χ hs,ite_eq_right_iff.mpr (fun e ↦ False.elim (twist_ne_one d hd hc χ e))]
    ring
  simp_rw [e]; simp [regularSum,Finset.sum_add_distrib]
end
end OneSided
