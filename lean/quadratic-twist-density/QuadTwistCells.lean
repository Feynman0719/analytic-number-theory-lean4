import QuadTwistConductor
import QuadTwistBridge
import QuadTwistThreeLines

open Finset Set Filter MeasureTheory QuadTwist QuadTwistZeroDetect DirichletCharacter
namespace QuadTwistFinal
noncomputable section
open scoped Classical

def twoSign (k : Fin 8) : ℤ := ZMod.χ₈ (k.val : ZMod 8)
def oddSign (k : Fin 8) : ℤ := ZMod.χ₄ (k.val : ZMod 4)

theorem reciprocal {v n : ℕ} (hv : Odd v) (hn : n ≠ 0) {k : Fin 8} (hk : v%8=k.val) :
    jacobiSym n v = twoSign k ^ n.factorization 2 *
      jacobiSym (oddSign k * v) (ordCompl[2] n) := by
  have ho := (Nat.coprime_ordCompl Nat.prime_two hn).odd_of_left
  have h₈ : ZMod.χ₈ (v:ZMod 8) = twoSign k := by rw [ZMod.χ₈_nat_mod_eight,hk]; rfl
  have h₄ : ZMod.χ₄ (v:ZMod 4) = oddSign k := by
    unfold oddSign
    rw [ZMod.χ₄_nat_mod_four v,ZMod.χ₄_nat_mod_four k.val,← hk,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)]
  conv_lhs => arg 1; rw [← Nat.ordProj_mul_ordCompl_eq_self n 2]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.mul_left,
    jacobiSym.pow_left,jacobiSym.at_two hv,h₈]
  rw [jacobiSym.quadratic_reciprocity' ho hv,qrSign,h₄]

def denom (v : ℕ) := max 1 v
instance den_pos (v : ℕ) : NeZero (denom v) := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))⟩

def cellChar {N : ℕ} (A : DirichletCharacter ℂ N) (v : ℕ) :=
  productChar A.primitiveCharacter (jacobiChar (denom v))

def alpha {N : ℕ} (A : DirichletCharacter ℂ N) (k : Fin 8) (n : ℕ) : ℂ :=
  A.primitiveCharacter n * (twoSign k : ℂ)^n.factorization 2

private theorem alpha_bound {N : ℕ} (A : DirichletCharacter ℂ N) (k : Fin 8) (n : ℕ) :
    ‖alpha A k n‖ ≤ 1 := by
  have h : ‖(twoSign k : ℂ)‖ ≤ 1 := by
    unfold twoSign; rw [ZMod.χ₈_nat_eq_if_mod_eight]; split_ifs <;> norm_num
  rw [alpha,norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_right (A.primitiveCharacter.norm_le_one n) (by positivity)).trans
    (by simpa using (pow_le_one₀ (norm_nonneg _) h : ‖(twoSign k : ℂ)‖ ^ n.factorization 2 ≤ 1))

private theorem theta_ext_pos (j : Fin 2) {c b : ℕ → ℂ} (he : ∀ n : ℕ+, c n = b n) (u : ℝ) :
    thetaSeries j c u = thetaSeries j b u := by
  unfold thetaSeries; congr 1
  exact tsum_congr fun n ↦ congrArg (· * _) (he n)

theorem tail_eq_signed {N : ℕ} (A : DirichletCharacter ℂ N) {v : ℕ}
    (hv : Odd v) {k : Fin 8} (hk : v%8=k.val) (j : Fin 2) (T : ℝ) :
    thetaTailIntegral j (fun n ↦ cellChar A v n) T =
      ∫ u in Ioi T⁻¹, (‖signedTheta j (oddSign k) (alpha A k) v u‖ +
        ‖signedTheta j (oddSign k) (muCoeff (alpha A k)) v u‖)/u := by
  have he (n : ℕ+) : cellChar A v (n:ℕ) = alpha A k n * (jacobiSym (oddSign k*v) (ordCompl[2] (n:ℕ)) : ℂ) := by
    rw [cellChar,productChar_nat,jacobiChar_nat,show denom v=v from max_eq_right hv.pos,
      reciprocal hv n.ne_zero hk,Int.cast_mul,Int.cast_pow,alpha,mul_assoc]
  let c : ℕ → ℂ := fun n ↦ cellChar A v n
  let b := fun n : ℕ ↦ (jacobiSym (oddSign k*v) (ordCompl[2] n) : ℂ)
  have e₁ (u : ℝ) : thetaSeries j c u = signedTheta j (oddSign k) (alpha A k) v u :=
    theta_ext_pos j (b := fun n ↦ alpha A k n * b n) he u
  have e₂ (u : ℝ) : thetaSeries j (muCoeff c) u = signedTheta j (oddSign k) (muCoeff (alpha A k)) v u := by
    apply theta_ext_pos j (b := fun n ↦ muCoeff (alpha A k) n * b n)
    intro n
    change (cellChar A v (n:ℕ)) * _ = (alpha A k n * _) * b n
    rw [he]; dsimp [b]; ring
  change (∫ u in Ioi T⁻¹, (‖thetaSeries j c u‖ + ‖thetaSeries j (muCoeff c) u‖)/u) = _
  simp_rw [e₁,e₂]

local instance conductor_pos {N : ℕ} [NeZero N] (A : DirichletCharacter ℂ N) : NeZero A.conductor := ⟨A.conductor_ne_zero⟩

def cell {N : ℕ} [NeZero N] (A : DirichletCharacter ℂ N) (k : Fin 8) (j : Fin 2)
    (H h : ℝ) (X : ℕ) : Finset ℕ :=
  (Finset.Ioc 1 X).filter fun v ↦ Odd v ∧ v%8=k.val ∧
    (cellChar A v).IsPrimitive ∧ cellChar A v ≠ 1 ∧ cellChar A v (-1) = (-1:ℂ)^j.val ∧
    ∃ ρ : ℂ, 1/2+h ≤ ρ.re ∧ ρ.re ≤ 2 ∧ |ρ.im| ≤ H ∧ (cellChar A v).LFunction ρ = 0

theorem cell_bound {N : ℕ} [NeZero N] (A : DirichletCharacter ℂ N) (k : Fin 8) (j : Fin 2)
    (H : ℝ) {h η : ℝ} (hh : 0<h) (hh' : h<1/2) (hη : 0<η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop,
      ((cell A k j H h X).card:ℝ) ≤ K * (X:ℝ)^(1-h/(3-2*h)+η) := by
  obtain ⟨C,hC,HC⟩ := sum_sq_signedTheta_tail j hη
  obtain ⟨K,hK,HK⟩ := card_bad_primitive_family (ι:=ℕ) H hh hh' hη
    (show 0 ≤ 4*C/η^2 by positivity)
  have hN : (0:ℝ)<N := Nat.cast_pos.mpr (NeZero.pos _)
  let t := fun X : ℕ ↦ Real.sqrt ((N:ℝ)*X)
  have ht : Tendsto t atTop atTop := Real.tendsto_sqrt_atTop.comp
    (Filter.Tendsto.const_mul_atTop hN tendsto_natCast_atTop_atTop)
  refine ⟨K*(N:ℝ)^(1-h/(3-2*h)+η),by positivity,?_⟩
  filter_upwards [ht.eventually HK,eventually_ge_atTop (1:ℕ)] with X HX hX
  have hx : (0:ℝ)<X := Nat.cast_pos.mpr hX
  have hT : 0 < t X := Real.sqrt_pos.mpr (mul_pos hN hx)
  have sq : t X ^ 2 = (N:ℝ)*X := Real.sq_sqrt (by positivity)
  let B := cell A k j H h X
  have sub : B ⊆ Finset.Ioc 0 ⌊t X^2⌋₊ := by
    intro v hv
    have H₁ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1
    rw [sq, ← Nat.cast_mul, Nat.floor_natCast]
    exact Finset.mem_Ioc.mpr ⟨by omega,H₁.2.trans (Nat.le_mul_of_pos_left _ (NeZero.pos N))⟩
  apply QuadTwistThreeLines.card_bad_le_sqrt _ hN.le hx.le
  apply HX B B (fun v ↦ A.conductor * denom v) (fun _ ↦ j) (cellChar A) (by rfl)
  · intro v hv
    obtain ⟨hI,_,_,hp,hn,hj,hz⟩ := Finset.mem_filter.mp hv
    have hi := Finset.mem_Ioc.mp hI
    refine ⟨hp,hn,hj,?_,hz⟩
    rw [sq,show denom v = v from max_eq_right (by omega)]
    exact_mod_cast Nat.mul_le_mul (Nat.le_of_dvd (NeZero.pos _) A.conductor_dvd_level) hi.2
  · let f := fun v ↦ (∫ u in Ioi (t X)⁻¹, (‖signedTheta j (oddSign k) (alpha A k) v u‖ +
        ‖signedTheta j (oddSign k) (muCoeff (alpha A k)) v u‖)/u)^2
    have he : (∑ v ∈ B, thetaTailIntegral j (fun n ↦ cellChar A v n) (t X)^2) = ∑ v ∈ B, f v := by
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨_,ho,hk,_⟩ := Finset.mem_filter.mp hv
      rw [tail_eq_signed A ho hk]
    rw [he]
    exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ sq_nonneg _)).trans
      (HC (oddSign k) _ hT _ _ (alpha_bound A k) (norm_muCoeff_le_one (alpha_bound A k)))

end
end QuadTwistFinal
