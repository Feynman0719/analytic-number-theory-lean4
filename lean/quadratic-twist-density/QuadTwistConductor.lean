import QuadTwistZeroDetect
import QuadTwistPV
import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace QuadTwistFinal
open DirichletCharacter QuadTwist
noncomputable section

def productChar {m n : ℕ} (A : DirichletCharacter ℂ m) (B : DirichletCharacter ℂ n) :
    DirichletCharacter ℂ (m*n) :=
  changeLevel (dvd_mul_right m n) A * changeLevel (dvd_mul_left n m) B

def quadTwist {N : ℕ} (ξ : DirichletCharacter ℂ N) (d : ℕ) [NeZero d] :=
  productChar ξ (jacobiChar d)

theorem jacobiChar_nat (d : ℕ) [NeZero d] (n : ℕ) :
    jacobiChar d n = (jacobiSym n d : ℂ) := by
  change (jacobiSym ((n:ZMod d).val : ℤ) d : ℂ) = _
  rw [ZMod.val_natCast,Int.natCast_mod, ← jacobiSym.mod_left]

private theorem lift_nat {m n : ℕ} (hd : m ∣ n) (A : DirichletCharacter ℂ m) {k : ℕ}
    (hk : k.Coprime n) : changeLevel hd A k = A k := by
  simpa using A.changeLevel_eq_cast_of_dvd' hd (Nat.isCoprime_iff_coprime.mpr hk)

theorem productChar_nat {m n : ℕ} (A : DirichletCharacter ℂ m) (B : DirichletCharacter ℂ n)
    (k : ℕ) : productChar A B k = A k * B k := by
  by_cases h : k.Coprime (m*n)
  · change changeLevel (dvd_mul_right m n) A k * changeLevel (dvd_mul_left n m) B k = _
    rw [lift_nat _ _ h,lift_nat _ _ h]
  · have zero {l : ℕ} (C : DirichletCharacter ℂ l) (hh : ¬k.Coprime l) : C k = 0 := by
      simpa using (C.apply_eq_zero_iff (k:ℤ)).mpr (fun h ↦ hh (Nat.isCoprime_iff_coprime.mp h))
    rw [zero _ h]
    rw [Nat.coprime_mul_iff_right,not_and_or] at h
    rcases h with ha|hb
    · simp [zero A ha]
    · simp [zero B hb]

theorem productChar_primitive {m n : ℕ} [NeZero m] [NeZero n]
    {A : DirichletCharacter ℂ m} {B : DirichletCharacter ℂ n}
    (hA : A.IsPrimitive) (hB : B.IsPrimitive) (hc : m.Coprime n) :
    (productChar A B).IsPrimitive := by
  let U := changeLevel (dvd_mul_right m n) A
  let V := changeLevel (dvd_mul_left n m) B
  let P := U*V
  have hu : U.conductor = m := (conductor_changeLevel A _).trans hA
  have hv : V.conductor = n := (conductor_changeLevel B _).trans hB
  have left : m ∣ P.conductor*n := by
    have h := conductor_mul_dvd_lcm_conductor P V⁻¹
    rw [show P*V⁻¹ = U by dsimp [P]; group,hu,conductor_inv,hv] at h
    exact h.trans (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))
  have right : n ∣ P.conductor*m := by
    have h := conductor_mul_dvd_lcm_conductor P U⁻¹
    rw [show P*U⁻¹ = V by dsimp [P]; rw [mul_comm U V,mul_inv_cancel_right],hv,conductor_inv,hu] at h
    exact h.trans (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))
  exact Nat.dvd_antisymm P.conductor_dvd_level (hc.mul_dvd_of_dvd_of_dvd
    (hc.dvd_of_dvd_mul_right left) (hc.symm.dvd_of_dvd_mul_right right))

theorem zero_of_lift {m n : ℕ} [NeZero m] [NeZero n] (hd : m ∣ n)
    {χ : DirichletCharacter ℂ m} (hn : χ ≠ 1) {s : ℂ} (hs : 0 < s.re)
    (hz : (changeLevel hd χ).LFunction s = 0) : χ.LFunction s = 0 := by
  rw [LFunction_changeLevel hd χ (.inl hn)] at hz
  apply (mul_eq_zero.mp hz).resolve_right
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  apply sub_ne_zero.mpr
  intro e
  have hh : ‖χ p * (p:ℂ)^(-s)‖ < 1 := by
    rw [norm_mul,Complex.norm_natCast_cpow_of_pos pp.pos,Complex.neg_re]
    have h := Real.rpow_lt_one_of_one_lt_of_neg (show (1:ℝ) < p by exact_mod_cast pp.one_lt)
      (neg_lt_zero.mpr hs)
    simpa using (mul_le_mul_of_nonneg_right (χ.norm_le_one p) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_lt
      (by simpa using h)
  rw [← e,norm_one] at hh
  exact lt_irrefl _ hh

def baseChar {N r : ℕ} [NeZero r] (hr : r ∣ N) (ξ : DirichletCharacter ℂ N) :=
  ξ * changeLevel hr (jacobiChar r)

theorem split_lift {N r v : ℕ} [NeZero N] [NeZero r] [NeZero v] (hr : r ∣ N)
    (ξ : DirichletCharacter ℂ N) :
    let A := baseChar hr ξ
    quadTwist ξ (r*v) = changeLevel
      (dvd_trans (Nat.mul_dvd_mul A.conductor_dvd_level (dvd_refl v))
        (show N*v ∣ N*(r*v) by exact ⟨r,by ring⟩))
      (productChar A.primitiveCharacter (jacobiChar v)) := by
  dsimp only
  let A := baseChar hr ξ
  have hdiv : A.conductor*v ∣ N*(r*v) := dvd_trans (Nat.mul_dvd_mul A.conductor_dvd_level (dvd_refl v))
    ⟨r,by ring⟩
  apply MulChar.ext
  intro x
  let k := (x : ZMod (N*(r*v))).val
  have he : (k:ZMod (N*(r*v))) = x := ZMod.natCast_zmod_val _
  have hk : k.Coprime (N*(r*v)) := (ZMod.isUnit_iff_coprime k _).mp (he ▸ x.isUnit)
  have hkN := (Nat.coprime_mul_iff_right.mp hk).1
  rw [← he]
  change productChar ξ (jacobiChar (r*v)) k =
    changeLevel hdiv (productChar A.primitiveCharacter (jacobiChar v)) k
  rw [lift_nat hdiv _ hk,productChar_nat,productChar_nat,jacobiChar_nat,jacobiChar_nat,
    jacobiSym.mul_right' _ (NeZero.ne r) (NeZero.ne v),Int.cast_mul]
  have hc := A.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hkN)
  simp only [Int.cast_natCast] at hc
  rw [hc]
  change _ = (ξ k * changeLevel hr (jacobiChar r) k) * _
  rw [lift_nat hr _ hkN,jacobiChar_nat,mul_assoc]

end
end QuadTwistFinal
