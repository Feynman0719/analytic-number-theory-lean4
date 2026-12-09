import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.Tactic

namespace KroneckerClass
noncomputable section
private def fromPeriodic (N : ℕ) [NeZero N] (f : ℕ → ℤ) (per : ∀ n, f (n%N) = f n)
    (one : f 1 = 1) (mul : ∀ m n, f (m*n) = f m*f n)
    (zero : ∀ n, ¬n.Coprime N → f n = 0) : DirichletCharacter ℂ N where
  toFun := fun x ↦ (f x.val : ℂ)
  map_one' := by rw [← Nat.cast_one (R := ZMod N),ZMod.val_natCast,per,one,Int.cast_one]
  map_mul' x y := by rw [ZMod.val_mul,per,mul,Int.cast_mul]
  map_nonunit' x hx := by
    rw [zero,Int.cast_zero]; simpa only [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val] using hx

private def oddLevel (D : ℕ) [NeZero D] : DirichletCharacter ℂ D :=
  fromPeriodic D (fun n ↦ jacobiSym n D)
    (fun n ↦ by rw [Int.natCast_mod,← jacobiSym.mod_left])
    (by simp [jacobiSym.one_left])
    (fun m n ↦ by simp [jacobiSym.mul_left])
    (fun n h ↦ jacobiSym.eq_zero_iff_not_coprime.mpr (by simpa using h))

private def evenValue (m : ℤ) (n : ℕ) : ℤ := if Odd n then jacobiSym m n else 0

private theorem even_period (m : ℤ) (n : ℕ) : evenValue m (n%(4*m.natAbs)) = evenValue m n := by
  have eq : Odd (n % (4*m.natAbs)) ↔ Odd n := by
    simp only [Nat.odd_iff,Nat.mod_mod_of_dvd _ (show 2 ∣ 4*m.natAbs by omega)]
  by_cases hn : Odd n
  · simp [evenValue,hn,eq,(jacobiSym.mod_right m hn).symm]
  · simp [evenValue,hn,eq]

private def evenLevel (m : ℤ) [NeZero (4*m.natAbs)] : DirichletCharacter ℂ (4*m.natAbs) :=
  fromPeriodic _ (evenValue m) (even_period m)
    (by simp [evenValue,jacobiSym.one_right])
    (fun x y ↦ by
      by_cases hx : Odd x <;> by_cases hy : Odd y <;>
        simp [evenValue,Nat.odd_mul,hx,hy]
      exact jacobiSym.mul_right' m (by grind) (by grind))
    (fun n h ↦ by
      by_cases hn : Odd n
      · have h4 : n.Coprime 4 := by simpa using hn.coprime_two_right.pow_right 2
        have h' : ¬ n.Coprime m.natAbs := fun h' ↦ h (Nat.Coprime.mul_right h4 h')
        have hz : n ≠ 0 := by rintro rfl; simp at hn
        let : NeZero n := ⟨hz⟩
        rw [evenValue,ite_eq_left hn,jacobiSym.eq_zero_iff_not_coprime]
        simpa [Int.gcd,Nat.gcd_comm,Nat.Coprime] using h'
      · simp [evenValue,hn])

private theorem odd_apply (D n : ℕ) [NeZero D] : oddLevel D n = (jacobiSym n D : ℂ) := by
  change (jacobiSym ((n:ZMod D).val:ℤ) D:ℂ) = _
  rw [ZMod.val_natCast,Int.natCast_mod,← jacobiSym.mod_left]

private theorem even_apply (m : ℤ) [NeZero (4*m.natAbs)] (n : ℕ) :
    evenLevel m n = (evenValue m n : ℂ) := by
  change (evenValue m ((n:ZMod (4*m.natAbs)).val):ℂ) = _
  rw [ZMod.val_natCast,even_period]

/-- Kronecker symbol at a positive prime, including its supplementary law at two. -/
def primeSymbol (Δ : ℤ) (p : ℕ) [Fact p.Prime] : ℤ :=
  if p = 2 then ZMod.χ₈ (Δ : ZMod 8) else legendreSym p Δ

theorem primeSymbol_trichotomy (Δ : ℤ) (p : ℕ) [Fact p.Prime] :
    primeSymbol Δ p = -1 ∨ primeSymbol Δ p = 0 ∨ primeSymbol Δ p = 1 := by
  unfold primeSymbol
  split_ifs
  · rw [ZMod.χ₈_int_eq_if_mod_eight]; split_ifs <;> simp
  · rw [jacobiSym.legendreSym.to_jacobiSym]
    rcases jacobiSym.trichotomy Δ p with h|h|h <;> simp [h]

theorem exists_discriminant_char (Δ : ℤ) (hneg : Δ < 0) (hΔ : Int.IsFundamentalDiscr Δ) :
    ∃ χ : DirichletCharacter ℂ Δ.natAbs, χ (-1) = -1 ∧
      ∀ (p : ℕ) [Fact p.Prime], χ p = (primeSymbol Δ p : ℂ) := by
  have hsign : (Δ.natAbs : ℤ) = -Δ := Int.ofNat_natAbs_of_nonpos hneg.le
  have hD : Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hneg.ne
  let : NeZero Δ.natAbs := ⟨hD⟩
  rcases hΔ.emod_four_eq_zero_or_one with h4|h4
  · let m := Δ/4
    have he : Δ = 4*m := by dsimp [m]; omega
    have hm : m < 0 := by omega
    have hd : Δ.natAbs = 4*m.natAbs := by rw [he,Int.natAbs_mul]; rfl
    have hm' := Int.ofNat_natAbs_of_nonpos hm.le
    rw [hd]
    let L := 4*m.natAbs
    let : NeZero L := ⟨by dsimp [L]; omega⟩
    let χ := evenLevel m
    have hu : (((L-1:ℕ):ZMod L)) = -1 := by
      have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
      rw [Nat.cast_sub hL, ZMod.natCast_self,Nat.cast_one,zero_sub]
    refine ⟨χ,?_,?_⟩
    · change χ (-1:ZMod L) = -1
      rw [← hu,show χ ((L-1:ℕ):ZMod L) = _ from even_apply m (L-1)]
      have hL : L-1 ≠ 0 := by dsimp [L]; omega
      have ho : Odd (L-1) := Nat.odd_iff.mpr (by dsimp [L]; omega)
      have ht : (L-1)%4 = 3 := by dsimp [L]; omega
      have hone : jacobiSym (m.natAbs:ℤ) (L-1) = 1 := by
        have hy : jacobiSym (4*(m.natAbs:ℤ)) (L-1) = 1 := by
          rw [jacobiSym.mod_left,show 4*(m.natAbs:ℤ) % (↑(L-1):ℤ) = 1 by
            have hv : (L:ℤ) = 4*(m.natAbs:ℤ) := by simp [L]
            have hn : 1 ≤ L := by dsimp [L]; omega
            have hbig : (2:ℤ) < L := by dsimp [L]; omega
            rw [← hv, Nat.cast_sub hn, Nat.cast_one]
            calc
              (L:ℤ)%((L:ℤ)-1) = (((L:ℤ)-1)+1)%((L:ℤ)-1) := by congr 1; ring
              _ = 1 := by rw [Int.add_emod]; simp [Int.emod_eq_of_lt (by norm_num : (0:ℤ)≤1) (by omega : (1:ℤ)<L-1)],jacobiSym.one_left]
        simpa [jacobiSym.mul_left,jacobiSym.at_four ho] using hy
      have hs : m = -(m.natAbs:ℤ) := by omega
      change ((evenValue m (L-1):ℤ):ℂ) = -1
      simp only [evenValue,ite_eq_left ho]
      conv_lhs => arg 1; arg 1; rw [hs]
      rw [jacobiSym.neg _ ho,ZMod.χ₄_nat_three_mod_four ht,hone]; norm_num
    · intro p hp
      rw [show χ p = _ from even_apply m p]
      by_cases h2 : p = 2
      · subst p
        simp only [evenValue,show ¬Odd (2:ℕ) by decide,primeSymbol,↓reduceIte, ZMod.χ₈_int_eq_if_mod_eight, show Δ%2=0 by omega]
      · have ho := hp.out.odd_of_ne_two h2
        simp only [evenValue,ite_eq_left ho,primeSymbol,ite_eq_right h2,jacobiSym.legendreSym.to_jacobiSym]
        exact_mod_cast jacobiSym.div_four_left h4 (Nat.odd_iff.mp ho)
  · let D := Δ.natAbs
    have hd : D%4 = 3 := by dsimp [D]; omega
    have ho := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hd)
    let χ := oddLevel D
    refine ⟨χ,?_,?_⟩
    · have hu : (((D-1:ℕ):ZMod D)) = -1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ D),ZMod.natCast_self,Nat.cast_one,zero_sub]
      change χ (-1:ZMod D) = -1
      rw [← hu,show χ ((D-1:ℕ):ZMod D) = _ from odd_apply D (D-1)]
      have hh : ((D-1:ℕ):ℤ) % D = (-1:ℤ)%D := by
        rw [Nat.cast_sub (by omega : 1 ≤ D),Nat.cast_one,sub_eq_add_neg,Int.add_emod]; simp
      rw [jacobiSym.mod_left' hh,jacobiSym.at_neg_one ho,ZMod.χ₄_nat_three_mod_four hd]; norm_num
    · intro p hp
      rw [show χ p = _ from odd_apply D p]
      by_cases h2 : p = 2
      · subst p
        simp only [primeSymbol,↓reduceIte,Nat.cast_ofNat,jacobiSym.at_two ho]
        have h : (Δ:ZMod 8) = -(D:ZMod 8) := by rw [show (Δ:ℤ) = -(D:ℤ) by dsimp [D]; omega]; push_cast; rfl
        rw [h,neg_eq_neg_one_mul,map_mul,show ZMod.χ₈ (-1:ZMod 8) = 1 by decide,one_mul]
      · have hop := hp.out.odd_of_ne_two h2
        simp only [primeSymbol,ite_eq_right h2,jacobiSym.legendreSym.to_jacobiSym]
        rw [jacobiSym.quadratic_reciprocity' hop ho,qrSign,ZMod.χ₄_nat_three_mod_four hd,
          ← jacobiSym.mul_left,neg_one_mul,show -(D:ℤ) = Δ by dsimp [D]; omega]
end
end KroneckerClass
