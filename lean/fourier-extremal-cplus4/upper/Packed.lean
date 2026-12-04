import RationalCheck
import Mathlib.Data.Int.Bitwise
set_option maxRecDepth 40000
set_option exponentiation.threshold 10000
namespace SplineGap
def pack (bits : ℕ) (j : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::p => let v := pack bits j p; a+j*v+(v <<< bits)

private theorem packReal (p : List ℤ) (bits : ℕ) (j : ℤ) :
    (pack bits j p:ℝ) = zval p ((2:ℝ)^bits+j) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [pack,zval,Int.shiftLeft_eq,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,ih]
    ring
private theorem packStep (p : List ℤ) (a : ℤ) (n : ℕ) :
    pack n 0 (a::p) = a+(2:ℤ)^n*pack n 0 p := by simp [pack,Int.shiftLeft_eq,mul_comm]

private theorem packZero (p : List ℤ) (n : ℕ) (h : zabsSum p < 2^n) (hz : pack n 0 p=0) : zabsSum p=0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [packStep] at hz
    change a.natAbs + zabsSum p < 2^n at h
    have hd : (2:ℤ)^n ∣ a := ⟨-pack n 0 p,by linarith⟩
    have ha : a=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simp; omega)
    subst a
    simp at hz
    change Int.natAbs 0 + zabsSum p = 0
    simp [ih (by omega) hz]
private theorem packSizeEq (p q : List ℤ) (n : ℕ)
    (h : zabsSum p + zabsSum q < 2^n) (he : pack n 0 p=pack n 0 q) :
    zabsSum p=zabsSum q := by
  induction p generalizing q with
  | nil => exact (packZero q n (by simpa [zabsSum] using h) he.symm).symm
  | cons a p ih =>
    cases q with
    | nil => exact packZero _ n (by simpa [zabsSum] using h) he
    | cons b q =>
      rw [packStep,packStep] at he
      change (a.natAbs+zabsSum p)+(b.natAbs+zabsSum q)<2^n at h
      have hd : (2:ℤ)^n ∣ a-b := ⟨pack n 0 q-pack n 0 p,by linarith⟩
      have hl : (a-b).natAbs < ((2:ℤ)^n).natAbs := by
        have t := Int.natAbs_add_le a (-b)
        simp only [Int.natAbs_neg,←sub_eq_add_neg] at t
        simp
        omega
      have hab := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hl
      have e : a=b := by omega
      subst b
      have ht : pack n 0 p = pack n 0 q := by simpa [add_right_inj] using he
      change a.natAbs+zabsSum p=a.natAbs+zabsSum q
      rw [ih q (by omega) ht]

private theorem sizeAdd (p q : List ℤ) : zabsSum (zadd p q) ≤ zabsSum p+zabsSum q := by
  induction p generalizing q with
  | nil => simp [zadd,zabsSum]
  | cons a p ih =>
    cases q with
    | nil => simp [zadd,zabsSum]
    | cons b q =>
      change (a+b).natAbs+zabsSum (zadd p q) ≤ (a.natAbs+zabsSum p)+(b.natAbs+zabsSum q)
      have h := ih q
      have t := Int.natAbs_add_le a b
      omega
private theorem sizeC (p : List ℤ) (a : ℤ) : zabsSum (zmulC a p) = a.natAbs * zabsSum p := by
  induction p with
  | nil => simp [zmulC,zabsSum]
  | cons b p ih =>
    change (a*b).natAbs+zabsSum (zmulC a p)=a.natAbs*(b.natAbs+zabsSum p)
    rw [ih,Int.natAbs_mul,Nat.mul_add]
private theorem sizeMul (p q : List ℤ) : zabsSum (zmul p q) ≤ zabsSum p*zabsSum q := by
  induction p with
  | nil => simp [zmul,zabsSum]
  | cons a p ih =>
    apply (sizeAdd _ _).trans
    simp only [sizeC]
    change a.natAbs*zabsSum q+(0+zabsSum (zmul p q)) ≤ (a.natAbs+zabsSum p)*zabsSum q
    rw [zero_add,add_mul]
    omega
private theorem sizeComp (p q : List ℤ) :
    zabsSum (zcomp q p) ≤ zabsSum p*(zabsSum q+1)^p.length := by
  induction p with
  | nil => simp [zcomp,zabsSum]
  | cons a p ih =>
    apply (sizeAdd _ _).trans
    have h := (sizeMul q (zcomp q p)).trans (Nat.mul_le_mul_left _ ih)
    change a.natAbs + 0 + zabsSum (zmul q (zcomp q p)) ≤ (a.natAbs+zabsSum p)*(zabsSum q+1)^(p.length+1)
    have hp : 1≤(zabsSum q+1)^(p.length+1) := Nat.one_le_pow _ _ (by omega)
    have ha := Nat.mul_le_mul_left a.natAbs hp
    rw [add_zero]
    calc
      _ ≤ a.natAbs*(zabsSum q+1)^(p.length+1)+zabsSum q*(zabsSum p*(zabsSum q+1)^p.length) := by omega
      _ ≤ _ := by rw [add_mul, pow_succ]; nlinarith only [Nat.zero_le (zabsSum p*(zabsSum q+1)^p.length)]
private theorem sizeScale (p : List ℤ) (d : ℕ) :
    zabsSum (zscaleVar 48 d p) ≤ zabsSum p*48^d := by
  induction p generalizing d with
  | nil => simp [zscaleVar,zabsSum]
  | cons a p ih =>
    rw [zscaleVar]
    change (a*(48:ℤ)^d).natAbs+zabsSum (zscaleVar 48 (d-1) p) ≤ (a.natAbs+zabsSum p)*48^d
    rw [Int.natAbs_mul,Int.natAbs_pow,add_mul]
    apply Nat.add_le_add_left
    exact (ih (d-1)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
private theorem scaleLength (p : List ℤ) (d : ℕ) : (zscaleVar 48 d p).length = p.length := by
  induction p generalizing d with
  | nil => simp [zscaleVar]
  | cons a p ih => rw [zscaleVar,List.length_cons,List.length_cons,ih]
def patchSize (p : List ℤ) (j : ℕ) := zabsSum p*48^328*(j+2)^p.length
private theorem patchSizeSpec (p : List ℤ) (j : ℕ) : zabsSum (patch j p) ≤ patchSize p j := by
  have h := sizeComp (zscaleVar 48 328 p) [(j:ℤ),1]
  rw [scaleLength] at h
  apply h.trans
  have hj : zabsSum [(j:ℤ),1]+1=j+2 := by simp [zabsSum]
  rw [hj]
  exact Nat.mul_le_mul_right _ (sizeScale p 328)

def sizeBudget (j : ℕ) (num den a e : List ℤ) :=
  precisionZ.natAbs*patchSize num j + sNorm.natAbs*zabsSum a*patchSize den j + zabsSum e

theorem residualPacked (bits j : ℕ) (num den a e : List ℤ)
    (small : sizeBudget j num den a e < 2^bits)
    (identity : precisionZ*pack bits j (zscaleVar 48 328 num) -
      sNorm*pack bits 0 a*pack bits j (zscaleVar 48 328 den) = pack bits 0 e)
    (err : (zabsSum e:ℤ)*10^33 ≤ precisionZ*sNorm*(48^2+(j:ℤ)^2)^164) :
    (zabsSum (residual j num den a):ℤ)*10^33 ≤ precisionZ*sNorm*(48^2+(j:ℤ)^2)^164 := by
  suffices he : zabsSum (residual j num den a) = zabsSum e by rw [he]; exact err
  apply packSizeEq _ _ bits
  · apply lt_of_le_of_lt _ small
    apply Nat.add_le_add_right
    apply (sizeAdd _ _).trans
    rw [sizeC,sizeC,Int.natAbs_neg]
    apply Nat.add_le_add (Nat.mul_le_mul_left _ (patchSizeSpec _ _))
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((sizeMul _ _).trans (Nat.mul_le_mul_left _ (patchSizeSpec _ _)))
  · have h := congrArg (fun z : ℤ => (z:ℝ)) identity
    push_cast at h
    apply Int.cast_injective (α := ℝ)
    rw [packReal,packReal,residual,zaddSpec,zmulCSpec,zmulCSpec,zmulSpec,patch,zcompSpec,patch,zcompSpec]
    simp only [zval,Int.cast_one,Int.cast_zero,mul_zero,add_zero,mul_one,Int.cast_neg]
    simp only [packReal,Int.cast_zero,add_zero] at h
    simp only [Int.cast_natCast] at h ⊢
    simpa only [add_comm (j:ℝ),sub_eq_add_neg,neg_mul,mul_assoc] using h
end SplineGap
