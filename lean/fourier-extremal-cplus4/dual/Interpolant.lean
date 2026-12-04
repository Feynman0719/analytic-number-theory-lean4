import Bridge
open Real Set
noncomputable section
namespace SplineGap.Dual
def interpolate (f : ℤ → ℝ) (v : ℝ) :=
  (1-Int.fract v)*f ⌊v⌋ + Int.fract v*f (⌊v⌋+1)

theorem interpolateCell (f : ℤ → ℝ) {v : ℝ} {i : ℤ} (h : (i:ℝ)≤v) (h' : v≤(i:ℝ)+1) :
    interpolate f v = (1-(v-i))*f i+(v-i)*f (i+1) := by
  rcases h'.eq_or_lt with e|e
  · rw [e,show (i:ℝ)+1=((i+1:ℤ):ℝ) by push_cast; ring]
    simp [interpolate]
  · have eqf := Int.floor_eq_iff.mpr ⟨h,e⟩
    simp [interpolate,Int.fract,eqf]

theorem interpolateReflect {f : ℤ → ℝ} (he : ∀ z,f (-z)=f z) (v : ℝ) :
    interpolate f (-v)=interpolate f v := by
  let z := ⌊v⌋
  have hlo : (z:ℝ)≤v := Int.floor_le _
  have hhi : v≤(z:ℝ)+1 := (Int.lt_floor_add_one _).le
  rw [interpolateCell f (i := - (z+1)) (by push_cast; linarith) (by push_cast; linarith),
    interpolateCell f hlo hhi,show -(z+1)+1= -z by omega,he,he]
  push_cast; ring

theorem interpolateShift {f : ℤ → ℝ} {s : ℤ} {c : ℝ} (he : ∀ z,f (z+s)=c*f z) (v : ℝ) :
    interpolate f (v+s)=c*interpolate f v := by
  unfold interpolate
  rw [Int.fract_add_intCast,Int.floor_add_intCast,he,show ⌊v⌋+s+1=⌊v⌋+1+s by omega,he]
  ring

theorem interpolatePolygon {n : ℕ} (hn : 0<n) (f : ℤ → ℝ)
    (he : ∀ z,f (-z)=f z)
    (hs : ∀ z k : ℤ, f (z+2*n*k)=(-1:ℝ)^k*f z) (y : ℝ) :
    interpolate f (2*(n:ℝ)*y) = polygon n (fun j => f j) y := by
  let z := round y
  let a := y-(z:ℝ)
  let u := folded y
  let j := idx n u
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hu : 0≤u := abs_nonneg _
  have hu' : u≤1/2 := abs_sub_round _
  have hj : (j:ℝ)≤2*n*u := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
  have hj' : 2*(n:ℝ)*u≤(j:ℝ)+1 := by
    dsimp [j,idx]
    rw [Nat.cast_min,←min_add_add_right]
    apply le_min (Nat.lt_floor_add_one _).le
    rw [Nat.cast_sub (by omega : 1≤n)]
    push_cast; nlinarith only [mul_le_mul_of_nonneg_left hu' hn'.le]
  have shift : 2*(n:ℝ)*y=2*n*a+((2*(n:ℤ)*z:ℤ):ℝ) := by dsimp [a]; push_cast; ring
  rw [shift,interpolateShift (fun m => hs m z)]
  have fold : interpolate f (2*(n:ℝ)*a) = interpolate f (2*n*u) := by
    change _ = interpolate f (2*n*|a|)
    rcases le_or_gt 0 a with ha|ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_neg ha,mul_neg,interpolateReflect he]
  rw [fold,interpolateCell f (i := j) (by exact_mod_cast hj) (by exact_mod_cast hj')]
  unfold polygon cellValue
  push_cast; rfl
end SplineGap.Dual
