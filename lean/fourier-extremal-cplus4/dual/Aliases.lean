import Fibers
import Bridge
open MeasureTheory Real Set FourierTransform
noncomputable section
namespace SplineGap.Dual
def mirror (n i : ℕ) := min i (2*n-1-i)
def base (n : ℕ) (w : ℕ → ℝ) (i : Fin (2*n)) := w (mirror n i) / S (oddMode (mirror n i)/(4*n))^2
theorem mirror_eq (n : ℕ) (i : Fin (2*n)) :
    ((mirror n i = i.val) ∧ (i.val < n)) ∨ ((mirror n i = 2*n-1-i.val) ∧ (n ≤ i.val)) := by
  have := i.isLt
  unfold mirror
  by_cases hi : i.val<n
  · exact Or.inl ⟨min_eq_left (by omega),hi⟩
  · exact Or.inr ⟨min_eq_right (by omega),by omega⟩
theorem mirror_lt (n : ℕ) (i : Fin (2*n)) : mirror n i<n := by
  have := i.isLt
  rcases mirror_eq n i with h|h <;> omega

private theorem sincQuot {a b : ℝ} (ha : 0<a) (ha' : a<1) (hb : b≠0)
    (hs : sin (π*b)^2=sin (π*a)^2) :
    S b^2/S a^2=(a/b)^2 := by
  unfold S
  rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero hb),sinc_of_ne_zero (mul_pos pi_pos ha).ne',div_pow,div_pow,hs]
  have hp := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ha) (by nlinarith [mul_lt_mul_of_pos_left ha' pi_pos])
  field_simp

theorem replica (n : ℕ) [NeZero (2*n)] (w : ℕ → ℝ) (i : Fin (2*n)) (l : ℤ) :
    fiberCoeff (2*n) (base n w) ((Int.divModEquiv (2*n)).symm (l,i)) =
    w (mirror n i) * ((oddMode (mirror n i))/ (2*((l*(2*n:ℕ)+i.val:ℤ):ℝ)+1))^2 := by
  have hn : 0<n := by have := NeZero.ne (2*n); omega
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  let a := oddMode (mirror n i)/(4*n)
  let u := center (2*n) i
  have ha : 0<a := by dsimp [a,oddMode]; positivity
  have ha' : a<1 := by
    apply (div_lt_iff₀ (by positivity)).2
    have h : (mirror n i:ℝ) + 1 ≤ n := by exact_mod_cast (mirror_lt n i)
    unfold oddMode; linarith
  have hu : 0<u := by dsimp [u,center]; positivity
  have hu' : u<1 := by
    dsimp [u,center]; push_cast
    apply (div_lt_iff₀ (by positivity)).2
    have h : (i.val:ℝ)+1≤2*n := by exact_mod_cast i.isLt
    linarith
  have hmirror : u=a ∨ u=1-a := by
    rcases mirror_eq n i with h|h
    · left; dsimp [a,u,center,oddMode]; rw [h.1]; push_cast; field_simp; ring
    · right; dsimp [a,u,center,oddMode]; rw [h.1,Nat.cast_sub (by have := i.isLt; omega),Nat.cast_sub (by omega : 1≤2*n)]
      push_cast; field_simp; ring
  have hnon : u+(l:ℝ)≠0 := by
    rcases le_or_gt 0 l with h|h
    · have h' : (0:ℝ)≤l := by exact_mod_cast h
      linarith
    · have h' : (l:ℝ)≤ -1 := by exact_mod_cast (by omega : l≤ -1)
      linarith
  have sinEq : sin (π*(u+l))^2=sin (π*a)^2 := by
    rw [mul_add,mul_comm π (l:ℝ),sin_add_int_mul_pi,mul_pow,←zpow_natCast,←zpow_mul,mul_comm l, zpow_mul]
    norm_num
    rcases hmirror with h|h
    · rw [h]
    · rw [h,show π*(1-a)=π-π*a by ring,sin_pi_sub]
  have rat := sincQuot ha ha' hnon sinEq
  unfold fiberCoeff
  rw [(Int.divModEquiv (2*n)).apply_symm_apply,Int.divModEquiv_symm_apply]
  change (w (mirror n i)/S a^2)*S _^2 = _
  have hz : (((l*(2*n:ℕ)+i.val:ℤ):ℝ)+1/2)/(↑(2*n:ℕ):ℝ)=u+l := by
    dsimp [u,center]; push_cast; field_simp; ring
  rw [hz,div_mul_eq_mul_div,mul_div_assoc,rat]
  congr 2
  dsimp [a,u,center]; push_cast; field_simp; ring

end SplineGap.Dual
