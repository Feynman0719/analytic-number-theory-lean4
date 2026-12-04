import TailWitness
import TailCell
open Real Set
noncomputable section
namespace PrimeTail

def Segment (a l r : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ L R : ℝ, ∀ x ∈ Icc l r, f x = L*exp (-a*(x-l)) + R*exp (a*(x-r))

theorem segment_add {a l r : ℝ} {f g : ℝ → ℝ} (hf : Segment a l r f) (hg : Segment a l r g) :
    Segment a l r (fun x => f x+g x) := by
  obtain ⟨L,R,h⟩ := hf
  obtain ⟨L',R',h'⟩ := hg
  exact ⟨L+L',R+R',fun x hx => by dsimp only; rw [h _ hx,h' _ hx]; ring⟩

theorem segment_mul {a l r : ℝ} {f : ℝ → ℝ} (hf : Segment a l r f) (c : ℝ) :
    Segment a l r (fun x => c*f x) := by
  obtain ⟨L,R,h⟩ := hf
  exact ⟨c*L,c*R,fun x hx => by dsimp only; rw [h _ hx]; ring⟩

theorem green_on_right {a z l x : ℝ} (hz : z ≤ l) (hx : l ≤ x) :
    green a (x-z) = green a (l-z)*exp (-a*(x-l)) := by
  rw [green,green,abs_of_nonneg (sub_nonneg.mpr (hz.trans hx)),abs_of_nonneg (sub_nonneg.mpr hz),
    ← exp_add]
  congr 1
  ring

theorem green_segment (a l r z : ℝ) (hz : z ≤ l ∨ r ≤ z) :
    Segment a l r (fun x => green a (x-z)) := by
  rcases hz with h|h
  · exact ⟨green a (l-z),0,fun x hx => by simpa using green_on_right h hx.1⟩
  · refine ⟨0,green a (r-z),fun x hx => ?_⟩
    simp only [zero_mul,zero_add,green,abs_of_nonpos (sub_nonpos.mpr (hx.2.trans h)),
      abs_of_nonpos (sub_nonpos.mpr h),← exp_add]
    congr 1
    ring

theorem raw_segment (a h : ℝ) (hh : 0≤h) (cs : List ℤ) (n j : ℕ) :
    Segment a (j*h) ((j+1:ℕ)*h) (raw a h cs n) := by
  induction cs generalizing n with
  | nil => exact ⟨0,0,fun _ _ => by simp [raw,weighted]⟩
  | cons c cs ih =>
    apply segment_add _ (ih (n+1))
    apply segment_mul
    unfold pairG
    apply segment_add
    · apply green_segment
      rcases le_or_gt n j with hn|hn
      · exact Or.inl (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hh)
      · exact Or.inr (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hh)
    · simp_rw [← sub_neg_eq_add _ ((n:ℝ)*h)]
      exact green_segment a _ _ _ (Or.inl ((neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hh)).trans (mul_nonneg (Nat.cast_nonneg _) hh)))

theorem segment_lower {a r h l B : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hr : 0 < r)
    (hr1 : r<1) (hh : h = step a r) (hB : 0≤B)
    (hs : Segment a l (l+h) f)
    (h0 : B*(1+r^2)/(2*r) ≤ f l) (h1 : B*(1+r^2)/(2*r) ≤ f (l+h))
    (x : ℝ) (hx : x ∈ Icc l (l+h)) : B ≤ f x := by
  have hhpos : 0<h := hh ▸ step_pos ha hr hr1
  have he : exp (-a*h) = r^2 := by
    have H := grid_green ha hr hr1 1
    simpa [green,← hh,abs_of_pos hhpos] using H
  obtain ⟨L,R,H⟩ := hs
  rw [H _ ⟨le_rfl,by linarith⟩] at h0
  rw [H _ ⟨by linarith,le_rfl⟩] at h1
  rw [H _ hx]
  let z := exp (-a*(x-l))
  have hfactor : exp (a*(x-(l+h))) = r^2/z := by
    rw [← he,← Real.exp_sub]
    congr 1
    ring
  rw [hfactor]
  have hz : r^2 ≤ z := by rw [← he]; apply exp_le_exp.mpr; nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx.2)]
  have hz1 : z ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hx.1))
  have H0 : B*(1+r^2)/(2*r) ≤ L+R*r^2 := by
    simpa [show l-(l+h) = -h by ring,mul_neg,← neg_mul,he] using h0
  have H1 : B*(1+r^2)/(2*r) ≤ L*r^2+R := by simpa [← neg_mul,he] using h1
  simpa [z,div_eq_mul_inv,mul_assoc] using cell_interpolation hr hr1 hz hz1 hB H0 H1

theorem raw_tail (a h : ℝ) (hh : 0≤h) (cs : List ℤ) (n : ℕ) (x l : ℝ)
    (hl : 0≤l) (hx : l≤x) (hz : ∀ k, n ≤ k → k < n+cs.length → (k:ℝ)*h ≤ l) :
    raw a h cs n x = raw a h cs n l * exp (-a*(x-l)) := by
  induction cs generalizing n with
  | nil => simp [raw,weighted]
  | cons c cs ih =>
    rw [raw_cons,raw_cons,ih _ (fun k hk hu => hz _ (by omega) (by simp; omega))]
    have hn := hz n le_rfl (by simp)
    have hm : -((n:ℝ)*h) ≤ l := by have := mul_nonneg (Nat.cast_nonneg n (α := ℝ)) hh; linarith
    simp only [pairG,← sub_neg_eq_add _ ((n:ℝ)*h)]
    rw [green_on_right hn hx,green_on_right hm hx]
    ring
end PrimeTail
