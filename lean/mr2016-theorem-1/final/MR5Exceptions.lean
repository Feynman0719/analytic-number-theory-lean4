import MR5Definitions
import MR4Bounded

noncomputable section
set_option autoImplicit false
open Finset
namespace MR2016

def window (x h : ℝ) := Finset.Icc ⌈x⌉₊ ⌊x+h⌋₊
def deviation (f : ℕ → ℝ) (X h x : ℝ) :=
  intervalSum f x (x+h)/h - intervalSum f X (2*X)/X

lemma window_card {x h : ℝ} (xn : 0≤x) (h1 : 1≤h) :
    |((window x h).card:ℝ)-h|≤1 := by
  have l := Nat.le_ceil x
  have u := Nat.ceil_lt_add_one xn
  have v := Nat.lt_floor_add_one (x+h)
  have w := Nat.floor_le (by linarith : 0≤x+h)
  have ok : ⌈x⌉₊ ≤ ⌊x+h⌋₊+1 := by
    exact_mod_cast (by push_cast; linarith : (⌈x⌉₊:ℝ)≤((⌊x+h⌋₊+1:ℕ):ℝ))
  rw [window,Nat.card_Icc,Nat.cast_sub ok,Nat.cast_add_one,abs_le]
  constructor <;> linarith

lemma indicator_error (S : Finset ℕ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ)
    (hb : ∀ n ∈ S, |f n|≤1) :
    |(∑ n ∈ S, f n)-(∑ n ∈ S, sift B f n)| ≤ (S.card:ℝ)-(∑ n ∈ S,sift B (fun _ => 1) n) := by
  rw [←Finset.sum_sub_distrib,show (S.card:ℝ)=∑ _n ∈ S,(1:ℝ) by simp,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro n hn
  by_cases yes : meetsBlocks B n=true
  · simp [sift,yes]
  · simpa [sift,yes] using hb n hn

def omitted (X : ℝ) (B : List (ℝ × ℝ)) : ℝ :=
  ((dyadicNaturals X).card:ℝ)-intervalSum (sift B (fun _ => 1)) X (2*X)

theorem unsift_deviation (X h x : ℝ) (h1 : 1≤h) (hx : h≤X) (xx : X≤x)
    (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (hb : ∀ n : ℕ, 0<n → |f n|≤1) :
    |deviation f X h x| ≤ |deviation (sift B f) X h x| + |deviation (sift B (fun _ => 1)) X h x| +
      2*omitted X B/X+2/h := by
  have xp : 0<X := by linarith
  have hp : 0<h := by linarith
  let S := window x h
  let W := dyadicNaturals X
  have a := indicator_error S B f (fun n hn => hb n (Nat.cast_pos.mp (by
    have := (Finset.mem_Icc.mp hn).1; exact (xp.trans_le xx).trans_le ((Nat.le_ceil x).trans (Nat.cast_le.mpr this)))))
  have b := indicator_error W B f (fun n hn => hb n (Nat.cast_pos.mp (xp.trans_le ((mem_dyadic _ xp.le n).mp hn).1)))
  change |intervalSum f x (x+h)-intervalSum (sift B f) x (x+h)| ≤ (S.card:ℝ)-intervalSum (sift B (fun _ => 1)) x (x+h) at a
  change |intervalSum f X (2*X)-intervalSum (sift B f) X (2*X)| ≤ omitted X B at b
  have short := div_le_div_of_nonneg_right a hp.le
  have long := div_le_div_of_nonneg_right b xp.le
  have c := window_card (by linarith : 0≤x) h1
  have d := window_card xp.le (h1.trans hx)
  rw [show window X X=W by dsimp [W,window,dyadicNaturals]; rw [two_mul]] at d
  have sC : (S.card:ℝ)/h≤1+1/h := by rw [div_le_iff₀ hp,add_mul,one_mul,div_mul_cancel₀ _ hp.ne']; exact (by dsimp [S]; linarith [(abs_le.mp c).2])
  have wC : 1-1/X≤(W.card:ℝ)/X := by rw [le_div_iff₀ xp,sub_mul,one_mul,div_mul_cancel₀ _ xp.ne']; linarith [(abs_le.mp d).1]
  have inv := one_div_le_one_div_of_le hp hx
  have ss := abs_le.mp (show |(intervalSum f x (x+h)-intervalSum (sift B f) x (x+h))/h|≤_ by simpa only [abs_div,abs_of_pos hp] using short)
  have ww := abs_le.mp (show |(intervalSum f X (2*X)-intervalSum (sift B f) X (2*X))/X|≤_ by simpa only [abs_div,abs_of_pos xp] using long)
  dsimp [omitted] at ww ⊢
  unfold deviation
  rw [abs_le]
  have z := abs_le.mp (le_refl |deviation (sift B f) X h x|)
  have v := abs_le.mp (le_refl |deviation (sift B (fun _ => 1)) X h x|)
  unfold deviation at z v
  dsimp only [W] at wC
  simp only [sub_div] at ww ss
  rw [mul_sub,sub_div,mul_div_assoc,mul_div_assoc,show 2/h=2*(1/h) by ring]
  constructor <;> linarith only [ss.1,ss.2,ww.1,ww.2,sC,wC,inv,z.1,z.2,v.1,v.2]

end MR2016
