import ClosedShell
namespace Cubefree
open Finset

/-- Weighted polynomial bound after excluding the first r even gaps. -/
theorem prefix_trim {B c d : ℝ} {r n : ℕ} (hrn : r≤n)
    (hn : 2*(n:ℝ)≤B) (hc : 0≤c) (hd : 0≤d) :
    prefixCost B c d n-prefixCost B c d r ≤
      (B-2*r)^2/4+
      c*(B^7/84+B^5/3-(B-2*r)*(2*r)^6/12)+
      c*d*(B^3/12+B-(r:ℝ)*(r+1)*(B-2*(2*r+1)/3)) := by
  let z : ℝ := n
  let u : ℝ := r
  have rel : u≤z := by dsimp [u,z]; exact_mod_cast hrn
  have zn : 0≤z := Nat.cast_nonneg _
  have un : 0≤u := Nat.cast_nonneg _
  have b0 : 0≤B-2*u := by change 2*z≤B at hn; linarith
  have gap0 : B*z-z^2-z-(B*u-u^2-u) ≤ (B-2*u)^2/4 := by
    nlinarith only [sq_nonneg (B-2*z),rel]
  have hi5 : B*(16*z^6/3+16*z^5+40*z^4/3-8*z^2/3)
      -64*z^7/7-32*z^6-32*z^5+32*z^3/3-32*z/21 ≤ B^7/84+B^5/3 := by
    have e := (even_lattice_bounds n hn).2.2
    let f (i : ℕ) : ℝ := (B-2*((i:ℝ)+1))*(2*((i:ℝ)+1))^5
    have E (k : ℕ) : ∑ i∈range k,f i =
      B*(16*(k:ℝ)^6/3+16*(k:ℝ)^5+40*(k:ℝ)^4/3-8*(k:ℝ)^2/3)
      -64*(k:ℝ)^7/7-32*(k:ℝ)^6-32*(k:ℝ)^5+32*(k:ℝ)^3/3-32*(k:ℝ)/21 := by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ,ih]; dsimp only [f]; push_cast; ring
    exact (E n) ▸ e
  have hi1 : B*(z^2+z)-4*z^3/3-2*z^2-2*z/3 ≤ B^3/12+B := by
    have e := (even_lattice_bounds n hn).2.1
    let f (i : ℕ) : ℝ := (B-2*((i:ℝ)+1))*(2*((i:ℝ)+1))
    have E (k : ℕ) : ∑ i∈range k,f i =
        B*((k:ℝ)^2+k)-4*(k:ℝ)^3/3-2*(k:ℝ)^2-2*(k:ℝ)/3 := by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ,ih]; dsimp only [f]; push_cast; ring
    exact (E n) ▸ e
  have lo5 : (B-2*u)*(2*u)^6/12 ≤
      B*(16*u^6/3+16*u^5+40*u^4/3-8*u^2/3)-64*u^7/7-32*u^6-32*u^5+32*u^3/3-32*u/21 := by
    cases r with
    | zero => norm_num [u]
    | succ r =>
      dsimp only [u] at *
      push_cast at *
      set v := B-2*((r:ℝ)+1) with ev
      have bv : B=v+2*((r:ℝ)+1) := by rw [ev]; ring
      rw [bv]
      apply sub_nonneg.mp
      cases r with
      | zero => push_cast at *; ring_nf; positivity
      | succ r => push_cast at *; ring_nf; positivity
  have L := mul_le_mul_of_nonneg_left (sub_le_sub hi5 lo5) hc
  have D := mul_le_mul_of_nonneg_left hi1 (mul_nonneg hc hd)
  unfold prefixCost
  dsimp only [u,z] at *
  linarith only [gap0,L,D]

theorem shell_trimmed_envelope {x h M B : ℝ} (hx : 0<x) (hs : h≤3*x^(2/3:ℝ))
    (hm : 8*h≤M) (hM : 8000≤M) (hh : 0≤h) (hB : 0<B) {r : ℕ}
    (hr : 2*(r:ℝ)<gapFloor M h x) (hrB : 2*(r:ℝ)≤B) :
    let c := coeffFive M h x
    let d := coeffInv M h x
    let v := 2*((r:ℝ)+1)
    ((shell x h M).card:ℝ) ≤ 2+2*(26/25*M-M)/B+
      2*(((B-2*r)^2/4+c*(B^7/84+B^5/3-(B-2*r)*(2*r)^6/12)+
          c*d*(B^3/12+B-(r:ℝ)*(r+1)*(B-2*(2*r+1)/3)))/B+
          d*min (677/10000) ((1/6+1/v)/v^3)) := by
  let n := ⌊B/2⌋₊
  have hrn : r≤n := Nat.le_floor (by linarith)
  have hnb := Nat.floor_le (show 0≤B/2 by positivity)
  have hbn := Nat.lt_floor_add_one (B/2)
  have l : 2*(n:ℝ)≤B := by dsimp [n]; linarith
  have u : B≤2*((n:ℝ)+1) := by dsimp [n]; linarith
  have cp : 0≤coeffFive M h x := by
    unfold coeffFive
    have s : 0<M/3-2*(26/25)^2*h := by linarith
    have m : 0≤26/25*M-M := by linarith
    positivity
  have dp : 0≤coeffInv M h x := by unfold coeffInv; positivity
  apply (shell_closed_bound hx hs hm hM hh hB r n hrn hr u l).trans
  gcongr
  exact prefix_trim hrn l cp dp
end Cubefree
