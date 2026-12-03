import ShellAggregate
open Finset
namespace Cubefree

noncomputable def prefixCost (B c d z : ℝ) :=
  B*z-z^2-z + c*(B*(16*z^6/3+16*z^5+40*z^4/3-8*z^2/3)
    -64*z^7/7-32*z^6-32*z^5+32*z^3/3-32*z/21)
    + c*d*(B*(z^2+z)-4*z^3/3-2*z^2-2*z/3)

private noncomputable def polyTerm (B c d : ℝ) (i : ℕ) :=
  let a := 2*((i:ℝ)+1)
  (B-a)*(1+c*a^5+c*d*a)

private theorem prefix_identity (B c d : ℝ) (n : ℕ) :
    ∑ i ∈ range n, polyTerm B c d i = prefixCost B c d n := by
  induction n with
  | zero => simp [prefixCost]
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold polyTerm prefixCost
    push_cast
    ring

private theorem trimmed_inverse (r n : ℕ) :
    ∑ i ∈ Ico r n, (1:ℝ)/(2*((i:ℝ)+1))^4 ≤
      min (677/10000) ((1/6+1/(2*((r:ℝ)+1)))/(2*((r:ℝ)+1))^3) := by
  apply le_min
  · apply le_trans _ (reciprocal_even_bound n)
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2) (by intros; positivity)
  · rw [sum_Ico_eq_sum_range]
    let v := 2*((r:ℝ)+1)
    have hv : 0<v := by dsimp [v]; positivity
    cases h : n-r with
    | zero =>
      simp only [range_zero,sum_empty]
      positivity
    | succ k =>
      rw [sum_range_succ']
      have H := reciprocal_from_first k hv (le_refl v)
      have he : ∀ i : ℕ, 2*((((r+(i+1):ℕ):ℝ))+1)=v+2*((i:ℝ)+1) := by
        intro i; dsimp [v]; push_cast; ring
      simp_rw [he]
      simpa [v,add_comm] using H

theorem shell_closed_bound {x h M B : ℝ} (hx : 0<x) (hs : h≤3*x^(2/3:ℝ)) (hm : 8*h≤M)
    (hM : 8000≤M) (hh : 0≤h) (hB : 0<B) (r n : ℕ) (hrn : r≤n)
    (hr : 2*(r:ℝ)<gapFloor M h x) (hn : B≤2*((n:ℝ)+1)) (hnb : 2*(n:ℝ)≤B) :
    let c := coeffFive M h x
    let d := coeffInv M h x
    let v := 2*((r:ℝ)+1)
    ((shell x h M).card:ℝ) ≤ 2+2*(26/25*M-M)/B+
      2*((prefixCost B c d n-prefixCost B c d r)/B+d*min (677/10000) ((1/6+1/v)/v^3)) := by
  let c := coeffFive M h x
  let d := coeffInv M h x
  have mp : 0<M := by linarith
  have hd : 0≤d := by unfold d coeffInv; positivity
  have p := sum_range_add_sum_Ico (polyTerm B c d) hrn
  rw [prefix_identity,prefix_identity] at p
  have term (i : ℕ) :
      weightedCost M h x B (2*((i:ℝ)+1)) ≤ polyTerm B c d i/B+d*(1/(2*((i:ℝ)+1))^4) := by
    let a := 2*((i:ℝ)+1)
    have ha : 0<a := by dsimp [a]; positivity
    change (1-a/B)*((1+c*a^5)*(1+d/a^4)) ≤ (B-a)*(1+c*a^5+c*d*a)/B+d*(1/a^4)
    field_simp
    nlinarith only [mul_nonneg hd ha.le]
  have bound := sum_le_sum (s:=Ico r n) fun i _ => term i
  rw [sum_add_distrib,←sum_div,←mul_sum] at bound
  have p' : ∑ i ∈ Ico r n, polyTerm B c d i=prefixCost B c d n-prefixCost B c d r := by linarith only [p]
  rw [p'] at bound
  have H := shell_sum hx hs hm hM hh hB r n hr hn hnb
  dsimp only
  apply H.trans
  gcongr
  exact bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (trimmed_inverse r n) hd))
end Cubefree

namespace Cubefree
open Finset
private theorem prefix_hi {B c d : ℝ} (n : ℕ) (hn : 2*(n:ℝ)≤B) (hc : 0≤c) (hd : 0≤d) :
    prefixCost B c d n ≤ B^2/4+c*(B^7/84+B^5/3)+c*d*(B^3/12+B) := by
  rw [←prefix_identity]
  have H := even_lattice_bounds n hn
  have eq (i : ℕ) : polyTerm B c d i = (B-2*((i:ℝ)+1))+c*((B-2*((i:ℝ)+1))*(2*((i:ℝ)+1))^5)+c*d*((B-2*((i:ℝ)+1))*(2*((i:ℝ)+1))) := by
    unfold polyTerm
    ring
  simp_rw [eq]
  simp only [sum_add_distrib,←mul_sum]
  exact add_le_add (add_le_add H.1 (mul_le_mul_of_nonneg_left H.2.2 hc))
    (mul_le_mul_of_nonneg_left H.2.1 (mul_nonneg hc hd))

theorem shell_major {x h M B A : ℝ} (hx : 0<x) (hs : h≤3*x^(2/3:ℝ)) (hm : 8*h≤M)
    (hM : 8000≤M) (hh : 0≤h) (hB : 0<B) (hA : 0<A) (ha : A≤gapFloor M h x) :
    let c := coeffFive M h x
    let d := coeffInv M h x
    ((shell x h M).card:ℝ) ≤ 2+2*(26/25*M-M)/B+
      2*(B/4+c*(B^6/84+B^4/3)+c*d*(B^2/12+1)+d*min (677/10000) ((1/6+1/A)/A^3)) := by
  let n := ⌊B/2⌋₊
  let r := min n (⌈A/2⌉₊-1)
  let c := coeffFive M h x
  let d := coeffInv M h x
  have hb := Nat.floor_le (show 0≤B/2 by positivity)
  have hb' := Nat.lt_floor_add_one (B/2)
  have hn : 2*(n:ℝ)≤B := by dsimp [n]; linarith
  have hn' : B≤2*((n:ℝ)+1) := by dsimp [n]; linarith
  have hnz : 0<⌈A/2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hr' : 2*((⌈A/2⌉₊-1:ℕ):ℝ)<A := by
    have he : ⌈A/2⌉₊-1<⌈A/2⌉₊ := by omega
    have := Nat.lt_ceil.mp he
    linarith
  have hr0 : r≤⌈A/2⌉₊-1 := min_le_right .. 
  have hr : 2*(r:ℝ)<gapFloor M h x := by
    have : (r:ℝ)≤(⌈A/2⌉₊-1:ℕ) := by exact_mod_cast hr0
    linarith
  have m : 0<M := by linarith
  have cc : 0≤c := by
    have hp : 0<M/3-2*(26/25)^2*h := by linarith
    have hw : 0≤26/25*M-M := by linarith
    dsimp [c,coeffFive]; positivity
  have dd : 0≤d := by dsimp [d,coeffInv]; positivity
  have ip : 0≤ min (677/10000:ℝ) ((1/6+1/A)/A^3) := le_min (by norm_num) (by positivity)
  dsimp only
  change _ ≤ _+2*(B/4+c*(_)+c*d*_+d*_)
  by_cases he : r=n
  · have e := shell_sum hx hs hm hM hh hB r n hr hn' hn
    rw [he] at e
    simp at e
    exact e.trans (le_add_of_nonneg_right (by positivity))
  have re : r=⌈A/2⌉₊-1 := min_eq_right (by by_contra! hz; exact he (min_eq_left hz.le))
  have av : A≤2*((r:ℝ)+1) := by
    rw [re,Nat.cast_sub (by omega : 1≤⌈A/2⌉₊)]
    push_cast
    linarith [Nat.le_ceil (A/2)]
  have rv : 0<2*((r:ℝ)+1) := by positivity
  have iv : (1/6+1/(2*((r:ℝ)+1)))/(2*((r:ℝ)+1))^3 ≤ (1/6+1/A)/A^3 := by
    gcongr
  have R := shell_closed_bound hx hs hm hM hh hB r n (min_le_left ..) hr hn' hn
  dsimp only at R
  have npos : 0≤prefixCost B c d r := by
    rw [←prefix_identity]
    apply sum_nonneg
    intro i hi
    have hi' := mem_range.mp hi
    have e : i+1≤n := hi'.trans_le (min_le_left ..)
    have e' : (i:ℝ)+1≤n := by exact_mod_cast e
    have e'' : 0≤B-2*((i:ℝ)+1) := by linarith
    unfold polyTerm
    positivity
  have F := prefix_hi n hn cc dd
  have W : (prefixCost B c d n-prefixCost B c d r)/B ≤ B/4+c*(B^6/84+B^4/3)+c*d*(B^2/12+1) := by
    apply (div_le_iff₀ hB).2
    linarith only [F,npos]
  have I := mul_le_mul_of_nonneg_left (min_le_min_left (677/10000:ℝ) iv) dd
  exact R.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add W I) (by norm_num)))
end Cubefree
