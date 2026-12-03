import CompactSieve
import PrimeUpper
import PrimeBudget
import Shell
open Finset
namespace Cubefree.Improved


private noncomputable def multiples (x h : ℝ) (d : ℕ) := (block x h).filter fun n => d∣n

private theorem block_spec {x h : ℝ} (hx : 0≤x) {n : ℕ} (hh : 0≤h) :
    n∈block x h ↔ x<(n:ℝ) ∧ (n:ℝ)≤x+h := by
  unfold block
  rw [mem_Ioc,Nat.floor_lt hx,Nat.le_floor_iff (by linarith)]

private theorem mult_card {x h : ℝ} (hh : 0≤h) (d : ℕ) :
    (multiples x h d).card+⌊x⌋₊/d=⌊x+h⌋₊/d := by
  let A := (Ioc 0 ⌊x⌋₊).filter fun k => d∣k
  let B := multiples x h d
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro i ha hb
    exact (Nat.not_lt_of_ge (mem_Ioc.mp (mem_filter.mp ha).1).2) (mem_Ioc.mp (mem_filter.mp hb).1).1
  have uni : A∪B=(Ioc 0 ⌊x+h⌋₊).filter fun k => d∣k := by
    unfold A B multiples block
    rw [←filter_union,Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono (show x≤x+h by linarith))]
  have e := card_union_of_disjoint dis
  rw [uni,Nat.Ioc_filter_dvd_card_eq_div] at e
  dsimp only [A,B] at e
  rw [Nat.Ioc_filter_dvd_card_eq_div] at e
  omega

private theorem mult_estimate {x h : ℝ} (hx : 0≤x) (hh : 0≤h) {d : ℕ} (hd : 0<d) :
    h/d-1<((multiples x h d).card:ℝ) ∧ ((multiples x h d).card:ℝ)<h/d+1 := by
  have e := mult_card (x:=x) hh d
  rw [←Nat.floor_div_natCast,←Nat.floor_div_natCast] at e
  have E : ((multiples x h d).card:ℝ)+(⌊x/d⌋₊:ℝ)=(⌊(x+h)/d⌋₊:ℝ) := by exact_mod_cast e
  have p : (0:ℝ)<d := by exact_mod_cast hd
  have A := Nat.floor_le (show 0≤x/d by positivity)
  have B := Nat.floor_le (show 0≤(x+h)/d by positivity)
  have C := Nat.lt_floor_add_one (x/d)
  have D := Nat.lt_floor_add_one ((x+h)/d)
  rw [add_div] at B D E
  constructor <;> linarith only [A,B,C,D,E]

private theorem overlap {x h : ℝ} (P : Finset ℕ) (h2 : 2∈P) (h3 : 3∈P) :
    let T := fun p : ℕ => multiples x h (p^3)
    (P.biUnion T).card+(multiples x h 216).card ≤ ∑ p∈P,(T p).card := by
  let T := fun p : ℕ => multiples x h (p^3)
  let Q := (P.erase 2).erase 3
  have e : P=insert 2 (insert 3 Q) := by
    have h : 3∈P.erase 2 := mem_erase.mpr ⟨by decide,h3⟩
    dsimp [Q]; rw [insert_erase h,insert_erase h2]
  have n₂ : 2∉insert 3 Q := by simp [Q]
  have n₃ : 3∉Q := by simp [Q]
  have inc : multiples x h 216 ⊆ T 2 ∩ T 3 := by
    intro n hn
    obtain ⟨hb,hd⟩ := mem_filter.mp hn
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hb,dvd_trans (by decide : 2^3∣216) hd⟩,
      mem_filter.mpr ⟨hb,dvd_trans (by decide : 3^3∣216) hd⟩⟩
  change (P.biUnion T).card+_≤∑ p ∈ P,(T p).card
  rw [e,sum_insert n₂,sum_insert n₃,biUnion_insert,biUnion_insert,←union_assoc]
  have a := card_union_le (T 2 ∪ T 3) (Q.biUnion T)
  have b := card_union_add_card_inter (T 2) (T 3)
  have c := card_le_card inc
  have d := card_biUnion_le (s:=Q) (t:=T)
  omega

private theorem overlap5 {x h : ℝ} (P : Finset ℕ) (h2 : 2∈P) (h3 : 3∈P) (h5 : 5∈P) :
    let T := fun p : ℕ => multiples x h (p^3)
    (P.biUnion T).card+(multiples x h 216).card+(multiples x h 1000).card ≤ ∑ p∈P,(T p).card := by
  let Q := P.erase 5
  let T := fun p : ℕ => multiples x h (p^3)
  have q2 : 2∈Q := mem_erase.mpr ⟨by decide,h2⟩
  have q3 : 3∈Q := mem_erase.mpr ⟨by decide,h3⟩
  have o := overlap (x:=x) (h:=h) Q q2 q3
  change (Q.biUnion T).card+_ ≤ ∑ p∈Q,(T p).card at o
  have inc : multiples x h 1000 ⊆ T 5 ∩ Q.biUnion T := by
    intro n hn
    obtain ⟨hb,dv⟩ := mem_filter.mp hn
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hb,dvd_trans (by decide : 5^3∣1000) dv⟩,
      mem_biUnion.mpr ⟨2,q2,mem_filter.mpr ⟨hb,dvd_trans (by decide : 2^3∣1000) dv⟩⟩⟩
  have c := card_union_add_card_inter (T 5) (Q.biUnion T)
  have d := card_le_card inc
  have eq : P=insert 5 Q := (insert_erase h5).symm
  change (P.biUnion T).card+_+_ ≤ ∑ p∈P,(T p).card
  rw [eq,biUnion_insert,sum_insert (show 5∉Q by simp [Q])]
  omega

theorem small_prime_five {x h H : ℝ} (hx : 0≤x) (hh : 0≤h) (hH : 16384≤H) :
    let P := Nat.primesLE ⌊H⌋₊
    ((P.biUnion fun p => (block x h).filter fun k => p^3∣k).card:ℝ) ≤
    (1748/10000-1/216-1/1000)*h+2509+113/100*H/Real.log H+
       (113/100)*(13/10)*H/(Real.log H)^2+2 := by
  let P := Nat.primesLE ⌊H⌋₊
  have hh' : 3≤⌊H⌋₊ := Nat.le_floor (by linarith : (3:ℝ)≤H)
  have h5 : 5≤⌊H⌋₊ := Nat.le_floor (by linarith : (5:ℝ)≤H)
  have e := overlap5 (x:=x) (h:=h) P
    (Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩) (Nat.mem_primesLE.mpr ⟨hh',Nat.prime_three⟩) (Nat.mem_primesLE.mpr ⟨h5,by decide⟩)
  dsimp only at e
  have E : ((P.biUnion fun p => multiples x h (p^3)).card:ℝ)+(multiples x h 216).card+(multiples x h 1000).card ≤
      ∑ p ∈ P, ((multiples x h (p^3)).card:ℝ) := by exact_mod_cast e
  have cost : ∑ p ∈ P, ((multiples x h (p^3)).card:ℝ) ≤
      h*(∑ p ∈ P, 1/(p:ℝ)^3)+P.card := by
    rw [mul_sum]
    apply le_trans (sum_le_sum (g:=fun p : ℕ => h*(1/(p:ℝ)^3)+1) ?_)
    · simp [sum_add_distrib]
    · intro p hp
      simpa [Nat.cast_pow,div_eq_mul_inv] using
        (mult_estimate hx hh (pow_pos (Nat.prime_of_mem_primesLE hp).pos 3)).2.le
  have cap := mul_le_mul_of_nonneg_left (prime_cube_budget P fun _ hp => Nat.prime_of_mem_primesLE hp).le hh
  have L := (mult_estimate hx hh (by decide : 0<216)).1
  have L5 := (mult_estimate hx hh (by decide : 0<1000)).1
  norm_num only [Nat.cast_ofNat] at L L5
  have G := prime_upper hH
  rw [←Nat.primesLE_card_eq_primeCounting] at G
  change (P.card:ℝ)≤_ at G
  dsimp only
  change ((P.biUnion fun p => multiples x h (p^3)).card:ℝ)≤_
  linarith only [E,cost,cap,L,L5,G]

open _root_.Cubefree.Compact
private noncomputable def hits (x h : ℝ) (p : ℕ) := (block x h).filter fun n => p^3∣n
theorem good_of_bad_five {x h H C : ℝ} (hx : 0≤x) (hh : 0≤h) (hH : 16384≤H) (len : h≤C*scale x)
    (budget : (1748/10000-1/216-1/1000)*h+2509+113/100*H/Real.log H+
      113/100*(13/10)*H/(Real.log H)^2+(bad x h H).card+3≤h) : Good C x := by
  classical
  let P := Nat.primesLE ⌊H⌋₊
  by_contra no
  have sub : block x h ⊆ (P.biUnion (hits x h)) ∪ bad x h H := by
    intro n hn
    have l := (block_spec hx hh).mp hn
    have nf : ¬IsFree n := fun f => no ⟨n,f,l.1,l.2.trans (add_le_add_right len _)⟩
    unfold IsFree at nf
    push Not at nf
    obtain ⟨p,pr,dv⟩ := nf
    by_cases sm : (p:ℝ)≤H
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,Nat.mem_primesLE.mpr ⟨Nat.le_floor sm,pr⟩,mem_filter.mpr ⟨hn,dv⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,p,pr,lt_of_not_ge sm,dv⟩)
  have count := (card_le_card sub).trans (card_union_le ..)
  have cr : ((block x h).card:ℝ)≤(P.biUnion (hits x h)).card+(bad x h H).card := by exact_mod_cast count
  have pi := small_prime_five hx hh hH
  change ((P.biUnion (hits x h)).card:ℝ)≤_ at pi
  have eq : ((block x h).card:ℝ)=(⌊x+h⌋₊:ℝ)-⌊x⌋₊ := by
    unfold block
    rw [Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono (by linarith : x≤x+h))]
  linarith only [pi,eq,budget,cr,Nat.lt_floor_add_one (x+h),Nat.floor_le hx]
end Cubefree.Improved
