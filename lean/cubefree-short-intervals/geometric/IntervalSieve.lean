import PrimeUpper
import PrimeBudget
import Shell
open Finset
namespace Cubefree

noncomputable def block (x h : ℝ) := Ioc ⌊x⌋₊ ⌊x+h⌋₊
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

theorem small_prime_count {x h H : ℝ} (hx : 0≤x) (hh : 0≤h) (hH : 16384≤H) :
    let P := Nat.primesLE ⌊H⌋₊
    ((P.biUnion fun p => (block x h).filter fun k => p^3∣k).card:ℝ) ≤
    (1748/10000-1/216)*h+2509+113/100*H/Real.log H+
       (113/100)*(13/10)*H/(Real.log H)^2+1 := by
  let P := Nat.primesLE ⌊H⌋₊
  have hh' : 3≤⌊H⌋₊ := Nat.le_floor (by linarith : (3:ℝ)≤H)
  have e := overlap (x:=x) (h:=h) P
    (Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩) (Nat.mem_primesLE.mpr ⟨hh',Nat.prime_three⟩)
  dsimp only at e
  have E : ((P.biUnion fun p => multiples x h (p^3)).card:ℝ)+(multiples x h 216).card ≤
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
  norm_num only [Nat.cast_ofNat] at L
  have G := prime_upper hH
  rw [←Nat.primesLE_card_eq_primeCounting] at G
  change (P.card:ℝ)≤_ at G
  dsimp only
  change ((P.biUnion fun p => multiples x h (p^3)).card:ℝ)≤_
  linarith only [E,cost,cap,L,G]
end Cubefree

namespace Cubefree
open Finset
private theorem grid {H v : ℝ} {J : ℕ} (h : H<v) (hv : v≤H*(26/25)^J) :
    ∃ j<J, H*(26/25)^j<v ∧ v≤26/25*(H*(26/25)^j) := by
  induction J with
  | zero => simp at hv; exact (h.not_ge hv).elim
  | succ k ih =>
    by_cases hk : v≤H*(26/25)^k
    · obtain ⟨j,hj,L,U⟩ := ih hk
      exact ⟨j,by omega,L,U⟩
    · exact ⟨k,by omega,lt_of_not_ge hk,by rw [pow_succ] at hv; linarith only [hv]⟩

theorem free_of_shell_sum {x h H : ℝ} {J : ℕ}
    (hx : 0≤x) (hh : 0≤h) (hH : 16384≤H) (hc : h≤H^3)
    (hcover : x+h≤(H*(26/25)^J)^3)
    (budget : (1748/10000-1/216)*h+2509+113/100*H/Real.log H+
      (113/100)*(13/10)*H/(Real.log H)^2+
      (∑ j ∈ range J, ((shell x h (H*(26/25)^j)).card:ℝ))+2 ≤ h) :
    ∃ n : ℕ, IsFree n ∧ x<(n:ℝ) ∧ (n:ℝ)≤x+h := by
  classical
  let P := Nat.primesLE ⌊H⌋₊
  let T := fun p : ℕ => multiples x h (p^3)
  let S := fun j : ℕ => shell x h (H*(26/25)^j)
  have hmul (j : ℕ) (p : ℕ) (hp : p∈S j) : (T p).card≤1 := by
    have L := (mem_shell.mp hp).1
    have H0 : 0<H := by linarith
    have Hle : H≤H*(26/25)^j := le_mul_of_one_le_right H0.le (one_le_pow₀ (by norm_num) )
    have pos : (0:ℝ)<p := H0.trans (Hle.trans_lt L)
    have hd : 0<p := by exact_mod_cast pos
    have cap := hc.trans (pow_le_pow_left₀ H0.le (Hle.trans L.le) 3)
    have z := (mult_estimate hx hh (pow_pos hd 3)).2
    push_cast at z
    have ub := (div_le_one (pow_pos pos 3)).2 cap
    exact Nat.le_of_lt_succ (by exact_mod_cast (show ((T p).card:ℝ)<2 by linarith only [z,ub]))
  have large : ((range J).biUnion fun j => (S j).biUnion T).card ≤ ∑ j ∈ range J, (S j).card := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro j _
    calc
      _ ≤ ∑ p ∈ S j, (T p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ S j, 1 := sum_le_sum (hmul j)
      _ = _ := by simp
  by_contra! no
  have cover : block x h ⊆ (P.biUnion T) ∪ ((range J).biUnion fun j => (S j).biUnion T) := by
    intro n hn
    have N := (block_spec hx hh).1 hn
    have bad : ¬IsFree n := fun free => (no n free N.1).not_ge N.2
    unfold IsFree at bad
    push Not at bad
    obtain ⟨p,pr,dv⟩ := bad
    have memT : n∈T p := mem_filter.mpr ⟨hn,dv⟩
    by_cases sm : (p:ℝ)≤H
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,Nat.mem_primesLE.mpr ⟨Nat.le_floor sm,pr⟩,memT⟩)
    · have np : 0<n := by exact_mod_cast (hx.trans_lt N.1)
      have cube := Nat.le_of_dvd np dv
      have up := (show (p:ℝ)^3≤n by exact_mod_cast cube).trans (N.2.trans hcover)
      have hpos : 0<H := by linarith
      obtain ⟨j,hj,lo,hi⟩ := grid (lt_of_not_ge sm) (le_of_pow_le_pow_left₀ (by decide : 3≠0) (by positivity) up)
      have p2 : p≠2 := by intro he; rw [he] at sm; norm_num at sm; linarith
      obtain ⟨k,hk⟩ := dv
      have eq : (n:ℝ)=k*(p:ℝ)^3 := by exact_mod_cast hk.trans (Nat.mul_comm _ _)
      have hit : Hit x h p := ⟨k,eq ▸ N.1,eq ▸ N.2⟩
      have memS : p∈S j := mem_shell.mpr ⟨lo,hi,pr.odd_of_ne_two p2,hit⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_biUnion.mpr ⟨p,memS,memT⟩⟩)
  have T0 := (card_le_card cover).trans (card_union_le _ _)
  have T1 := T0.trans (Nat.add_le_add_left large _)
  have realT : ((block x h).card:ℝ)≤(P.biUnion T).card+∑ j∈range J, ((S j).card:ℝ) := by exact_mod_cast T1
  have primes := small_prime_count hx hh hH
  change ((P.biUnion T).card:ℝ)≤_ at primes
  have size := (mult_estimate hx hh (by decide : 0<1)).1
  simp [multiples] at size
  change _ + (∑ j∈range J,((S j).card:ℝ))+2 ≤ h at budget
  linarith only [budget,realT,primes,size]
end Cubefree
