import IntervalSieve
open Finset
namespace Cubefree.Compact

private noncomputable def hits (x h : ℝ) (p : ℕ) := (block x h).filter fun n => p^3∣n
noncomputable def bad (x h M : ℝ) : Finset ℕ := by
  classical
  exact (block x h).filter fun n => ∃ p : ℕ, p.Prime ∧ M<p ∧ p^3∣n

private theorem loc {x h : ℝ} (hx : 0≤x) (hh : 0≤h) {n : ℕ} :
    n∈block x h ↔ x<(n:ℝ) ∧ (n:ℝ)≤x+h := by
  unfold block
  rw [mem_Ioc,Nat.floor_lt hx,Nat.le_floor_iff (by linarith)]

theorem bad_stop {x h M : ℝ} (hx : 0≤x) (hh : 0≤h) (hm : 0≤M) (fin : x+h≤M^3) :
    (bad x h M).card=0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hn,p,_,hp,dv⟩ := mem_filter.mp hn
  have l := (loc hx hh).mp hn
  have npos : 0<n := by exact_mod_cast hx.trans_lt l.1
  have e : (p:ℝ)^3≤n := by exact_mod_cast Nat.le_of_dvd npos dv
  exact (pow_lt_pow_left₀ hp hm (by decide : 3≠0)).not_ge (e.trans (l.2.trans fin))

theorem bad_step {x h M M' : ℝ} (hx : 0≤x) (hh : 0≤h) (hm : 2≤M)
    (width : h≤M^3) (next : M'≤26/25*M) :
    (bad x h M).card ≤ (shell x h M).card+(bad x h M').card := by
  classical
  let S := shell x h M
  have one (p : ℕ) (hp : p∈S) : (hits x h p).card≤1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ib,k,ek⟩ := mem_filter.mp hi
    obtain ⟨jb,l,el⟩ := mem_filter.mp hj
    have il := (loc hx hh).mp ib
    have jl := (loc hx hh).mp jb
    have eqi : (i:ℝ)=(p:ℝ)^3*k := by exact_mod_cast ek
    have eqj : (j:ℝ)=(p:ℝ)^3*l := by exact_mod_cast el
    have pp := (mem_shell.mp hp).1
    have w := width.trans_lt (pow_lt_pow_left₀ pp (by linarith) (by decide : 3≠0))
    have pw : 0≤(p:ℝ)^3 := by positivity
    have eqk : k=l := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lk|lk
      · have r : (k:ℝ)+1≤l := by exact_mod_cast lk
        linarith only [mul_le_mul_of_nonneg_left r pw,eqi,eqj,il.1,jl.2,w]
      · have r : (l:ℝ)+1≤k := by exact_mod_cast lk
        linarith only [mul_le_mul_of_nonneg_left r pw,eqi,eqj,jl.1,il.2,w]
    rw [ek,el,eqk]
  have sub : bad x h M ⊆ S.biUnion (hits x h) ∪ bad x h M' := by
    intro n hn
    obtain ⟨hb,p,pr,gt,dv⟩ := mem_filter.mp hn
    by_cases above : M'<(p:ℝ)
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,p,pr,above,dv⟩)
    have odd := pr.odd_of_ne_two (by intro e; rw [e] at gt; norm_num at gt; linarith)
    obtain ⟨k,ek⟩ := dv
    have eq : (n:ℝ)=k*(p:ℝ)^3 := by exact_mod_cast ek.trans (Nat.mul_comm _ _)
    have l := (loc hx hh).mp hb
    have hp : p∈S := mem_shell.mpr ⟨gt,(le_of_not_gt above).trans next,odd,k,eq ▸ l.1,eq ▸ l.2⟩
    exact mem_union_left _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hb,k,ek⟩⟩)
  have q := sum_le_sum (s:=S) fun p hp => one p hp
  simp only [sum_const,smul_eq_mul,mul_one] at q
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_biUnion_le.trans q) _))

theorem good_of_bad {x h H C : ℝ} (hx : 0≤x) (hh : 0≤h) (hH : 16384≤H) (len : h≤C*scale x)
    (budget : (1748/10000-1/216)*h+2509+113/100*H/Real.log H+
      113/100*(13/10)*H/(Real.log H)^2+(bad x h H).card+2≤h) : Good C x := by
  classical
  let P := Nat.primesLE ⌊H⌋₊
  by_contra no
  have sub : block x h ⊆ (P.biUnion (hits x h)) ∪ bad x h H := by
    intro n hn
    have l := (loc hx hh).mp hn
    have nf : ¬IsFree n := fun f => no ⟨n,f,l.1,l.2.trans (add_le_add_right len _)⟩
    unfold IsFree at nf
    push Not at nf
    obtain ⟨p,pr,dv⟩ := nf
    by_cases sm : (p:ℝ)≤H
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,Nat.mem_primesLE.mpr ⟨Nat.le_floor sm,pr⟩,mem_filter.mpr ⟨hn,dv⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,p,pr,lt_of_not_ge sm,dv⟩)
  have count := (card_le_card sub).trans (card_union_le ..)
  have cr : ((block x h).card:ℝ)≤(P.biUnion (hits x h)).card+(bad x h H).card := by exact_mod_cast count
  have pi := small_prime_count hx hh hH
  change ((P.biUnion (hits x h)).card:ℝ)≤_ at pi
  have eq : ((block x h).card:ℝ)=(⌊x+h⌋₊:ℝ)-⌊x⌋₊ := by
    unfold block
    rw [Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono (by linarith : x≤x+h))]
  linarith only [pi,eq,budget,cr,Nat.lt_floor_add_one (x+h),Nat.floor_le hx]
end Cubefree.Compact
