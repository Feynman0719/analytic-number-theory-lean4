import Cofactor
namespace Cubefree

theorem interval_multiples (N L d : ℕ) (hd : 0<d) :
    ((Finset.Ioc N (N+L)).filter (fun n => d ∣ n)).card ≤ L/d+1 := by
  let S := (Finset.Ioc N (N+L)).filter (fun n => d ∣ n)
  have f (n : ℕ) (hn : n ∈ S) : n/d ∈ Finset.Ioc (N/d) ((N+L)/d) := by
    obtain ⟨h,hdv⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp h
    refine Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).2 ?_,Nat.div_le_div_right hu⟩
    rwa [Nat.div_mul_cancel hdv]
  have hcard := Finset.card_le_card_of_injOn (fun n => n/d) f (by
    intro a ha b hb he
    have ea := Nat.div_mul_cancel (Finset.mem_filter.mp ha).2
    have eb := Nat.div_mul_cancel (Finset.mem_filter.mp hb).2
    dsimp at he
    exact ea.symm.trans ((congrArg (· * d) he).trans eb))
  rw [Nat.card_Ioc] at hcard
  have hh := Nat.mod_add_div N d
  have hh' := Nat.mod_add_div L d
  have hn := Nat.mod_lt N hd
  have hl := Nat.mod_lt L hd
  have ht : (N+L)/d < N/d+L/d+2 := by
    apply (Nat.div_lt_iff_lt_mul hd).2
    rw [Nat.add_mul,Nat.add_mul]
    nlinarith only [hh,hh',hn,hl]
  apply hcard.trans
  apply Nat.sub_le_of_le_add
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using Nat.le_of_lt_succ ht

theorem single_cofactor (N L k : ℕ) (hL : L^3 ≤ N^2) :
    ((Finset.Ioc N (N+L)).filter (fun n => ∃ p : ℕ, p≤n ∧ n=k*p^3)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi, p, _, rfl⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj, q, _, rfl⟩ := Finset.mem_filter.mp hj
  have step {a b : ℕ} (ha : k*a^3 ∈ Finset.Ioc N (N+L))
      (hb : k*b^3 ∈ Finset.Ioc N (N+L)) (hlt : a<b) : False := by
    have ha' := (Finset.mem_Ioc.mp ha).1
    have hb' := (Finset.mem_Ioc.mp hb).2
    have hk : 1 ≤ k := by
      by_contra! h
      have he : k=0 := by omega
      simp [he] at ha'
    have hs : L^3 ≤ (k*a^2)^3 := calc
      L^3 ≤ N^2 := hL
      _ ≤ (k*a^3)^2 := Nat.pow_le_pow_left ha'.le _
      _ ≤ (k*a^2)^3 := by nlinarith only [Nat.mul_le_mul_right ((k*a^3)^2) hk]
    have hl : L ≤ k*a^2 := by exact (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp hs
    have hh := Nat.mul_le_mul_left k (Nat.pow_le_pow_left (show a+1≤b by omega) 3)
    nlinarith only [hh,hl,ha',hb',Nat.zero_le (k*a),Nat.zero_le (k*a^2),Nat.zero_le k]
  rcases lt_trichotomy p q with h|h|h
  · exact (step hi hj h).elim
  · rw [h]
  · exact (step hj hi h).elim
end Cubefree

namespace Cubefree
open Finset

theorem sieve_block {N L Y K : ℕ} (ps : Finset ℕ) (hp : ∀ p : ℕ, p.Prime → p ≤ Y → p∈ps)
    (hp0 : ∀ p∈ps, 0<p) (hK : (N+L)/(Y+1)^3 ≤ K) (hL : L^3 ≤ N^2)
    (cost : (∑ p ∈ ps, (L/p^3+1))+K < L) :
    ∃ n∈Ioc N (N+L), IsFree n := by
  classical
  let B := Ioc N (N+L)
  let A := fun p : ℕ => B.filter (fun n => p^3 ∣ n)
  let D := fun k : ℕ => B.filter (fun n => ∃ p : ℕ, p≤n ∧ n=k*p^3)
  by_contra! h
  have cover : B ⊆ (ps.biUnion A) ∪ ((Ioc 0 K).biUnion D) := by
    intro n hn
    have bad := h n hn
    change ¬ (∀ p : ℕ, p.Prime → ¬ p^3 ∣ n) at bad
    push Not at bad
    obtain ⟨p,hprime,k,hk⟩ := bad
    by_cases hy : p ≤ Y
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,hp p hprime hy, mem_filter.mpr ⟨hn,⟨k,hk⟩⟩⟩)
    · apply mem_union_right
      apply mem_biUnion.mpr
      have hpos := (mem_Ioc.mp hn).1
      have hu := (mem_Ioc.mp hn).2
      have kp : 0<k := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hk; omega
      have bound := Nat.mul_le_mul_right k (Nat.pow_le_pow_left (show Y+1≤p by omega) 3)
      have kl : k ≤ (N+L)/(Y+1)^3 := by
        apply (Nat.le_div_iff_mul_le (by positivity)).2
        rw [Nat.mul_comm]
        omega
      have pd : p ∣ n := dvd_trans (dvd_pow_self p (by decide : 3 ≠ 0)) ⟨k,hk⟩
      exact ⟨k,mem_Ioc.mpr ⟨kp,kl.trans hK⟩,mem_filter.mpr ⟨hn,p,Nat.le_of_dvd (by omega) pd,hk.trans (Nat.mul_comm _ _)⟩⟩
  have h₁ : (ps.biUnion A).card ≤ ∑ p ∈ ps, (L/p^3+1) :=
    card_biUnion_le.trans (sum_le_sum fun p h => interval_multiples N L _ (pow_pos (hp0 p h) _))
  have h₂ : ((Ioc 0 K).biUnion D).card ≤ K := by
    calc
      _ ≤ ∑ k ∈ Ioc 0 K, (D k).card := card_biUnion_le
      _ ≤ ∑ _k ∈ Ioc 0 K, 1 := sum_le_sum fun k _ => single_cofactor N L k hL
      _ = _ := by simp
  have htotal := (card_le_card cover).trans (card_union_le _ _)
  have hc : B.card = L := by simp [B]
  omega
end Cubefree
