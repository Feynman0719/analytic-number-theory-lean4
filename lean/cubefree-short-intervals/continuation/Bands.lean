import Wheel
namespace Cubefree
open Finset

def wheel : List ℕ := (List.range 32).filter fun d => decide d.Prime

theorem wheel_prime {p : ℕ} (h : p∈wheel) : p.Prime := by
  simpa using (List.mem_filter.mp h).2

theorem wheel_hi {p : ℕ} (h : p∈wheel) : p<32 := List.mem_range.mp (List.mem_filter.mp h).1

theorem wheel_cost (N L Y : ℕ) (hL : L < 32^3) (hr : L^3≤N^2)
    (hcost : ((wheel.map fun d => L/d^3+1).sum + phiCount wheel Y) +
        (N+L)/(Y+1)^3 < L) : ∃ n∈Ioc N (N+L), IsFree n := by
  let A := wheel.toFinset
  let B := (survivors wheel Y).filter fun p => 32≤p
  have hnd : wheel.Nodup := List.Nodup.filter _ List.nodup_range
  apply sieve_block (A ∪ B) _ _ (le_refl _) hr
  · calc
      _ = (∑ p ∈ A, (L/p^3+1)) + (∑ p ∈ B, (L/p^3+1)) + _ := by
        rw [sum_union]
        apply disjoint_left.mpr
        intro p hp hq
        exact (Nat.not_le_of_lt (wheel_hi (List.mem_toFinset.mp hp))) (mem_filter.mp hq).2
      _ ≤ (wheel.map fun p => L/p^3+1).sum + phiCount wheel Y + _ := by
        have hb : (∑ p ∈ B, (L/p^3+1)) = B.card := by
          calc
            _ = ∑ _p ∈ B, 1 := sum_congr rfl fun p hp => by
              have ht := Nat.pow_le_pow_left (mem_filter.mp hp).2 3
              simp [Nat.div_eq_of_lt (hL.trans_le ht)]
            _ = _ := by simp
        rw [hb,List.sum_toFinset _ hnd,← phi_correct wheel Y (fun _ => wheel_prime) hnd]
        gcongr
        exact filter_subset _ _
      _ < L := hcost
  · intro p hp hy
    by_cases h : p<32
    · exact mem_union_left _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr h,decide_eq_true hp⟩))
    · apply mem_union_right
      refine mem_filter.mpr ⟨survivor_spec.mpr ⟨hp.pos,hy,?_⟩,by omega⟩
      intro d hd hdp
      rcases (Nat.dvd_prime hp).mp hdp with e|e
      · exact (wheel_prime hd).ne_one e
      · exact h (e ▸ wheel_hi hd)
  · intro p hp
    rcases mem_union.mp hp with h|h
    · exact (wheel_prime (List.mem_toFinset.mp h)).pos
    · have := (mem_filter.mp h).2
      omega

def rootLower (k : ℕ) : ℕ := Nat.findGreatest (fun n => n^7 ≤ 2^(k-1)) 320
def lengthAt (k : ℕ) := k*rootLower k
def cutAt (k : ℕ) := 2^(k/4) * (match k%4 with | 0 => 8 | 1 => 10 | 2 => 11 | _ => 13) / 4
def capAt (k : ℕ) := if k=59 then 5*2^59/4 else 2^(k+1)
def bandOK (k : ℕ) : Prop :=
  let L := lengthAt k
  let Y := cutAt k
  2*(rootLower k)^7 ≤ 2^k ∧ L<32^3 ∧ L^3 ≤ (2^k)^2 ∧
    ((wheel.map fun d => L/d^3+1).sum + phiCount wheel Y) + (capAt k+L)/(Y+1)^3 < L
instance (k : ℕ) : Decidable (bandOK k) := by unfold bandOK; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem bands_checked : (List.range 60).all (fun k => decide (k<11) || decide (bandOK k)) = true := by decide

end Cubefree
