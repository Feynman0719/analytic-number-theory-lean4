import RealBand
namespace Cubefree
open GeometricBand

private theorem adjacent_cover (f : ℕ → ℝ) {n : ℕ} (hn : 0<n) {x : ℝ}
    (hl : f 0≤x) (hu : x≤f n) : ∃ j<n, f j≤x ∧ x≤f (j+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n; exact ⟨0,by decide,hl,hu⟩
    by_cases small : x≤f n
    · obtain ⟨j,hj,l,u⟩ := ih (by omega) small
      exact ⟨j,by omega,l,u⟩
    · exact ⟨n,by omega,(lt_of_not_ge small).le,hu⟩

theorem good_through_pow191 {x C : ℝ} (hx : 2≤x) (hu : x≤(2:ℝ)^191)
    (hc : optimal≤C) : Good C x := by
  by_cases lowx : x≤(2:ℝ)^59
  · exact good_through_medium hx (lowx.trans (by norm_num)) hc
  obtain ⟨j,hj,L,U⟩ := adjacent_cover (fun j => (2:ℝ)^(59+j)) (n:=132) (by decide)
    ((lt_of_not_ge lowx).le) hu
  let k := 59+j
  change (2:ℝ)^k≤x at L
  change x≤(2:ℝ)^(k+1) at U
  have ek : (2:ℕ)^k=8*2^(k-3) := by
    calc
      _ = 2^((k-3)+3) := by congr 1; dsimp [k]; omega
      _ = _ := by rw [pow_add]; ring
  have eb : (low k 0:ℝ)=(2:ℝ)^k := by exact_mod_cast (show low k 0=2^k by simpa [low] using ek.symm)
  have et : (low k 8:ℝ)=(2:ℝ)^(k+1) := by
    exact_mod_cast (show low k 8=2^(k+1) by unfold low; rw [pow_succ,ek]; ring)
  obtain ⟨i,hi,l,u⟩ := adjacent_cover (fun i => (low k i:ℝ)) (n:=8) (by decide)
    (eb ▸ L) (et ▸ U)
  have evid := List.all_eq_true.mp checked j (List.mem_range.mpr hj)
  exact band_good L l u hc (List.all_eq_true.mp evid i (List.mem_range.mpr hi))

theorem optimal_through_pow191 (C : ℝ) :
    (∀ x : ℝ, 2≤x → x≤(2:ℝ)^191 → Good C x) ↔ optimal≤C := by
  exact ⟨fun H => necessary (H 2 (by norm_num) (by norm_num)),fun hc _ hl hu => good_through_pow191 hl hu hc⟩
end Cubefree
