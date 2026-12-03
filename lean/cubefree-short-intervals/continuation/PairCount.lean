import Packing
import FourSpacing
import Dichotomy
namespace Cubefree

theorem equal_gap_count (T : Finset ℕ) {x h M : ℝ} {d : ℕ}
    (hx : 0<x) (hs : h≤3*x^(2/3:ℝ)) (hm : 8*h≤M) (hM : 8000≤M) (hd : 0<d)
    (bounds : ∀ u ∈ T, M≤(u:ℝ) ∧ (u:ℝ)+2*d≤26/25*M)
    (hits : ∀ u ∈ T, Hit x h u ∧ Hit x h (u+2*d))
    (parity : ∀ u ∈ T, Odd u)
    (disjoint : ∀ u ∈ T, ∀ v ∈ T, u<v → u+2*d≤v) (hh : 0≤h) :
    let a := 2*(d:ℝ)
    let K := x*a^5
    let step := ((664/10000*M^7)/(x*a^3))^(1/3:ℝ)
    let span := 2*(26/25)^9*h*M^6/K
    let band := (M/3-2*(26/25)^2*h)*M^6/K
    (T.card:ℝ) ≤ (1+(26/25*M-M)/band)*(1+span/step) := by
  dsimp only
  have m : 0<M := by linarith
  have dpos : 0<(d:ℝ) := by exact_mod_cast hd
  let a := 2*(d:ℝ)
  have apos : 0<a := by dsimp [a]; positivity
  have kp : 0<x*a^5 := by positivity
  let r := (664/10000*M^7)/(x*a^3)
  have rp : 0<r := by dsimp [r]; positivity
  have cube : (r^(1/3:ℝ))^3=r := by rw [←Real.rpow_mul_natCast rp.le]; norm_num
  have param (u : ℕ) (hu : u∈T) (v : ℕ) (hv : v∈T) (hlt : u<v) :
       ∃ e : ℕ, v=u+2*e ∧ d≤e := by
    obtain ⟨i,hi⟩ := parity u hu
    obtain ⟨j,hj⟩ := parity v hv
    have H := disjoint u hu v hv hlt
    exact ⟨j-i,by omega,by omega⟩
  apply dichotomy_count T (lo:=M) (hi:=26/25*M) (by positivity) (by positivity) _ (by linarith)
    (fun i hi => ⟨(bounds i hi).1,by linarith [(bounds i hi).2]⟩)
  · intro u hu v hv hl
    obtain ⟨e,rfl,hde⟩ := param u hu v hv hl
    have b := (bounds _ hv).2
    push_cast at b
    have H := four_point_spacing hx hs hm hM (bounds u hu).1 hd hde (by linarith only [b])
      (hits u hu).1 (hits u hu).2 (hits _ hv).1 (hits _ hv).2
    push_cast
    rw [show (u:ℝ)+2*e-u=2*e by ring]
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    change (r^(1/3:ℝ))^3 ≤ _
    rw [cube]
    apply (div_le_iff₀ (show 0<x*a^3 by positivity)).2
    dsimp [a]
    linarith only [H]
  · intro u hu v hv hl
    obtain ⟨e,rfl,hde⟩ := param u hu v hv hl
    have b := (bounds _ hv).2
    push_cast at b
    have H := hit_dichotomy hx m (bounds u hu).1 hd hde (by linarith only [b])
      (hits u hu).1 (hits u hu).2 (hits _ hv).1 (hits _ hv).2
    push_cast
    rcases H with H|H
    · left
      apply (le_div_iff₀ kp).2
      dsimp [a]
      linarith only [H]
    · right
      apply (div_le_iff₀ kp).2
      dsimp [a]
      linarith only [H]
  · apply div_pos _ kp
    apply mul_pos _ (by positivity)
    linarith only [hm,hM]
end Cubefree
