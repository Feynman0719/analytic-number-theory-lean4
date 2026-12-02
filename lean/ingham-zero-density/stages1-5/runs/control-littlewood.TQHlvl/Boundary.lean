import ZetaRectangle
noncomputable section
set_option autoImplicit false
open Set Complex MeasureTheory
open scoped Interval Topology BigOperators
namespace Ingham

private theorem phase_rise {D : Set ℝ} (hD : IsPreconnected D) {g : ℝ → ℝ}
    (hg : ContinuousOn g D) (S : Finset ℝ) (hS : ∀ t ∈ D, Real.cos (g t) = 0 → t ∈ S)
    {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    g y - g x ≤ (S.card + 1 : ℝ) * Real.pi := by
  by_contra! hn
  let s := (g x - Real.pi/2) / Real.pi
  let k := ⌈s⌉
  have lo := (div_le_iff₀ Real.pi_pos).mp (Int.le_ceil s)
  have hi := (Int.ceil_lt_add_one s)
  have hi' : (k:ℝ)*Real.pi < g x - Real.pi/2 + Real.pi := by
    calc
      _ < (s+1)*Real.pi := mul_lt_mul_of_pos_right hi Real.pi_pos
      _ = _ := by dsimp [s]; field_simp
  let level (j : ℕ) := Real.pi/2 + ((k:ℝ)+j)*Real.pi
  have hit (j : Fin (S.card+1)) : ∃ t : S, g t = level j := by
    have hj : (j.val:ℝ) ≤ S.card := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hl : level j ∈ Icc (g x) (g y) := by
      dsimp [level]
      constructor
      · nlinarith [mul_nonneg (Nat.cast_nonneg j.val (α := ℝ)) Real.pi_pos.le]
      · nlinarith [mul_le_mul_of_nonneg_right hj Real.pi_pos.le]
    obtain ⟨t,ht,he⟩ := hD.intermediate_value hx hy hg hl
    refine ⟨⟨t,hS t ht ?_⟩, he⟩
    rw [he]
    have hcos := Real.cos_add_int_mul_pi (Real.pi/2) (k + (j.val:ℤ))
    simpa [level] using hcos
  choose point hp using hit
  have hinj : Function.Injective point := by
    intro i j hij
    have h := (hp i).symm.trans ((congrArg (fun t : S => g t) hij).trans (hp j))
    have hh : (i.val:ℝ) = j.val := by
      have := (mul_left_inj' Real.pi_ne_zero).mp (add_left_cancel h : ((k:ℝ)+i.val)*Real.pi = ((k:ℝ)+j.val)*Real.pi)
      exact add_left_cancel this
    exact Fin.ext (by exact_mod_cast hh)
  have hh := Fintype.card_le_of_injective _ hinj
  simp at hh

theorem phase_oscillation {a b : ℝ} {L : ℝ → ℂ} (hL : ContinuousOn L (Icc a b))
    (S : Finset ℝ) (hS : ∀ t ∈ Icc a b, (exp (L t)).re = 0 → t ∈ S)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |(L y).im - (L x).im| ≤ (S.card + 1 : ℝ)*Real.pi := by
  have hzero (t : ℝ) (ht : t ∈ Icc a b) (hz : Real.cos (L t).im = 0) :=
    hS t ht (by simp [Complex.exp_re,hz])
  have hh {i j : ℝ} (hi : i ∈ Icc a b) (hj : j ∈ Icc a b) := phase_rise isPreconnected_Icc (continuous_im.comp_continuousOn hL) S hzero hi hj
  exact abs_sub_le_iff.mpr ⟨hh hx hy,hh hy hx⟩

/-- The horizontal error of the matched branches is controlled by real-part
crossings on three edges. An edge contained in the open right half-plane uses the empty set. -/
theorem boundary_error_crossings {f : ℂ → ℂ} {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v)
    {B U : ℝ → ℂ} (hm : Matched f a b u v B U)
    (hz : ∀ x ∈ Icc a b, exp (B x) = f (x+u*I) ∧ exp (U x) = f (x+v*I))
    (SB SU SR : Finset ℝ)
    (hb : ∀ x ∈ Icc a b, (f (x+u*I)).re = 0 → x ∈ SB)
    (ht : ∀ x ∈ Icc a b, (f (x+v*I)).re = 0 → x ∈ SU)
    (hr : ∀ t ∈ Icc u v, (f (b+t*I)).re = 0 → t ∈ SR) :
    |(∫ x in a..b, (U x).im) - ∫ x in a..b, (B x).im| ≤
      ((SB.card + SU.card + SR.card + 3 : ℝ) * Real.pi) * (b-a) := by
  obtain ⟨cB,cU,R,cR,br,tr,hR⟩ := hm
  rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply horizontal_error_bound
  · exact (continuous_im.comp_continuousOn cU).intervalIntegrable_of_Icc hab
  · exact (continuous_im.comp_continuousOn cB).intervalIntegrable_of_Icc hab
  intro x hx
  have hx' := uIoc_subset_uIcc hx
  rw [uIcc_of_le hab] at hx'
  have BB := phase_oscillation cB SB (fun t ht h => hb t ht ((hz t ht).1 ▸ h)) hx' (right_mem_Icc.mpr hab)
  have UU := phase_oscillation cU SU (fun t ht' h => ht t ht' ((hz t ht').2 ▸ h)) (right_mem_Icc.mpr hab) hx'
  have RR := phase_oscillation cR SR (fun t ht h => hr t ht (hR t ht ▸ h)) (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
  rw [← br,← tr] at RR
  rw [abs_le] at BB UU RR ⊢
  constructor <;> linarith

end Ingham
