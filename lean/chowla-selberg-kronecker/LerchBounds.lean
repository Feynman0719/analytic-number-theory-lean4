import KroneckerLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
open Set Complex Filter Topology
namespace ChowlaSelberg
noncomputable section
def term (a : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  let n : ℝ := k+1
  ((n+a:ℝ):ℂ)^(-s) - (n:ℂ)^(-s) -
    a * ((((n+1:ℝ):ℂ)^(-s)) - (n:ℂ)^(-s))

private theorem cpow_base (r : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ (y:ℂ)^r) (r*(x:ℂ)^(r-1)) x := by
  by_cases h : r = 0
  · subst r; simpa using (hasDerivAt_const x (1:ℂ))
  · exact hasDerivAt_ofReal_cpow_const hx.ne' h

def window := Metric.ball (1 : ℂ) (5/4)
theorem term_bound {a : ℝ} (ha : a ∈ Icc 0 1) (k : ℕ) {s : ℂ} (hs : s ∈ window) :
    ‖term a k s‖ ≤ 24*((k:ℝ)+1)^(-(3/2:ℝ)) := by
  let n : ℝ := k+1
  have hn : 1 ≤ n := by dsimp [n]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hn0 : 0 < n := by linarith
  have hball : ‖s-1‖ < 5/4 := by simpa [window,Metric.mem_ball,dist_eq_norm] using hs
  have hnorm : ‖s‖ ≤ 3 := by
    have := norm_add_le (s-1) 1
    rw [sub_add_cancel,norm_one] at this; linarith
  have hre : -(1/2:ℝ) < s.re := by
    have h := Complex.abs_re_le_norm (s-1)
    simp only [Complex.sub_re,Complex.one_re,abs_le] at h; linarith [h.1]
  let f (x : ℝ) := (x:ℂ)^(-s)
  let g (x : ℝ) := -s*(x:ℂ)^(-s-1)
  let C := 12*n^(-(3/2:ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have gf (x : ℝ) (hx : n ≤ x) : HasDerivAt f (g x) x := cpow_base _ (hn0.trans_le hx)
  have lip (x : ℝ) (hx : x ∈ Icc n (n+1)) : ‖g x - g n‖ ≤ C*(x-n) := by
    apply norm_image_sub_le_of_norm_deriv_le_segment' (fun y hy ↦
      ((cpow_base (-s-1) (hn0.trans_le hy.1)).const_mul (-s)).hasDerivWithinAt) _ x hx
    intro y hy
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos (hn0.trans_le hy.1)]
    have hh : ‖-s-1‖ ≤ 4 := by have := norm_sub_le (-s) 1; simp at this; linarith
    have hy1 : 1 ≤ y := hn.trans hy.1
    have hpow : y^(-s-1-1).re ≤ n^(-(3/2:ℝ)) := by
      refine (Real.rpow_le_rpow_of_exponent_le hy1 ?_).trans
        (Real.rpow_le_rpow_of_nonpos hn0 hy.1 (by norm_num))
      simp; linarith
    calc
      _ ≤ 3*(4*n^(-(3/2:ℝ))) := by gcongr
      _ = C := by dsimp [C]; ring
  have rem (x : ℝ) (hx : x ∈ Icc n (n+1)) :
      ‖f x-f n-(x-n:ℝ)*g n‖ ≤ C := by
    let F (y : ℝ) := f y - ((y:ℂ)-(n:ℂ))*g n
    have hder (y : ℝ) (hy : y ∈ Icc n (n+1)) :
        HasDerivAt F (g y - g n) y := by
      simpa [F, Pi.sub_def] using (gf y hy.1).sub ((Complex.ofRealCLM.hasDerivAt.sub_const (n:ℂ)).mul_const (g n))
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' (fun y hy ↦ (hder y hy).hasDerivWithinAt)
      (fun y hy ↦ (lip y ⟨hy.1,hy.2.le⟩).trans (by nlinarith [hC,hy.2] : C*(y-n) ≤ C)) x hx
    have eq : F x - F n = f x-f n-(x-n:ℝ)*g n := by simp [F]; ring
    rw [eq] at hh
    exact hh.trans (by nlinarith [hx.2,hC])
  have r₀ := rem (n+a) ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have r₁ := rem (n+1) ⟨by linarith,le_rfl⟩
  simp only [add_sub_cancel_left] at r₀ r₁
  let R (x : ℝ) := f (n+x)-f n-(x:ℂ)*g n
  have eq : term a k s = R a - a*R 1 := by dsimp [term,R,f,n]; push_cast; ring
  rw [eq]
  apply (norm_sub_le ..).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.1]
  have h₁ : ‖R 1‖ ≤ C := by simpa [R] using r₁
  have h₀ : ‖R a‖ ≤ C := r₀
  have h := mul_le_mul ha.2 h₁ (norm_nonneg _) zero_le_one
  dsimp [C,n] at *; linarith

theorem bound_summable : Summable (fun k : ℕ ↦ 24*((k:ℝ)+1)^(-(3/2:ℝ))) := by
  apply Summable.mul_left
  simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1))
end
end ChowlaSelberg
