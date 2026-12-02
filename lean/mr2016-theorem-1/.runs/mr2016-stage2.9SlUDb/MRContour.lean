import Strip
import KernelRectangle

noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory Salt.SW
namespace MR2016

def point (x t : ℝ) : ℂ := ⟨x,t⟩
@[simp] lemma point_re (x t : ℝ) : (point x t).re = x := rfl
@[simp] lemma point_im (x t : ℝ) : (point x t).im = t := rfl
theorem point_eq (x t : ℝ) : point x t = (x : ℂ) + t*I := by apply Complex.ext <;> simp

def density (s : ℂ) := -logDeriv riemannZeta s

private lemma density_eq {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta₁ s ≠ 0) :
    density s = (s-1)⁻¹ - logDeriv riemannZeta₁ s := by
  have hz' : riemannZeta s ≠ 0 := by
    intro e
    exact hz (by change ShortPrimes.ClassicalRegion.Zc s = 0; rw [ShortPrimes.ClassicalRegion.Zc_eq_of_ne hs,e,mul_zero])
  rw [density, ShortPrimes.ClassicalRegion.logDeriv_zeta_eq hs hz']
  change - (logDeriv riemannZeta₁ s - 1 / (s - 1)) = _
  ring

/-- Entire test kernels on a truncated VK rectangle. The pole at one is enclosed. -/
private lemma shift {d U : ℝ} (hd : 0 < d) (hU : 0 < U)
    (hz : ∀ s ∈ closedRect (point (1-d) (-U)) (point 2 U), riemannZeta₁ s ≠ 0)
    (K : ℂ → ℂ) (hK : Differentiable ℂ K) :
    rectBI (point (1-d) (-U)) (point 2 U) (fun s => K s * density s) =
      2 * (Real.pi : ℂ) * I * K 1 := by
  let z := point (1-d) (-U)
  let w := point 2 U
  let F := fun s : ℂ => K s * (1 - (s-1)*logDeriv riemannZeta₁ s)
  have hF : DifferentiableOn ℂ F (closedRect z w) := by
    intro s hs
    have hA := differentiable_riemannZeta₁.analyticAt s
    have hD := (hA.deriv.div hA (hz s hs)).differentiableAt
    change DifferentiableAt ℂ (logDeriv riemannZeta₁) s at hD
    exact ((hK s).mul ((differentiableAt_const (c := (1:ℂ))).sub
      ((differentiableAt_id.sub_const 1).mul hD))).differentiableWithinAt
  have eqn (s : ℂ) (hs : s ∈ closedRect z w) (hne : s ≠ 1) :
      K s * density s = F s / (s-1) := by
    rw [density_eq hne (hz _ hs)]
    dsimp [F]; field_simp [sub_ne_zero.mpr hne]
  have hre : z.re < w.re := by change 1-d < 2; linarith
  have him : z.im < w.im := by change -U < U; linarith
  have ho : z.re < (1:ℂ).re ∧ (1:ℂ).re < w.re := by change 1-d < 1 ∧ (1:ℝ)<2; constructor <;> linarith
  have hv : z.im < (1:ℂ).im ∧ (1:ℂ).im < w.im := by change -U < 0 ∧ 0 < U; constructor <;> linarith
  have e := rectBI_cif_eq hF hre him ho hv
  have mem (x y : ℝ) (hx : x ∈ uIcc z.re w.re) (hy : y ∈ uIcc z.im w.im) :
      (↑x + ↑y*I : ℂ) ∈ closedRect z w := by
    exact ⟨by simpa using hx, by simpa using hy⟩
  have hor (y : ℝ) (hy : y ∈ uIcc z.im w.im) (hne : y ≠ 0) :
      (∫ x in z.re..w.re, K (x+y*I) * density (x+y*I)) =
      ∫ x in z.re..w.re, F (x+y*I) / (x+y*I-1) := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact eqn _ (mem _ _ hx hy) (fun he => hne (by simpa using congrArg Complex.im he))
  have ver (x : ℝ) (hx : x ∈ uIcc z.re w.re) (hne : x ≠ 1) :
      (∫ y in z.im..w.im, K (x+y*I) * density (x+y*I)) =
      ∫ y in z.im..w.im, F (x+y*I) / (x+y*I-1) := by
    apply intervalIntegral.integral_congr
    intro y hy
    exact eqn _ (mem _ _ hx hy) (fun he => hne (by simpa using congrArg Complex.re he))
  change rectBI z w _ = _
  unfold rectBI
  rw [hor _ left_mem_uIcc (by change -U ≠ 0; linarith),
    hor _ right_mem_uIcc hU.ne', ver _ right_mem_uIcc (by norm_num [w]),
    ver _ left_mem_uIcc (by change 1-d ≠ 1; linarith)]
  simpa [F, rectBI] using e

def stripBound (C U : ℝ) := C * (1+Real.log (U+2)) * vkDen U

theorem contour_and_edges : ∃ a C : ℝ, 0 < a ∧ a ≤ 1/8 ∧ 0 < C ∧
    ∀ U : ℝ, 1 ≤ U → let d := a/vkDen U
    (∀ K : ℂ → ℂ, Differentiable ℂ K →
      rectBI (point (1-d) (-U)) (point 2 U) (fun s => K s * density s) =
        2*(Real.pi : ℂ)*I*K 1) ∧
    (∀ s : ℂ, |s.im| ≤ U → 1-d ≤ s.re → s.re ≤ 2 →
      (s.re = 1-d ∨ |s.im| = U) → ‖density s‖ ≤ d⁻¹ + stripBound C U) := by
  obtain ⟨a,C,ha,ha8,hC,est⟩ := vk_regular_strip
  refine ⟨a,C,ha,ha8,hC,?_⟩
  intro U hU
  have hu : 0 < U := by linarith
  let d := a/vkDen U
  have hd : 0 < d := div_pos ha (lt_of_lt_of_le zero_lt_one (one_le_vkDen hu.le))
  have hda : d ≤ a := div_le_self ha.le (one_le_vkDen hu.le)
  constructor
  · intro K hK
    apply shift hd hu _ K hK
    intro s hs
    change s.re ∈ uIcc (1-d) 2 ∧ s.im ∈ uIcc (-U) U at hs
    rw [uIcc_of_le (by linarith : 1-d ≤ 2),uIcc_of_le (by linarith : -U ≤ U)] at hs
    exact (est U hu.le s (abs_le.mpr hs.2) hs.1.1 hs.1.2).1
  · intro s hi lo up edge
    have hsep : d ≤ ‖s-1‖ := by
      rcases edge with h | h
      · have e := (abs_le.mp (abs_re_le_norm (s-1))).1
        simp only [sub_re,one_re] at e
        change s.re = 1-d at h
        linarith
      · have e := abs_im_le_norm (s-1)
        simp only [sub_im,one_im,sub_zero] at e
        linarith
    have hn : s ≠ 1 := fun he => by rw [he,sub_self,norm_zero] at hsep; linarith
    have ⟨nz,bd⟩ := est U hu.le s hi lo up
    rw [density_eq hn nz]
    exact (norm_sub_le _ _).trans (add_le_add (by rw [norm_inv]; exact inv_anti₀ hd hsep) bd)

end MR2016
