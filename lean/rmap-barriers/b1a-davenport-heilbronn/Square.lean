import LocalModel
open Complex Set Metric
noncomputable section
namespace RMap
def square := {s : ℂ | |(s-center).re| < 1/32 ∧ |(s-center).im| < 1/32}
def closedSquare := {s : ℂ | |(s-center).re| ≤ 1/32 ∧ |(s-center).im| ≤ 1/32}
lemma square_open : IsOpen square := by
  unfold square; exact (isOpen_lt (show Continuous (fun s : ℂ ↦ |(s-center).re|) by fun_prop) continuous_const).inter (isOpen_lt (show Continuous (fun s : ℂ ↦ |(s-center).im|) by fun_prop) continuous_const)
lemma square_closed : IsClosed closedSquare := by
  unfold closedSquare; exact (isClosed_le (show Continuous (fun s : ℂ ↦ |(s-center).re|) by fun_prop) continuous_const).inter (isClosed_le (show Continuous (fun s : ℂ ↦ |(s-center).im|) by fun_prop) continuous_const)
lemma squareClosure : closure square ⊆ closedSquare :=
  closure_minimal (fun _ h ↦ ⟨h.1.le,h.2.le⟩) square_closed
lemma center_mem : center ∈ square := by simp [square]
lemma square_dist {s : ℂ} (h : s ∈ closedSquare) :
    ‖s-center‖^2 ≤ 1/512 ∧ ‖s-center‖ ≤ 1/20 := by
  obtain ⟨ha,hb⟩ := h
  have hr := mul_self_le_mul_self (abs_nonneg _) ha
  have hi := mul_self_le_mul_self (abs_nonneg _) hb
  rw [abs_mul_abs_self] at hr hi
  have hh := Complex.sq_norm (s-center)
  rw [Complex.normSq_apply] at hh
  constructor <;> nlinarith
lemma square_bounded : Bornology.IsBounded square := by
  refine (isBounded_closedBall (x := center) (r := 1/20)).subset ?_
  intro s hs
  exact (show dist s center ≤ 1/20 by rw [dist_eq_norm]; exact (square_dist (squareClosure (subset_closure hs))).2)
lemma frontier_dist {s : ℂ} (hs : s ∈ frontier square) : 1/32 ≤ ‖s-center‖ := by
  by_contra! h
  have hm : s ∈ square := ⟨(Complex.abs_re_le_norm _).trans_lt h,(Complex.abs_im_le_norm _).trans_lt h⟩
  exact hs.2 (square_open.interior_eq.symm ▸ hm)
lemma square_domain {s : ℂ} (hs : s ∈ closedSquare) :
    9/4 ≤ s.re ∧ ‖s‖ ≤ 10 := by
  constructor
  · have hh := (abs_le.mp hs.1).1; rw [Complex.sub_re,center_re] at hh; linarith
  · have hh := norm_sub_le_norm_sub_add_norm_sub s center 0
    simp only [sub_zero] at hh
    linarith [(square_dist hs).2,center_norm]
end RMap
