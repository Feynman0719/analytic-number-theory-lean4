import Spline
open MeasureTheory Set Function
open scoped Pointwise
noncomputable section
namespace SplineGap
theorem splineSupport (n : ℕ) : support (spline n) ⊆
    Icc (-((n:ℝ)+1)/2) (((n:ℝ)+1)/2) := by
  induction n with
  | zero =>
    intro x hx
    have ht := support_indicator_subset (s := Icc (-(1/2)) (1/2:ℝ)) (f := fun _ => (1:ℝ)) hx
    convert ht using 1; norm_num
  | succ n ih =>
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ :=
      support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx
    have hbox := support_indicator_subset (s := Icc (-(1/2)) (1/2:ℝ)) (f := fun _ => (1:ℝ)) hv
    obtain ⟨hl,hr⟩ := ih hu
    obtain ⟨h₁,h₂⟩ := hbox
    constructor <;> push_cast <;> linarith
theorem W_support : support W ⊆ Icc (-(163/28)) (163/28:ℝ) := by
  have indices : terms.all (fun a => decide (-156 ≤ a.1 ∧ a.1 ≤ 156)) = true := by
    set_option maxRecDepth 16000 in decide
  intro t ht
  by_contra hout
  apply ht
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  obtain ⟨ha₁,ha₂⟩ : -156 ≤ a.1 ∧ a.1 ≤ 156 := of_decide_eq_true (List.all_eq_true.mp indices a ha)
  have hl : (-156:ℝ) ≤ a.1 := by exact_mod_cast ha₁
  have hr : (a.1:ℝ) ≤ 156 := by exact_mod_cast ha₂
  have hzero : shift a.1 t = 0 := by
    by_contra hm
    obtain ⟨hl',hr'⟩ := splineSupport 13 (a := 28*t-(a.1:ℝ)) hm
    apply hout
    constructor <;> norm_num at hl' hr' ⊢ <;> linarith
  simp [weight,hzero]
end SplineGap
