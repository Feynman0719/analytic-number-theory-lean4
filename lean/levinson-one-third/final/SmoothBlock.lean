import TwistedDiagonal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology
namespace Levinson.Young

def blockCut (a b D t : ℝ) := Real.smoothTransition ((t-a)/D) - Real.smoothTransition ((t-b)/D)

@[fun_prop] theorem blockCut_cont (a b D : ℝ) : Continuous (blockCut a b D) := by
  unfold blockCut; fun_prop

theorem blockCut_range {a b D : ℝ} (ab : a≤b) (dp : 0<D) (t : ℝ) :
    0≤blockCut a b D t ∧ blockCut a b D t≤1 := by
  unfold blockCut
  constructor
  · exact sub_nonneg.mpr (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) dp.le))
  · linarith [Real.smoothTransition.le_one ((t-a)/D),Real.smoothTransition.nonneg ((t-b)/D)]

theorem blockCut_support {a b D : ℝ} (ab : a≤b) (dp : 0<D) :
    Function.support (blockCut a b D) ⊆ Ioc a (b+D) := by
  intro t ht; by_contra bad; apply ht
  by_cases left : t≤a
  · simp [blockCut,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr left) dp.le),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (left.trans ab)) dp.le)]
  · have right : b+D<t := lt_of_not_ge fun h ↦ bad ⟨lt_of_not_ge left,h⟩
    simp [blockCut,Real.smoothTransition.one_of_one_le ((one_le_div dp).mpr (by linarith : D≤t-a)),
      Real.smoothTransition.one_of_one_le ((one_le_div dp).mpr (by linarith : D≤t-b))]

theorem blockCut_plateau {a b D t : ℝ} (dp : 0<D) (h : a+D≤t) (ht : t≤b) :
    blockCut a b D t=1 := by
  simp [blockCut,Real.smoothTransition.one_of_one_le ((one_le_div dp).mpr (by linarith : D≤t-a)),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) dp.le)]

private def stepC (t : ℝ) : ℂ := Real.smoothTransition t
@[fun_prop] private theorem stepC_smooth {n : ℕ∞} : ContDiff ℝ n stepC :=
  Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff

private theorem step_bound (i : ℕ) : ∃ A : ℝ, 1≤A ∧ ∀ t, ‖iteratedDeriv i stepC t‖≤A := by
  obtain ⟨B,bound⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (ContDiff.continuous_iteratedDeriv' i stepC_smooth).continuousOn
  refine ⟨max 1 B,le_max_left ..,?_⟩; intro t
  by_cases ht : t∈Icc (0:ℝ) 1
  · exact (bound t ht).trans (le_max_right ..)
  by_cases l : t<0
  · have eq : stepC =ᶠ[𝓝 t] fun _ ↦ (0:ℂ) := by
      filter_upwards [gt_mem_nhds l] with x hx; simp [stepC,Real.smoothTransition.zero_of_nonpos hx.le]
    rw [eq.iteratedDeriv_eq i]; simp
  · have r : 1<t := lt_of_not_ge fun h ↦ ht ⟨le_of_not_gt l,h⟩
    have eq : stepC =ᶠ[𝓝 t] fun _ ↦ (1:ℂ) := by
      filter_upwards [lt_mem_nhds r] with x hx; simp [stepC,Real.smoothTransition.one_of_one_le hx.le]
    rw [eq.iteratedDeriv_eq i,iteratedDeriv_const]; split <;> simp

private theorem step_bounds (J : ℕ) : ∃ A : ℝ, 1≤A ∧ ∀ i≤J, ∀ t, ‖iteratedDeriv i stepC t‖≤A := by
  induction J with
  | zero => obtain ⟨A,h,b⟩ := step_bound 0; exact ⟨A,h,fun i hi ↦ Nat.le_zero.mp hi ▸ b⟩
  | succ j ih =>
    obtain ⟨A,h,b⟩ := ih; obtain ⟨B,_,e⟩ := step_bound (j+1)
    refine ⟨max A B,h.trans (le_max_left ..),?_⟩
    intro i hi t
    rcases Nat.lt_or_eq_of_le hi with lt|rfl
    · exact (b i (by omega) t).trans (le_max_left ..)
    · exact (e t).trans (le_max_right ..)

private def ramp (a D t : ℝ) := stepC (D⁻¹*(t-a))
@[fun_prop] private theorem ramp_smooth (a D : ℝ) {n : ℕ∞} : ContDiff ℝ n (ramp a D) := by
  unfold ramp; fun_prop
private theorem ramp_bound {i : ℕ} {A D : ℝ} (dp : 0<D) (h : ∀ t, ‖iteratedDeriv i stepC t‖≤A) (a t : ℝ) :
    ‖iteratedDeriv i (ramp a D) t‖≤A/D^i := by
  unfold ramp
  rw [iteratedDeriv_comp_sub_const (f:=fun x : ℝ ↦ stepC (D⁻¹*x)),iteratedDeriv_comp_const_smul stepC_smooth]
  simp only [norm_smul,Real.norm_eq_abs,inv_pow,abs_of_pos (inv_pos.mpr (pow_pos dp i))]
  rw [div_eq_inv_mul]; gcongr; apply h

/-- One jet budget works for all translates whose transition width is at least
half the height window's derivative scale. -/
theorem blockCut_windows (J : ℕ) : ∃ W : ℝ, 0≤W ∧ ∀ {Y D a b : ℝ}, 0<D →
    0<Y/Real.log Y → Y/Real.log Y ≤ 2*D → a≤b → Y/4≤a → b+D≤2*Y →
    Window Y W J (fun t ↦ (blockCut a b D t:ℂ)) := by
  obtain ⟨A,ap,bs⟩ := step_bounds J
  refine ⟨(A+A)*2^J,by positivity,?_⟩
  intro Y D a b dp yp scale ab l r
  have eq : (fun t ↦ (blockCut a b D t:ℂ))=ramp a D-ramp b D := by
    funext t; simp [blockCut,ramp,stepC,div_eq_inv_mul]
  constructor
  · rw [eq]; exact (ramp_smooth ..).sub (ramp_smooth ..)
  · intro t ht
    have mem := blockCut_support ab dp (show t∈Function.support (blockCut a b D) from
      fun z ↦ ht (by change ((blockCut a b D t:ℝ):ℂ)=0; rw [z]; simp))
    exact ⟨l.trans mem.1.le,mem.2.trans r⟩
  · intro i hi t
    rw [eq,iteratedDeriv_sub (ramp_smooth a D).contDiffAt (ramp_smooth b D).contDiffAt]
    apply (norm_sub_le ..).trans
    apply (add_le_add (ramp_bound dp (bs i hi) a t) (ramp_bound dp (bs i hi) b t)).trans
    rw [←add_div,le_div_iff₀ (pow_pos yp i)]
    calc
      _ ≤ (A+A)/D^i*(2*D)^i := by gcongr
      _ = (A+A)*2^i := by rw [mul_pow]; field_simp
      _ ≤ _ := by gcongr; norm_num

end Levinson.Young
