import Smooth
import TailCheck
import ZPoly
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace SplineGap
def zdiff : List ℤ → List ℤ
  | [] => []
  | _::p => zadd p (0::zdiff p)
theorem zdiffSpec (p : List ℤ) (x : ℝ) : HasDerivAt (zval p) (zval (zdiff p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const x 0
  | cons a p ih =>
    rw [zdiff,zaddSpec,zval]
    convert (((hasDerivAt_id x).mul ih).const_add (a:ℝ)) using 1
    · rfl
    · simp
private theorem actualRow (m : ℕ) (p : List ℤ) (hlen : p.length=14) (hc : coeffMatch m p = true)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    W (((m:ℝ)+u)/28) = zval p u / (unitScale:ℝ) := by
  have h := witnessCell (m:ℤ) hu.1 hu.2
  simp only [Int.cast_natCast] at h
  rw [h,zval_eq,checkedValue m p hlen hc]
  norm_num [unitScale]
theorem rowClosure (m : ℕ) (p : List ℤ) (hlen : p.length=14) (hc : coeffMatch m p = true)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    W (((m:ℝ)+u)/28) = zval p u / (unitScale:ℝ) := by
  have h : Set.EqOn (fun u : ℝ => W (((m:ℝ)+u)/28)) (fun u => zval p u/(unitScale:ℝ)) (Set.Ioo 0 1) :=
    fun _ hu => actualRow _ _ hlen hc hu
  have hz : Continuous (zval p) := continuous_iff_continuousAt.mpr fun x => (zdiffSpec p x).continuousAt
  have e := h.closure (W_continuous.comp ((continuous_const.add continuous_id).div_const _)) (hz.div_const _)
  rw [closure_Ioo (by norm_num)] at e
  exact e hu
private def unscale (m : ℕ) (x : ℝ) := 28*x-m
private theorem unscaleDeriv (m : ℕ) (x : ℝ) : HasDerivAt (unscale m) 28 x := by
  unfold unscale
  simpa only [id_eq,mul_one] using (((hasDerivAt_id x).const_mul 28).sub_const (m:ℝ))
private theorem rowDerivative (m : ℕ) (p : List ℤ) (hlen : p.length=14) (hc : coeffMatch m p = true)
    {x : ℝ} (h : unscale m x ∈ Set.Ioo 0 1) :
    deriv W x = zval (zdiff p) (unscale m x)*28/(unitScale:ℝ) := by
  have hopen : IsOpen ((unscale m) ⁻¹' Set.Ioo 0 1) := isOpen_Ioo.preimage
    (show Continuous (unscale m) by unfold unscale; fun_prop)
  have e : W =ᶠ[𝓝 x] fun t => zval p (unscale m t)/(unitScale:ℝ) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    have r := actualRow m p hlen hc ht
    simpa [unscale] using r
  exact (((zdiffSpec p _).comp x (unscaleDeriv m x)).div_const _).congr_of_eventuallyEq e |>.deriv

theorem rowDerivatives (m : ℕ) (p : List ℤ) (hlen : p.length=14) (hc : coeffMatch m p = true)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    let x := ((m:ℝ)+u)/28
    deriv W x = 28*zval (zdiff p) u/(unitScale:ℝ) ∧
    deriv (deriv W) x = 784*zval (zdiff (zdiff p)) u/(unitScale:ℝ) := by
  let x := ((m:ℝ)+u)/28
  have hx : unscale m x = u := by dsimp [unscale,x]; ring
  have hopen : IsOpen ((unscale m) ⁻¹' Set.Ioo 0 1) := isOpen_Ioo.preimage
    (show Continuous (unscale m) by unfold unscale; fun_prop)
  have hxu : unscale m x ∈ Set.Ioo 0 1 := hx ▸ hu
  have e : deriv W =ᶠ[𝓝 x] fun t => zval (zdiff p) (unscale m t)*28/(unitScale:ℝ) := by
    filter_upwards [hopen.mem_nhds hxu] with t ht using rowDerivative m p hlen hc ht
  have h₂ := (((((zdiffSpec (zdiff p) _).comp x (unscaleDeriv m x)).mul_const 28).div_const _).congr_of_eventuallyEq e).deriv
  constructor
  · rw [rowDerivative m p hlen hc hxu,hx,mul_comm]
  · rw [h₂,hx]; ring
end SplineGap
