import Closure
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
set_option autoImplicit false
open Complex Set Filter
open scoped Topology BigOperators
namespace ShortPrimes

/-- Both signs of the ordinate are included; each point occurs once. -/
def stripZeros (U : ℝ) : Set ℂ :=
  {p | 0 ≤ p.re ∧ p.re ≤ 1 ∧ |p.im| ≤ U ∧ riemannZeta p = 0}

theorem stripZeros_finite (U : ℝ) : (stripZeros U).Finite := by
  have K := (isCompact_Icc (a := (0:ℝ)) (b := 1)).reProdIm
    (isCompact_Icc (a := -U) (b := U))
  apply K.inter_riemannZetaZeros_finite.subset
  intro p hp
  obtain ⟨a,b,c,d⟩ := hp
  exact ⟨⟨⟨a,b⟩, abs_le.mp c⟩, d⟩

/-- The ordinate is independent of both real endpoints. -/
theorem common_height {T : ℝ} (ht : 0<T) :
    ∃ U ∈ Ioo T (2*T), ∀ p : ℂ, 0≤p.re → p.re≤1 → riemannZeta p=0 → |p.im|≠U := by
  obtain ⟨U,hU,h⟩ := (Ioo_infinite (show T<2*T by linarith)).exists_notMem_finite
    ((stripZeros_finite (2*T)).image (fun p : ℂ => |p.im|))
  refine ⟨U,hU,?_⟩
  intro p a b z eq
  exact h ⟨p,⟨a,b,eq ▸ hU.2.le,z⟩,eq⟩

def weight (x y : ℝ) (s : ℂ) := ((y:ℂ)^s-(x:ℂ)^s)/s

theorem zero_residue {p : ℂ} (hp : riemannZeta p=0) (hp0 : p≠0)
    {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    residue (fun s => -(weight x y s)*logDeriv riemannZeta s) p =
      -(weight x y p)*(analyticOrderNatAt riemannZeta p : ℂ) := by
  have ha := analyticOn_riemannZeta p (show p≠1 from fun h => riemannZeta_one_ne_zero (h ▸ hp))
  have ord : meromorphicOrderAt riemannZeta p =
      ((analyticOrderNatAt riemannZeta p : ℤ) : WithTop ℤ) := by
    rw [ha.meromorphicOrderAt_eq, ← (Ingham.multiplicity_spec hp).2]
    simp
  have H := tendsto_mul_self_of_sub_principal_isBigO_one
    (logDeriv_sub_principal_isBigO_one_of_meromorphicOrderAt ha.meromorphicAt ord)
  have W : ContinuousAt (fun s => -(weight x y s)) p :=
    (((continuousAt_const_cpow (by exact_mod_cast hy.ne')).sub
      (continuousAt_const_cpow (by exact_mod_cast hx.ne'))).div continuousAt_id hp0).neg
  apply residue_eq_of_tendsto
  simpa [mul_left_comm] using (W.tendsto.mono_left nhdsWithin_le_nhds).mul H

def zeroTerm (x y U : ℝ) : ℂ :=
  ∑ p ∈ (stripZeros_finite U).toFinset, weight x y p * (analyticOrderNatAt riemannZeta p : ℂ)

/-- Correction from half-weight at an integer endpoint to the right-continuous ψ. -/
def halfJump (x : ℝ) : ℝ :=
  if x = (⌊x⌋₊ : ℝ) then ArithmeticFunction.vonMangoldt ⌊x⌋₊ / 2 else 0

theorem halfJump_bounds {x : ℝ} (hx : 1≤x) :
    0≤halfJump x ∧ halfJump x≤Real.log x/2 := by
  unfold halfJump
  split_ifs with h
  · exact ⟨by positivity, by calc
      _ ≤ Real.log (⌊x⌋₊:ℝ)/2 := by linarith [ArithmeticFunction.vonMangoldt_le_log (n := ⌊x⌋₊)]
      _ = _ := by rw [← h]⟩
  · exact ⟨le_rfl, by have := Real.log_nonneg hx; linarith⟩

theorem two_endpoint_correction {x y : ℝ} (hx : 1≤x) (hxy : x≤y) :
    |(Chebyshev.psi y-Chebyshev.psi x) -
      ((Chebyshev.psi y-halfJump y)-(Chebyshev.psi x-halfJump x))| ≤ Real.log y/2 := by
  obtain ⟨a,b⟩ := halfJump_bounds hx
  obtain ⟨c,d⟩ := halfJump_bounds (hx.trans hxy)
  have H := Real.log_le_log (by linarith : 0<x) hxy
  rw [abs_le]
  constructor <;> linarith

end ShortPrimes
