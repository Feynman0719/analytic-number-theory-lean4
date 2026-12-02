import RectangleShift
import PerronBound
noncomputable section
set_option autoImplicit false
open Complex MeasureTheory Filter ArithmeticFunction Salt.MR Set
open scoped Topology BigOperators
namespace ShortPrimes

def scale : ℂ := 2*(Real.pi:ℂ)*I
def cutoffTerm (x : ℝ) (n : ℕ) : ℂ :=
  if n ∈ Finset.Ioc 0 ⌊x⌋₊ then (vonMangoldt n:ℂ) else 0

theorem cutoff_hasSum (x : ℝ) : HasSum (cutoffTerm x) (Chebyshev.psi x:ℂ) := by
  classical
  have h : HasSum (cutoffTerm x) (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, cutoffTerm x n) := hasSum_sum_of_ne_finset_zero (s := Finset.Ioc 0 ⌊x⌋₊)
    (f := cutoffTerm x) (fun n hn => by simp [cutoffTerm,hn])
  convert h using 1
  rw [Chebyshev.psi,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun n hn => by simp [cutoffTerm,hn]

def perronRemainderTerm (x y c U : ℝ) (n : ℕ) : ℂ :=
  scale*(cutoffTerm y n-cutoffTerm x n) - (vonMangoldt n:ℂ)*
    (perronContour (y/n) c U-perronContour (x/n) c U)

theorem remainder_series {x y c : ℝ} (hx : 0<x) (hy : 0<y) (hc : 1<c) (U : ℝ) :
    HasSum (perronRemainderTerm x y c U)
      (scale*((Chebyshev.psi y:ℂ)-Chebyshev.psi x)-lineIntegral x y c U) :=
  (((cutoff_hasSum y).sub (cutoff_hasSum x)).mul_left scale).sub (perron_line_series hx hy hc U)

def edgeRemainder (x y c U : ℝ) : ℂ :=
  let F := fun s => -(weight x y s)*logDeriv riemannZeta s
  HIntegral F (-(1/2)) c U - HIntegral F (-(1/2)) c (-U) + VIntegral F (-(1/2)) (-U) U

/-- Exact explicit formula at the actual real endpoints. The discrepancy is
split into a convergent Perron series and three named contour integrals. -/
theorem explicit_with_remainders {x y c U : ℝ} (hx : 0<x) (hy : 0<y) (hc : 1<c) (hu : 0<U)
    (clear : ∀ p : ℂ, 0≤p.re → p.re≤1 → riemannZeta p=0 → |p.im|≠U) :
    (Chebyshev.psi y:ℂ)-Chebyshev.psi x = (y:ℂ)-x-zeroTerm x y U +
      (edgeRemainder x y c U + ∑' n, perronRemainderTerm x y c U n)/scale := by
  have shift := contour_shift hx hy hc hu clear
  let F := fun s => -(weight x y s)*logDeriv riemannZeta s
  have nz : scale≠0 := by simp [scale,Real.pi_ne_zero]
  change (1/scale) * (HIntegral F (-(1/2)) c (-U) - HIntegral F (-(1/2)) c U +
    lineIntegral x y c U - VIntegral F (-(1/2)) (-U) U) = _ at shift
  rw [(remainder_series hx hy hc U).tsum_eq]
  change _ = _ + (HIntegral F (-(1/2)) c U-HIntegral F (-(1/2)) c (-U)+
    VIntegral F (-(1/2)) (-U) U+_)/scale
  field_simp [nz] at shift ⊢
  linear_combination shift

theorem common_explicit_formula : ∃ G : ℝ, 0<G ∧ ∀ T : ℝ, 2≤T →
    ∃ U ∈ Ioo T (2*T), (∀ p : ℂ, riemannZeta p=0 →
      1/(4*(1+3*G*Real.log (3*T))) ≤ abs (U - |p.im|)) ∧
      ∀ x h c : ℝ, 0<x → 0<h → 1<c →
      (Chebyshev.psi (x+h):ℂ)-Chebyshev.psi x = (h:ℂ)-zeroTerm x (x+h) U +
        (edgeRemainder x (x+h) c U + ∑' n, perronRemainderTerm x (x+h) c U n)/scale := by
  obtain ⟨G,hG,H⟩ := separated_common_height
  refine ⟨G,hG,?_⟩
  intro T hT
  obtain ⟨U,hu,gap⟩ := H T hT
  refine ⟨U,hu,gap,?_⟩
  intro x h c hx hh hc
  have pos : 0<1/(4*(1+3*G*Real.log (3*T))) := by have := Real.log_nonneg (by linarith : 1≤3*T); positivity
  have clear (p : ℂ) (_ : 0≤p.re) (_ : p.re≤1) (hz : riemannZeta p=0) : |p.im|≠U := by
    intro he
    have gap' := gap p hz
    rw [he,sub_self,abs_zero] at gap'
    linarith
  simpa using explicit_with_remainders hx (add_pos hx hh) hc (by linarith [hu.1]) clear
end ShortPrimes
