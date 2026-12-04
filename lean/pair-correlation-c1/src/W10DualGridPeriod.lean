module

public import W10DualWholePairing
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace W10DualGridPeriod
open MeasureTheory
noncomputable section

/-- Cell in normalized Fourier coordinates. The j-th unshifted finite measure
is first translated by j*d and then scaled to the unit period. -/
def cell {N : ℕ} (b : Fin N → Measure ℝ) (d p : ℝ) : Measure ℝ :=
  Measure.sum fun j => (b j).map (fun x : ℝ => (x+(j:ℝ)*d)/p)

/-- Each actual lattice site occurs once; its raw measure is translated in
physical coordinates. -/
def lattice {N : ℕ} [NeZero N] (b : Fin N → Measure ℝ) (d : ℝ) : Measure ℝ :=
  Measure.sum fun m : ℤ => (b ((Int.divModEquiv N m).2)).map (fun x : ℝ => x+(m:ℝ)*d)

theorem identify {N : ℕ} [NeZero N] (b : Fin N → Measure ℝ) (d p : ℝ)
    (hp : 0 < p) (hper : (N:ℝ)*d = p) :
    W10DualWholePairing.spectralMeasure p (cell b d p) = lattice b d := by
  let trans (k : ℤ) := fun x : ℝ => x+(k:ℝ)
  let phys := fun x : ℝ => p*x
  let normed (j : Fin N) := fun x : ℝ => (x+(j:ℝ)*d)/p
  let component (k : ℤ) (j : Fin N) := (b j).map (fun x : ℝ => x+((k:ℝ)*N+j)*d)
  have ms (k : ℤ) : Measurable (trans k) := by dsimp [trans]; fun_prop
  have mf : Measurable phys := by dsimp [phys]; fun_prop
  have mn (j : Fin N) : Measurable (normed j) := by dsimp [normed]; fun_prop
  change Measure.map phys (Measure.sum fun k => Measure.map (trans k)
    (Measure.sum fun j => Measure.map (normed j) (b j))) = _
  rw [Measure.map_sum mf.aemeasurable]
  have single (k : ℤ) : Measure.map phys (Measure.map (trans k)
        (Measure.sum fun j => Measure.map (normed j) (b j))) = Measure.sum (component k) := by
    rw [Measure.map_sum (ms k).aemeasurable, Measure.map_sum mf.aemeasurable]
    congr 1
    funext j
    rw [Measure.map_map (ms k) (mn j), Measure.map_map mf ((ms k).comp (mn j))]
    congr 1
    funext x
    dsimp [phys,trans,normed,component]
    field_simp
    rw [← hper]
    ring
  simp_rw [single]
  rw [Measure.sum_sum, lattice, ← Measure.sum_comp_equiv (Int.divModEquiv N).symm]
  congr 1
  funext q
  change component q.1 q.2 = (b ((Int.divModEquiv N) ((Int.divModEquiv N).symm q)).2).map _
  rw [Equiv.apply_symm_apply]
  simp only [Int.divModEquiv_symm_apply]
  simp [component, Int.cast_add, Int.cast_mul]

end
end W10DualGridPeriod
