module

public import W10DualCellCoeff
public import W10DualModes

@[expose] public section

namespace W10DualActualModes
open Real Set
open scoped BigOperators
noncomputable section

/-- Identification of the real part of the actual normalized spectral
coefficient with the finite DFT and its triangular sinc-squared factor. -/
theorem identify {N : ℕ} (hn : 0 < N) (a v : Fin N → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hv : ∀ j, 0 ≤ v j) {d p : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hper : p=(N:ℝ)*d) (n : ℤ) :
    (W10DualWholePairing.coeff p (W10DualGridPeriod.cell
      (fun j => W10DualVertex.base (a j) (v j) d) d p) n).re =
      W10DualModes.unscaled a v d n / p := by
  rw [W10DualCellCoeff.coefficients a v ha hv hd hp n]
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have arg (j : Fin N) : (2*π*(n:ℝ)/p)*((j:ℝ)*d) = W10DualModes.phase N n j.val := by
    rw [hper]; unfold W10DualModes.phase
    push_cast
    field_simp

  have half : (2*π*(n:ℝ)/p)*d/2 = π*(n:ℝ)/(N:ℝ) := by
    rw [hper]
    field_simp
  simp_rw [half,arg,add_mul]
  rw [Finset.sum_add_distrib, W10DualModes.unscaled, W10DualModes.gridDFT,
    W10DualModes.gridDFT, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end W10DualActualModes
