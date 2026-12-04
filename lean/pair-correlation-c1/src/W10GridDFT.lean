module

public import W10GridSinc
public import W10DualCellDefs
public import W10DualStoredCos

@[expose] public section

namespace W10GridSound
open W10DualFixedPoint W10DualModes W10DualCells
noncomputable section
open scoped BigOperators

theorem dft_ident {n : ℕ} (den r : ℕ) (a : Array ℕ) (original : List ℕ)
    (ident : ∀ j : Fin n, a[foldIndex n j.val]! = numerator original j) :
    gridDFT (weight (N:=n) original den) r = realDot n r a n / den := by
  rw [gridDFT, realDot,←Fin.sum_univ_eq_sum_range,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [weight,←ident]
  simp only [W10DualModes.phase,phase,Nat.cast_mul, Int.cast_natCast]
  ring

theorem from_integer_checks {n r s den : ℕ} (hn : 0<n) (hr : 0<r) (hs : 0<s)
    (hden : 0<den) (half : 2*r ≤ n)
    (a v : Array ℕ) (c : Array ℤ) (aa vv : List ℕ)
    (idA : ∀ j : Fin n, a[foldIndex n j.val]! = numerator aa j)
    (idV : ∀ j : Fin n, v[foldIndex n j.val]! = numerator vv j)
    (hc : ∀ j, 2*j ≤ n → (c[j]! : ℝ) - (err:ℝ) ≤ (scale:ℝ)*Real.cos (phase n j))
    (hm : finiteMargin n s den a v c r = true) :
    0 ≤ gridDFT (weight (N:=n) aa den) r ∧
    0 ≤ unscaled (weight (N:=n) aa den) (weight vv den) (1/(s:ℝ)) r := by
  have h := margin_real n r s den hn a v c hc (by positivity) (factor_upper n r s hn hr hs _ (hc r half)) hm
  have hd : 0 < (den:ℝ) := by exact_mod_cast hden
  have hz : 0 ≤ 1*(den:ℝ)/10^8 := by positivity
  rw [unscaled,dft_ident den r a aa idA,dft_ident den r v vv idV]
  constructor
  · exact div_nonneg (hz.trans h.1.le) hd.le
  · push_cast
    have h₂ := div_nonneg (hz.trans h.2.le) hd.le
    convert h₂ using 1 ; ring

end
end W10GridSound
