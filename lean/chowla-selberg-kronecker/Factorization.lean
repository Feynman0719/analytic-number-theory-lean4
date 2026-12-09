import ClassLimit

open NumberField
open scoped LSeries.notation

namespace KroneckerClass

theorem factorization_of_ideal_counts (K : Type*) [Field K] [NumberField K]
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (counts : ∀ n : ℕ, n ≠ 0 →
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) =
        (1 ⍟ (fun k : ℕ ↦ χ (k : ZMod N))) n) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * χ.LFunction s := by
  rw [dedekindZeta, LSeries_congr (fun {n} hn ↦ counts n hn) s,
    LSeries_convolution' (LSeriesSummable_one_iff.mpr hs) (ZMod.LSeriesSummable_of_one_lt_re χ hs),
    LSeries_one_eq_riemannZeta hs, χ.LFunction_eq_LSeries hs]

end KroneckerClass
