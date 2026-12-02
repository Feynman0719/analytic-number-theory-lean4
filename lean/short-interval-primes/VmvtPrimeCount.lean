/-
Copyright (c) 2026 Salt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VmvtPrimeEff
namespace Salt.Vmvt
theorem primes_in_Ioc_ge : ∃ c : ℝ, 0<c ∧ ∃ y₀ : ℕ, ∀ y : ℕ, y₀≤y →
    c*y/Real.log y ≤ (((Finset.Ioc y (2*y)).filter Nat.Prime).card:ℝ) := by
  obtain ⟨Y,_,h⟩ := primes_in_Ioc_eff
  refine ⟨1/8,by norm_num,Y,fun y hy => ?_⟩
  convert h y hy using 1; ring
end Salt.Vmvt
