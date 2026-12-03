import Cubefree
namespace Cubefree
noncomputable def four (u a b : ℝ) : ℝ :=
  (-3*b*u+3*a*b-a^2)/u^3 + (3*b*u+6*a*b+a^2)/(u+a)^3 +
  (-3*b*(u+b)+3*a*b+a^2)/(u+b)^3 + (3*b*(u+b)+6*a*b-a^2)/(u+a+b)^3

set_option maxHeartbeats 0 in
theorem four_estimates {u a b : ℝ} (ha : 0<a) (hab : a ≤ b) (hu : 100*b ≤ u) :
    24*a^3*b^3/(u+a+b)^7 ≤ four u a b ∧ four u a b ≤ 30*a^3*b^3/u^7 := by
  obtain ⟨d, hd, rfl⟩ := exists_nonneg_add_of_le hab
  obtain ⟨e, he, rfl⟩ := exists_nonneg_add_of_le hu
  unfold four
  constructor <;> field_simp <;> ring_nf <;>
    apply sub_nonneg.mp <;> ring_nf <;> positivity
end Cubefree
