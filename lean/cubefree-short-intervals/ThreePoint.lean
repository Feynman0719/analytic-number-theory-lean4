import TwoPoint
namespace Cubefree
noncomputable def triple (u a b : ℝ) : ℝ :=
  b^5/(u^3*(u+b)^3)-a^5/(u^3*(u+a)^3)-(b-a)^5/((u+a)^3*(u+b)^3)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem triple_lower {u a b : ℝ} (hu : 0<u) (ha : 0<a) (hb : a+2≤b) :
    10*a^3*b/(u+b)^6 ≤ triple u a b := by
  obtain ⟨d, hd, rfl⟩ := exists_nonneg_add_of_le hb
  unfold triple
  field_simp
  ring_nf
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem triple_upper {u a b : ℝ} (hu : 0<u) (ha : 0<a) (hab : a≤b) :
    triple u a b ≤ (15/16)*b^5/u^6 := by
  have hb := ha.trans_le hab
  have H := shape_kernel (a/b) (b/u) (by positivity) ((div_le_one hb).2 hab) (by positivity)
  have eqn : triple u a b =
      (b^5/u^6) * (((1+a/b*(b/u))^3-(a/b)^5*(1+b/u)^3-(1-a/b)^5) /
       ((1+b/u)^3*(1+a/b*(b/u))^3)) := by
    unfold triple
    have he : a/b*(b/u)=a/u := by field_simp
    rw [he]
    field_simp
  rw [eqn]
  convert mul_le_mul_of_nonneg_left H (show 0 ≤ b^5/u^6 by positivity) using 1
  ring
end Cubefree
