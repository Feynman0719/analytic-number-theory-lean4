import Dual
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Gabriel
theorem finite_interval {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f half)
    {A B x H V c₀ c₁ L R : ℝ}
    (hA : 0<A) (hAB : A<B) (hx : x∈Icc A B) (hv : H≤V)
    (h₀ : 0<c₀) (h₀' : c₀<1) (h₁ : 0<c₁) (h₁' : c₁<1)
    (hL : 0≤L) (hR : 0≤R)
    (bounded : ∃ M : ℝ, ∀ z : ℂ, z.re∈Icc A B → ‖f z‖≤M)
    (left : ∀ z : ℂ, z.re=A → (moment f z H V (1/c₀))^c₀≤L)
    (right : ∀ z : ℂ, z.re=B → (moment f z H V (1/c₁))^c₁≤R) :
    let w := (x-A)/(B-A)
    let c := (1-w)*c₀+w*c₁
    (moment f (x:ℂ) H V (1/c))^c ≤ L^(1-w)*R^w := by
  let w := (x-A)/(B-A)
  have w₀ : 0≤w := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hAB).le
  have w₁ : w≤1 := (div_le_one (sub_pos.mpr hAB)).mpr (by linarith [hx.2])
  let c := (1-w)*c₀+w*c₁
  have hc : 0<c := by
    dsimp [c]
    rcases w₀.eq_or_lt with h|h
    · simpa [← h] using h₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr w₁) h₀.le) (mul_pos h h₁)
  let p := 1/c
  have hp : 0<p := one_div_pos.mpr hc
  have pc : p*c=1 := one_div_mul_cancel hc.ne'
  let l := p*(c₀-c₁)/(B-A)
  let d := p*(1-c₀)-l*A
  have e₀ : l*A+d=p*(1-c₀) := by dsimp [d];ring
  have e₁ : l*B+d=p*(1-c₁) := by dsimp [d,l]; field_simp [(sub_pos.mpr hAB).ne'];ring
  have ex : l*x+d=p-1 := by
    calc
      _ = p-p*((1-w)*c₀+w*c₁) := by dsimp [l,d,w];ring
      _ = _ := by rw [show p*((1-w)*c₀+w*c₁)=1 from pc]
  let U (t : ℝ) := f (shift (x:ℂ) t)
  let M := moment f (x:ℂ) H V p
  have hm : 0≤M := intervalIntegral.integral_nonneg_of_forall hv fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have cu : Continuous U := slice_cont hf (hA.trans_le hx.1)
  obtain ⟨a,b⟩ := mass_limits cu hv hp
  have est (n : ℕ) := pair_bound hf (tester_cont cu n) (tester_norm U n) (radius_cont cu n) (radius_pos U n)
    hA hAB hx hv h₀ h₀' h₁ h₁' e₀ e₁ bounded left right
  have limit : M≤(L*M^(1-c₀))^(1-w)*(R*M^(1-c₁))^w := by
    apply le_of_tendsto_of_tendsto' b
      (((a.rpow_const (Or.inr (sub_nonneg.mpr h₀'.le))).const_mul L).rpow_const (Or.inr (sub_nonneg.mpr w₁)) |>.mul
       (((a.rpow_const (Or.inr (sub_nonneg.mpr h₁'.le))).const_mul R).rpow_const (Or.inr w₀)))
    intro n
    exact (pair_at (f:=f) hv ex n).ge.trans (est n)
  change M^c≤L^(1-w)*R^w
  rcases hm.eq_or_lt with h|h
  · rw [← h,Real.zero_rpow hc.ne']; positivity
  · rw [Real.mul_rpow hL (Real.rpow_nonneg hm _),Real.mul_rpow hR (Real.rpow_nonneg hm _),
        ← Real.rpow_mul hm,← Real.rpow_mul hm] at limit
    have powers : M^((1-c₀)*(1-w))*M^((1-c₁)*w) = M^(1-c) := by
      rw [← Real.rpow_add h]; congr 1; dsimp [c];ring
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos h (1-c))).mp
    rw [← Real.rpow_add h,show c+(1-c)=1 by ring,Real.rpow_one]
    calc
      _ ≤ _ := limit
      _ = _ := by rw [← powers];ring
end Gabriel
