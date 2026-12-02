import Stage6Check
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Gabriel
namespace ShortPrimes

theorem interpolate_squares {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f half)
    {β x e T L R : ℝ} (hβ : 1<β) (hx : x∈Icc (1/2) β) (hT : 0≤T)
    (hl : 0≤L) (hr : 0≤R)
    (bounded : ∃ M : ℝ, ∀ z : ℂ, z.re∈Icc (1/2) β → ‖f z‖≤M)
    (left : ∀ z : ℂ, z.re=1/2 → moment f z e (T+e) 2≤L)
    (right : ∀ z : ℂ, z.re=β → moment f z e (T+e) 2≤R) :
    moment f (x:ℂ) e (T+e) 2 ≤ L^(1-weight β x)*R^(weight β x) := by
  let w := weight β x
  have nn (z : ℂ) : 0 ≤ moment f z e (T+e) 2 := intervalIntegral.integral_nonneg_of_forall
    (by linarith) (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have g := finite_interval hf (by norm_num : (0:ℝ)<1/2) (by linarith : 1/2<β) hx
    (by linarith : e≤T+e) (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
    (Real.rpow_nonneg hl (1/2)) (Real.rpow_nonneg hr (1/2)) bounded
    (fun z hz => by norm_num only [show (1:ℝ)/(1/2)=2 by norm_num]; exact Real.rpow_le_rpow (nn z) (left z hz) (by norm_num))
    (fun z hz => by norm_num only [show (1:ℝ)/(1/2)=2 by norm_num]; exact Real.rpow_le_rpow (nn z) (right z hz) (by norm_num))
  change moment f (x:ℂ) e (T+e) (1/((1-w)*(1/2)+w*(1/2)))^((1-w)*(1/2)+w*(1/2)) ≤
    (L^(1/2:ℝ))^(1-w)*(R^(1/2:ℝ))^w at g
  rw [show (1-w)*(1/2)+w*(1/2)=1/2 by ring,show (1:ℝ)/(1/2)=2 by norm_num] at g
  have p := Real.rpow_le_rpow (Real.rpow_nonneg (nn _) _) g (by norm_num : (0:ℝ)≤2)
  rw [← Real.rpow_mul (nn _),show (1/2:ℝ)*2=1 by norm_num,Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hl,← Real.rpow_mul hr,
    ← Real.rpow_mul hl,← Real.rpow_mul hr] at p
  convert p using 2 <;> congr 1 <;> ring
end ShortPrimes
