import BlockSharp
namespace Cubefree.Improved
open Finset
local notation "λ₀" => (26/25:ℝ)
local notation "r₀" => (9871/10000:ℝ)

noncomputable def alpha (K d : ℝ) := 2/(25*d)+K*d^6/(4185/100)
noncomputable def fee (s K d a P G Z W : ℝ) :=
  max (alpha K d-a) 0*s/P+(119/100)*K*d^2*G/Z+13*d*W

theorem geometric_finite (N : ℕ) : ∑ j∈range N,r₀^j = (1-r₀^N)/(1-r₀) := by
  apply (eq_div_iff (by norm_num)).2
  exact geom_sum_mul_neg .. 

theorem block_fee {y h p P q d K Z U G W a : ℝ} (N : ℕ) (hy : 0<y) (pp : 0<P) (py : P ≤ p)
    (eh : h=p*y^30) (hs : h ≤ 3*(y^210)^(2/3:ℝ)) (qm : 8 ≤ q) (big : 8000 ≤ q*h)
    (dp : 0<d) (kp : 0 ≤ K) (zp : 0<Z) (cb : Z^3 ≤ q*P)
    (db : 100 ≤ d*(q*P)) (ck : q/25 ≤ K*(q/3-2*λ₀^2)) (kmin : 3/25 ≤ K)
    (upos : 0 ≤ U) (umax : U ≤ y^60) (wu : U ≤ W*(y^30*h))
    (geom : (∑ j∈range N,r₀^j) ≤ G) (cap : ∀ j<N, q*h*λ₀^j ≤ U) :
    (∑ j∈range N, ((shell (y^210) h (q*h*λ₀^j)).card:ℝ))  ≤ 
      (2+a*y^30+20*h/y^10)*N + fee N K d a P G Z W*h := by
  have p0 := pp.trans_le py
  have hp : 0<h := eh ▸ (mul_pos p0 (pow_pos hy 30))
  have qp : 0 ≤ q := by linarith
  have base := mul_le_mul_of_nonneg_right (cb.trans (mul_le_mul_of_nonneg_left py qp)) (pow_nonneg hy.le 30)
  have b := mul_le_mul_of_nonneg_right (db.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left py qp) dp.le)) (pow_nonneg hy.le 30)
  have core := block_sharp (M:=q*h) (δ:=d) (K:=K) (Z:=Z) N hy hp.le hs
    (mul_le_mul_of_nonneg_right qm hp.le) big dp kp zp
    (by rw [eh]; linarith only [base]) (by rw [eh]; linarith only [b])
    (fun u hu => by
      have ck' := mul_le_mul_of_nonneg_right ck hp.le
      have e := mul_nonneg (show 0 ≤ K/3-1/25 by linarith) (sub_nonneg.mpr hu)
      nlinarith only [ck',e])
    upos umax geom cap
  have small := (div_le_iff₀ (pow_pos hy 30)).2 (show U ≤ W*h*y^30 by linarith only [wu])
  have s := mul_le_mul_of_nonneg_left small (show 0 ≤ 13*d by positivity)
  have delta := le_max_left (alpha K d-a) 0
  have ep := mul_le_mul_of_nonneg_right delta (show 0 ≤ (N:ℝ)*y^30 by positivity)
  have e := mul_le_mul_of_nonneg_left (show P*y^30 ≤ h by rw [eh]; exact mul_le_mul_of_nonneg_right py (by positivity))
    (show 0 ≤ max (alpha K d-a) 0*N/P by positivity)
  have eq : max (alpha K d-a) 0*N/P*(P*y^30)=max (alpha K d-a) 0*N*y^30 := by field_simp
  rw [eq] at e
  unfold fee
  change _ ≤ (2+alpha K d*y^30+20*h/y^10)*N+13*d*U/y^30+(119/100)*K*d^2*h*G/Z at core
  generalize alpha K d = aa at *
  simp only [div_eq_mul_inv] at core s ep e ⊢
  linarith only [core,s,ep,e]
end Cubefree.Improved
