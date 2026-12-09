import EpsteinHeat
open Complex Real Filter Set Asymptotics
open scoped Topology UpperHalfPlane
namespace ChowlaSelberg.Heat
noncomputable section

private theorem qcoord (τ : ℍ) (m n : ℤ) :
    Q τ (m,n) = (((m:ℝ)*τ.re+n)^2 + ((m:ℝ)*τ.im)^2)/τ.im := by
  rw [Q,Complex.sq_norm,Complex.normSq_apply]
  simp [sq,Complex.mul_re,Complex.mul_im]

private def mix (τ : ℍ) (t : ℝ) (m k : ℤ) : ℂ :=
  Complex.exp ((-π*τ.im*(t*(m:ℝ)^2+(k:ℝ)^2/t):ℝ) -
    2*π*I*τ.re*m*k)

private theorem row (τ : ℍ) {t : ℝ} (ht : 0<t) (m : ℤ) :
    ∑' n, kern τ (m,n) t = (Real.sqrt (τ.im/t):ℂ)*∑' k, mix τ t m k := by
  let a := τ.im/t
  have ha : 0<a := div_pos τ.im_pos ht
  let b : ℂ := -I*τ.re*m
  let c : ℂ := Complex.exp ((-π*τ.im*t*(m:ℝ)^2:ℝ):ℂ)
  have h := Complex.tsum_exp_neg_quadratic (a := (a:ℂ)) (by simpa using ha) b
  have hs : (a:ℂ)^(1/2:ℂ) = (Real.sqrt a:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow ha.le]; norm_num
  rw [hs] at h
  have hx : I*b = (τ.re:ℂ)*m := by dsimp [b]; linear_combination -(τ.re:ℂ)*m*Complex.I_sq
  have split₁ (n : ℤ) : kern τ (m,n) t =
      c*Complex.exp (-π/(a:ℂ)*((n:ℂ)+I*b)^2) := by
    dsimp only [c]; rw [kern,qcoord,Complex.ofReal_exp,← Complex.exp_add,hx]
    congr 1; dsimp [a]; push_cast
    field_simp [τ.im_pos.ne',ht.ne']; ring
  have split₂ (k : ℤ) : mix τ t m k =
      c*Complex.exp (-π*(a:ℂ)*(k:ℂ)^2 + 2*π*b*k) := by
    dsimp only [c]; rw [mix,← Complex.exp_add]; congr 1; dsimp [a,b]; push_cast
    ring
  simp_rw [split₁,split₂,tsum_mul_left]
  change _ = (Real.sqrt a:ℂ)*_
  rw [h]; field_simp [show (Real.sqrt a:ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.mpr ha).ne']

private theorem mix_summable (τ : ℍ) {t : ℝ} (ht : 0<t) :
    Summable (fun v : Grid ↦ mix τ t v.1 v.2) := by
  let z : ℍ := ⟨⟨0,t⟩,ht⟩
  refine Summable.of_norm_bounded (full_summable z τ.im_pos).norm (fun v ↦ le_of_eq ?_)
  rcases v with ⟨m,k⟩
  rw [mix,Complex.norm_exp,kern,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),qcoord]
  congr 1
  simp [z,sq,Complex.mul_re,Complex.mul_im]
  field_simp; ring

theorem inversion (τ : ℍ) {t : ℝ} (ht : 0<t) : theta τ (1/t) = (t:ℂ)*theta τ t := by
  rw [theta,theta,(full_summable τ (one_div_pos.mpr ht)).tsum_prod,(full_summable τ ht).tsum_prod]
  simp_rw [row τ (one_div_pos.mpr ht),row τ ht,tsum_mul_left]
  have H : (∑' m : ℤ, ∑' k : ℤ, mix τ (1/t) m k) = ∑' m : ℤ, ∑' k : ℤ, mix τ t m k := by
    have eq (m k : ℤ) : mix τ (1/t) m k = mix τ t k m := by
      unfold mix; congr 1; push_cast; field_simp; ring
    calc
      _ = ∑' m : ℤ, ∑' k : ℤ, mix τ t k m := tsum_congr fun m ↦ tsum_congr fun k ↦ eq m k
      _ = _ := Summable.tsum_comm (f := mix τ t) (mix_summable τ ht)
  rw [H]
  have he : Real.sqrt (τ.im/(1/t)) = t*Real.sqrt (τ.im/t) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg ht.le (Real.sqrt_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (div_nonneg τ.im_pos.le ht.le),Real.sq_sqrt (by positivity)]
    field_simp
  rw [he,Complex.ofReal_mul,mul_assoc]
end
end ChowlaSelberg.Heat
