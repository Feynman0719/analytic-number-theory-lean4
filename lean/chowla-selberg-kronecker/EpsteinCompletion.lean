import HeatInversion
open Complex Real Filter Set KroneckerLimit
open scoped UpperHalfPlane Topology
namespace ChowlaSelberg.Heat
noncomputable section
def pair (τ : ℍ) : WeakFEPair ℂ where
  f := theta τ
  g := theta τ
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := theta_int τ
  hg_int := theta_int τ
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq := fun t ht ↦ by simpa using inversion τ ht
  hf_top := theta_decay τ
  hg_top := theta_decay τ

def reg (τ : ℍ) (s : ℂ) := s*(1-s)*(pair τ).Λ₀ s-1

theorem reg_diff (τ : ℍ) : Differentiable ℂ (reg τ) :=
  ((differentiable_id.mul ((differentiable_const (1 : ℂ)).sub differentiable_id)).mul (pair τ).differentiable_Λ₀).sub_const 1

theorem reg_symm (τ : ℍ) (s : ℂ) : reg τ (1-s) = reg τ s := by
  have h := (pair τ).functional_equation₀ s
  have he : (pair τ).symm = pair τ := by simp [pair,WeakFEPair.symm]
  rw [he] at h
  change (pair τ).Λ₀ ((1:ℝ)-s) = (1:ℂ) • (pair τ).Λ₀ s at h
  simp only [ofReal_one,one_smul] at h
  simp only [reg,h]; ring

theorem mellin_real (τ : ℍ) {x : ℝ} (hx : 1<x) :
    (pair τ).Λ x = (π:ℂ)^(-(x:ℂ))*Complex.Gamma x * (epsteinZeta τ x:ℂ) := by
  let c := (π:ℂ)^(-(x:ℂ))*Complex.Gamma x
  have hh := hasSum_mellin_pi_mul₀ (p := Q τ) (a := fun _ ↦ (1:ℂ)) (F := fun t ↦ theta τ t-1)
    (qnn τ) (s := (x:ℂ)) (by simpa using zero_lt_one.trans hx) (fun t ht ↦ by
      have h := (tail_summable τ ht).hasSum
      rw [tail_sum τ ht] at h
      simpa only [qzero,one_mul,tail,kern] using h) (by
      simpa only [norm_one,one_div,ofReal_re,← Real.rpow_neg (qnn τ _),qterm] using summable_epstein τ hx)
  have he (v : Grid) : c*1/((Q τ v:ℝ):ℂ)^(x:ℂ) = c*(KroneckerLimit.term τ x v:ℂ) := by
    rw [← qterm,Real.rpow_neg (qnn τ v),Complex.ofReal_inv,Complex.ofReal_cpow (qnn τ v),div_eq_mul_inv,mul_one]
  change HasSum (fun v ↦ c*1/((Q τ v:ℝ):ℂ)^(x:ℂ)) _ at hh
  simp_rw [he] at hh
  have eq := hh.unique ((Complex.hasSum_ofReal.mpr (summable_epstein τ hx).hasSum).mul_left c)
  exact ((pair τ).hasMellin (s := (x:ℂ)) hx).2.symm.trans eq

theorem reg_real (τ : ℍ) {x : ℝ} (hx : 1<x) :
    reg τ x = (x:ℂ)*(1-x)*((π:ℂ)^(-(x:ℂ))*Complex.Gamma x*(epsteinZeta τ x:ℂ)) := by
  have h := (pair τ).Λ₀_eq (x:ℂ)
  change _ = (pair τ).Λ x + (1/(x:ℂ)) • (1:ℂ) + ((1:ℂ)/((1:ℝ)-x)) • (1:ℂ) at h
  rw [reg,h,mellin_real τ hx]
  simp only [smul_eq_mul,mul_one,ofReal_one]
  field_simp [show (x:ℂ) ≠ 0 by exact_mod_cast (zero_lt_one.trans hx).ne',
    show (1:ℂ)-(x:ℂ) ≠ 0 by exact_mod_cast (sub_ne_zero.mpr hx.ne)]
  ring
end
end ChowlaSelberg.Heat
