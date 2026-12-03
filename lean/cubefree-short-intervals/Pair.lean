import Cofactor
namespace Cubefree

theorem reciprocal_cube_diff {p q : ℝ} (hp : 0 < p) (hq : p ≤ q) :
    1/p^3-1/q^3 ≤ 3*(q-p)/p^4 := by
  obtain ⟨d, hd, rfl⟩ := exists_nonneg_add_of_le hq
  field_simp
  ring_nf
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem pair_spacing {x h M : ℝ} {p q k l : ℕ}
    (hx : 0 < x) (hsmall : h ≤ 3*x^(2/3:ℝ)) (hpq : p < q)
    (hM : 1000 ≤ M) (hh : h ≤ M) (hp : M ≤ p)
    (h1 : x < (k:ℝ)*p^3) (h2 : (k:ℝ)*p^3 ≤ x+h)
    (h3 : x < (l:ℝ)*q^3) (h4 : (l:ℝ)*q^3 ≤ x+h) :
    (3333/10000:ℝ)*M^4 ≤ x*((q:ℝ)-p) := by
  have hk : 1 ≤ k := by
    by_contra! hn
    have he : k=0 := by omega
    simp [he] at h1
    linarith
  have hkl : l < k := by
    by_contra! hn
    have hc : (k:ℝ) ≤ l := by exact_mod_cast hn
    have hh' := unique_cube_root hx.le hk hpq h1 ((mul_le_mul_of_nonneg_right hc (by positivity)).trans h4)
    linarith
  have hpr : (0:ℝ) < p := by linarith
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hP3 : (0:ℝ) < (p:ℝ)^3 := by positivity
  have hQ3 : (0:ℝ) < (q:ℝ)^3 := by positivity
  have hk' := (le_div_iff₀ hP3).2 h2
  have hl' := (div_lt_iff₀ hQ3).2 h3
  have hsep : (l:ℝ)+1 ≤ k := by exact_mod_cast hkl
  have hp1000 : (1000:ℝ) ≤ p := by linarith
  have hnoise : h/(p:ℝ)^3 ≤ 1/10000 := by
    apply (div_le_iff₀ hP3).2
    have hs : (100:ℝ)^2 ≤ (p:ℝ)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith only [hh,hp,mul_le_mul_of_nonneg_right hs hpr.le]
  rw [add_div] at hk'
  have hd : (9999/10000:ℝ) ≤ x*(1/(p:ℝ)^3-1/(q:ℝ)^3) := by
    simp only [mul_sub, mul_one_div]
    linarith
  have hpqr : (p:ℝ) ≤ q := by exact_mod_cast hpq.le
  have hu := hd.trans (mul_le_mul_of_nonneg_left (reciprocal_cube_diff hpr hpqr) hx.le)
  rw [← mul_div_assoc] at hu
  have hs := (le_div_iff₀ (by positivity)).1 hu
  have hmono := pow_le_pow_left₀ (by linarith : 0 ≤ M) hp 4
  linarith only [hs,hmono]
end Cubefree
