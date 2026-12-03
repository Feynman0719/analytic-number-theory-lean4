import Pair
namespace Cubefree

theorem two_kernel {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    (p+2*a)/(p+a)^3-(p-a)/p^3 = a^3*(2*p+a)/(p^3*(p+a)^3) ∧
    2*a^3/(p+a)^5 ≤ a^3*(2*p+a)/(p^3*(p+a)^3) ∧
    a^3*(2*p+a)/(p^3*(p+a)^3) ≤ 2*a^3/p^5 := by
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring_nf <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

theorem two_kernel_integer {M h p a x θ₁ θ₂ : ℝ} {N : ℤ}
    (hM : 1000 ≤ M) (hp : M ≤ p) (ha : 2 ≤ a) (hend : p+a ≤ 26/25*M)
    (hm : 4*h ≤ M) (hx : 0 < x)
    (hsep : 3333/10000*M^4 ≤ x*a)
    (ht₁ : 0 ≤ θ₁) (ht₂ : 0 ≤ θ₂) (hu₁ : θ₁ ≤ h/M^3) (hu₂ : θ₂ ≤ h/M^3)
    (he : x*(a^3*(2*p+a)/(p^3*(p+a)^3)) =
      (N:ℝ)+(p-a)*θ₁-(p+2*a)*θ₂) :
    4995/10000*M^5 ≤ x*a^3 := by
  have hp' : 0<p := by linarith
  have ha' : 0<a := by linarith
  have hM' : 0<M := by linarith
  have hpa : 0≤p-a := by linarith
  have htM : 0<M^3 := by positivity
  have H := (two_kernel hp' ha').2
  have lo := mul_le_mul_of_nonneg_left H.1 hx.le
  have hi := mul_le_mul_of_nonneg_left H.2 hx.le
  rw [he, ← mul_div_assoc] at lo
  rw [he, ← mul_div_assoc] at hi
  have hel := (div_le_iff₀ (by positivity)).1 lo
  have heh := (le_div_iff₀ (by positivity)).1 hi
  have e1 : (p-a)*θ₁ ≤ 1/M := by
    have haux := mul_le_mul (show p-a ≤ 2*M by linarith) hu₁ ht₁ (by positivity)
    calc
      _ ≤ 2*M*(h/M^3) := haux
      _ ≤ _ := by field_simp; nlinarith [mul_nonneg hM'.le (show 0≤M-2*h by linarith)]
  have e2 : (p+2*a)*θ₂ ≤ 1/1000 := by
    have haux := mul_le_mul (show p+2*a ≤ 2*M by linarith) hu₂ ht₂ (by positivity)
    calc
      _ ≤ 2*M*(h/M^3) := haux
      _ ≤ _ := by
        field_simp
        have hsq : 1000 ≤ M^2 := by nlinarith [sq_nonneg (M-1000)]
        nlinarith [mul_nonneg hM'.le (show 0≤M-1000 by linarith)]
  have hp5 : (p+a)^5 ≤ (26/25*M)^5 := pow_le_pow_left₀ (by positivity) hend 5
  have hn : 1 ≤ N := by
    by_contra! hN
    have hN' : (N:ℝ) ≤ 0 := by exact_mod_cast (show N≤0 by omega)
    have err : (N:ℝ)+(p-a)*θ₁-(p+2*a)*θ₂ ≤ 1/M := by
      linarith [mul_nonneg (show 0≤p+2*a by positivity) ht₂]
    have up := (hel.trans (mul_le_mul_of_nonneg_right err (by positivity))).trans
      (mul_le_mul_of_nonneg_left hp5 (by positivity : 0 ≤ 1/M))
    have up' : x*(2*a^3) ≤ (26/25)^5*M^4 := by
      convert up using 1
      field_simp
    have hfour : 4 ≤ a^2 := by nlinarith [sq_nonneg (a-2)]
    have hax : 4*(x*a) ≤ a^2*(x*a) := mul_le_mul_of_nonneg_right hfour (by positivity)
    nlinarith only [hax,hsep,up',show 0<M^4 by positivity]
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have low : (999/1000:ℝ) ≤ (N:ℝ)+(p-a)*θ₁-(p+2*a)*θ₂ := by
    linarith [mul_nonneg hpa ht₁]
  have hpM := pow_le_pow_left₀ hM'.le hp 5
  have hs := mul_le_mul_of_nonneg_right low (pow_nonneg hp'.le 5)
  linarith only [hs,heh,hpM]

end Cubefree
namespace Cubefree
theorem two_point_spacing {x h M : ℝ} {p a k l : ℕ}
    (hx : 0<x) (hs : h ≤ 3*x^(2/3:ℝ)) (hm : 4*h ≤ M) (hM : 1000 ≤ M)
    (hp : M ≤ p) (ha : 2 ≤ a) (hend : (p:ℝ)+a ≤ (26/25)*M)
    (h1 : x < (k:ℝ)*p^3) (h2 : (k:ℝ)*p^3 ≤ x+h)
    (h3 : x < (l:ℝ)*((p:ℝ)+a)^3) (h4 : (l:ℝ)*((p:ℝ)+a)^3 ≤ x+h) :
    4995/10000*M^5 ≤ x*(a:ℝ)^3 := by
  have hp' : 0 < (p:ℝ) := by linarith
  have ha' : 0 < (a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have hh : 0≤h := by linarith
  have hsep := pair_spacing (q:=p+a) hx hs (by omega) hM (by linarith) hp h1 h2
    (by push_cast; exact h3) (by push_cast; exact h4)
  push_cast at hsep
  have bounds (v K : ℝ) (hv : M ≤ v) (lo : x<K*v^3) (hi : K*v^3≤x+h) :
      0 ≤ K-x/v^3 ∧ K-x/v^3 ≤ h/M^3 := by
    have hpos : 0<v^3 := pow_pos (by linarith) 3
    constructor
    · linarith [(div_lt_iff₀ hpos).2 lo]
    · calc
        _ ≤ h/v^3 := by have := (le_div_iff₀ hpos).2 hi; rw [add_div] at this; linarith
        _ ≤ _ := by
          exact div_le_div_of_nonneg_left hh (by positivity) (pow_le_pow_left₀ (by linarith) hv 3)
  obtain ⟨s₁,t₁⟩ := bounds _ _ hp h1 h2
  obtain ⟨s₂,t₂⟩ := bounds _ _ (by linarith : M ≤ (p:ℝ)+a) h3 h4
  apply two_kernel_integer (N:=((p:ℤ)+2*a)*l-((p:ℤ)-a)*k) hM hp (by exact_mod_cast ha)
    hend hm hx (by linarith only [hsep]) s₁ s₂ t₁ t₂
  push_cast
  rw [← (two_kernel hp' ha').1]
  ring
end Cubefree
