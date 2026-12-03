import TripleSum
import BandCertificate
import MediumInterval
namespace Cubefree
open Finset GeometricBand

private theorem scale_lower {x C : ℝ} {k v : ℕ} (hk : (2:ℝ)^k≤x)
    (hr : 2*(v:ℝ)^7≤x) (hc : optimal≤C) : (k:ℝ)*v≤C*scale x := by
  have hx := (show 0<(2:ℝ)^k by positivity).trans_le hk
  have hh := Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)*v^7) hr (by norm_num : 0≤(1/7:ℝ))
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul (by positivity : 0≤(v:ℝ))] at hh
  norm_num at hh
  have hl := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at hl
  have prod := mul_le_mul hh hl (mul_nonneg (Nat.cast_nonneg k) (Real.log_pos (by norm_num)).le)
    (Real.rpow_nonneg hx.le _)
  have hscale : 0≤ scale x := mul_nonneg (Real.rpow_nonneg hx.le _)
    (Real.log_nonneg ((one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans hk))
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hscale)
  unfold optimal
  rw [one_div,inv_mul_eq_div]
  apply (le_div_iff₀ (scale_pos (by norm_num : (1:ℝ)<2))).2
  unfold scale
  linarith only [prod]

private theorem budget_real {h z j d : ℝ} (hh : 0≤h) (hz : 0≤z) (hd : 0<d)
    (hl : d/100≤Real.log (4*h))
    (hc : 171*h*d^2+(2511+2*j)*1000*d^2+452000*h*d+58760000*h+
      10260*z*d^2≤1000*h*d^2) :
    (1748/10000-1/216)*h+2509+113/100*(4*h)/Real.log (4*h)+
      (113/100)*(13/10)*(4*h)/(Real.log (4*h))^2+
      (2*j+(2/25)*z/(1-9922/10000))+2≤h := by
  have P := div_le_div_of_nonneg_left (show 0≤113/100*(4*h) by positivity) (show 0<d/100 by positivity) hl
  have Q := div_le_div_of_nonneg_left (show 0≤113/100*(13/10)*(4*h) by positivity)
    (show 0<(d/100)^2 by positivity) (pow_le_pow_left₀ (by positivity) hl 2)
  have K : 171/1000*h+2509+113/100*(4*h)/(d/100)+
      (113/100)*(13/10)*(4*h)/(d/100)^2 + (2*j+10260/1000*z)+2 ≤ h := by
    field_simp
    linarith only [hc]
  have H0 := mul_le_mul_of_nonneg_right (by norm_num : (1748/10000-1/216:ℝ)≤171/1000) hh
  have H1 := mul_le_mul_of_nonneg_right (by norm_num : (2/25/(1-9922/10000):ℝ)≤10260/1000) hz
  rw [div_mul_eq_mul_div] at H1
  exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add H0 le_rfl) P) Q)
    (add_le_add le_rfl H1)) le_rfl).trans K

theorem band_good {x C : ℝ} {k i : ℕ} (hk : (2:ℝ)^k≤x) (lo : (low k i:ℝ)≤x)
    (hi : x≤high k i) (hc : optimal≤C) (checkedCell : check k i=true) : Good C x := by
  let h := length k i
  let z := coef k i
  let b := bits k i
  let J := periods k
  unfold check at checkedCell
  simp only [decide_eq_true_eq] at checkedCell
  obtain ⟨hr,hcubic,hcut,hz,hb,powb,hz5,hend,hcheck⟩ := checkedCell
  have hx := (show 0<(2:ℝ)^k by positivity).trans_le hk
  have hr' : (2:ℝ)*(root k i:ℝ)^7 ≤ x := (show 2*(root k i:ℝ)^7≤(low k i:ℝ) by exact_mod_cast hr).trans lo
  have len : (h:ℝ)≤C*scale x := by simpa [h,length] using scale_lower hk hr' hc
  have hcut' : (16384:ℝ)≤4*h := by exact_mod_cast hcut
  have zpos : (0:ℝ)<z := by exact_mod_cast hz
  have bpos : (0:ℝ)<b := by exact_mod_cast hb
  have dpos : (0:ℝ)<69*b := by positivity
  have Hlog := Real.log_le_log (show 0<(2:ℝ)^b by positivity) (show (2:ℝ)^b≤4*h by exact_mod_cast powb)
  rw [Real.log_pow] at Hlog
  have lb := mul_le_mul_of_nonneg_left (show (69/100:ℝ)≤Real.log 2 by linarith only [Real.log_two_gt_d9]) bpos.le
  have B := budget_real (h:=h) (z:=z) (j:=J) (Nat.cast_nonneg _) zpos.le dpos
    (by linarith only [Hlog,lb]) (by exact_mod_cast hcheck)
  have hsmall : (h:ℝ) ≤ 3*x^(2/3:ℝ) := by
    have he := (show (h:ℝ)^3≤(low k i:ℝ)^2 by exact_mod_cast hcubic).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) lo 2)
    have h1 : (h:ℝ)≤x^(2/3:ℝ) := by
      apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
      rw [←Real.rpow_mul_natCast hx.le]; norm_num; exact he
    linarith
  have top : x≤2*(4*(h:ℝ))*z^5 := hi.trans (by
    have h' : (high k i:ℝ) ≤ 8*h*(z:ℝ)^5 := by exact_mod_cast hz5
    linarith only [h'])
  have H := triple_sum_geometric (h:=h) hx hsmall (le_refl (4*(h:ℝ))) (by linarith) zpos top J
  have ext : x+(h:ℝ) ≤ ((4*(h:ℝ))*(26/25)^J)^3 := by
    have e : (high k i:ℝ)+h ≤ (2:ℝ)^(k+2) := by exact_mod_cast hend
    have w := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2)
      (by norm_num : (2:ℝ)≤(26/25)^18) (k+2)
    have w' : ((26/25:ℝ)^18)^(k+2)=((26/25:ℝ)^J)^3 := by
      dsimp [J,periods]; rw [←pow_mul,←pow_mul]; congr 1; omega
    rw [w'] at w
    have m : (26/25:ℝ)^J ≤ 4*(h:ℝ)*(26/25)^J :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    exact (add_le_add hi le_rfl).trans (e.trans (w.trans (pow_le_pow_left₀ (by positivity) m 3)))
  have Hc : (h:ℝ)≤(4*(h:ℝ))^3 := by
    have := pow_le_pow_right₀ (show (1:ℝ)≤4*h by linarith) (by decide : 1≤3)
    norm_num at this
    linarith
  obtain ⟨n,fr,lower,upper⟩ := free_of_shell_sum hx.le (Nat.cast_nonneg h) hcut' Hc ext
    (show _≤(h:ℝ) by linarith only [H,B])
  exact ⟨n,fr,lower,upper.trans (add_le_add_right len x)⟩
end Cubefree
