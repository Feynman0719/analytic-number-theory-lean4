import Spacing
import Four
namespace Cubefree

private noncomputable def g (u a : ℝ) := a^3*(2*u+a)/(u^3*(u+a)^3)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem gdiff {u a b : ℝ} (hu : 0<u) (ha : 0<a) (hb : 0<b) :
    10*a^3*b/(u+a+b)^6 ≤ g u a - g (u+b) a ∧ g u a - g (u+b) a ≤ 10*a^3*b/u^6 := by
  unfold g
  constructor <;> field_simp <;> ring_nf <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

private theorem gerror {u a M h x A B : ℝ} (hM : 0<M) (hu : M≤u) (ha : 0<a)
    (hend : u+a≤26/25*M) (h1 : 0≤A-x/u^3 ∧ A-x/u^3≤h/M^3)
    (h2 : 0≤B-x/(u+a)^3 ∧ B-x/(u+a)^3≤h/M^3) :
    |(u+2*a)*B-(u-a)*A - x*g u a| ≤ 11/10*h/M^2 := by
  have he : (u+2*a)*B-(u-a)*A - x*g u a =
       (u+2*a)*(B-x/(u+a)^3)-(u-a)*(A-x/u^3) := by
    unfold g
    rw [←(two_kernel (hM.trans_le hu) ha).1]
    ring
  rw [he,abs_le]
  have hp : 0≤u-a := by linarith
  have hq : 0≤u+2*a := by linarith
  have hh := h1.1.trans h1.2
  have err : 11/10*M*(h/M^3)=11/10*h/M^2 := by field_simp
  have e1 := mul_le_mul (show u-a≤11/10*M by linarith) h1.2 h1.1 (by positivity)
  have e2 := mul_le_mul (show u+2*a≤11/10*M by linarith) h2.2 h2.1 (by positivity)
  rw [err] at e1 e2
  constructor <;> linarith only [e1,e2,mul_nonneg hp h1.1,mul_nonneg hq h2.1]

private theorem gquant {x h u M a b : ℝ} {j : ℤ} (hx : 0<x) (hM : 8000≤M) (hh : 0≤h)
    (hm : 8*h≤M) (hu : M≤u) (ha : 0<a) (hb : 2≤b) (hend : u+a+b≤26/25*M)
    (hp : 4995/10000*M^5≤x*a^3) (he : |(j:ℝ)-x*(g u a-g (u+b) a)| ≤ 22/10*h/M^2) :
    999/10000*M^6≤x*a^3*b := by
  have hm' : 0<M := by linarith
  have hu' := hm'.trans_le hu
  have H := gdiff hu' ha (by linarith : 0<b)
  have hlow := mul_le_mul_of_nonneg_left H.1 hx.le
  have hhi := mul_le_mul_of_nonneg_left H.2 hx.le
  rw [← mul_div_assoc] at hlow hhi
  have hpos : 22/10*h/M^2 < x*(10*a^3*b)/(u+a+b)^6 := by
    apply (lt_div_iff₀ (by positivity)).2
    calc
      _ ≤ (22/10*h/M^2)*(26/25*M)^6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hend 6) (by positivity)
      _ = (22/10)*(26/25)^6*h*M^4 := by field_simp
      _ < _ := by
        have h1 := mul_le_mul_of_nonneg_right hm (show 0≤M^4 by positivity)
        have h2 := mul_le_mul_of_nonneg_left hb (show 0≤x*a^3 by positivity)
        nlinarith only [h1,h2,hp,show 0<M^5 by positivity]
  have hj : 1≤j := by
    by_contra! hj
    have h0 : (j:ℝ)≤0 := by exact_mod_cast (show j≤0 by omega)
    linarith only [(abs_le.mp he).1,hpos,hlow,h0]
  have herr : 22/10*h/M^2 ≤ 1/1000 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hm,mul_nonneg hm'.le (sub_nonneg.mpr hM),hm'.le]
  have hj' : (1:ℝ)≤j := by exact_mod_cast hj
  have hlo : 999/1000≤ x*(g u a-g (u+b) a) := by linarith only [(abs_le.mp he).2,herr,hj']
  have H' := (le_div_iff₀ (by positivity)).1 (hlo.trans hhi)
  nlinarith only [H',pow_le_pow_left₀ hm'.le hu 6]

end Cubefree

namespace Cubefree

private theorem four_round {u a b M h x A B C D : ℝ} (hM : 0<M) (hu : M≤u) (ha : 0<a)
    (hab : a≤b) (hb : 100*b≤M) (hend : u+a+b≤26/25*M)
    (h1 : 0≤A-x/u^3 ∧ A-x/u^3≤h/M^3)
    (h2 : 0≤B-x/(u+a)^3 ∧ B-x/(u+a)^3≤h/M^3)
    (h3 : 0≤C-x/(u+b)^3 ∧ C-x/(u+b)^3≤h/M^3)
    (h4 : 0≤D-x/(u+a+b)^3 ∧ D-x/(u+a+b)^3≤h/M^3) :
    |(-3*b*u+3*a*b-a^2)*A+(3*b*u+6*a*b+a^2)*B+
    (-3*b*(u+b)+3*a*b+a^2)*C+(3*b*(u+b)+6*a*b-a^2)*D -x*four u a b|
    ≤ 635/100*b*h/M^2 := by
  let p := 3*b*u-3*a*b+a^2
  let q := 3*b*u+6*a*b+a^2
  let r := 3*b*(u+b)-3*a*b-a^2
  let s := 3*b*(u+b)+6*a*b-a^2
  have bpos := ha.trans_le hab
  have apos := ha.le
  have u0 := hM.trans_le hu
  have hs₁ := mul_nonneg bpos.le (show 0≤u-a by linarith)
  have hs₂ := mul_nonneg bpos.le (sub_nonneg.mpr hab)
  have hs₃ := mul_nonneg (sub_nonneg.mpr hab) (add_nonneg bpos.le apos)
  have hp : 0≤p := by dsimp [p]; nlinarith only [hs₁,sq_nonneg a]
  have hq : 0≤q := by dsimp [q]; positivity
  have hr : 0≤r := by dsimp [r]; nlinarith only [hs₁,hs₃,sq_nonneg b]
  have hs : 0≤s := by dsimp [s]; nlinarith only [hs₃,mul_nonneg bpos.le u0.le,mul_nonneg ha.le bpos.le,sq_nonneg b]
  have qhi : q+s ≤ 635/100*b*M := by
    dsimp [q,s]
    nlinarith only [mul_nonneg bpos.le (show 0≤635/100*M-(6*u+12*a+3*b) by linarith)]
  have phi : p+r ≤ 635/100*b*M := by
    dsimp [p,r]
    nlinarith only [mul_nonneg bpos.le (show 0≤635/100*M-(6*u-6*a+3*b) by linarith)]
  have H := h1.1.trans h1.2
  have e : 635/100*b*M*(h/M^3)=635/100*b*h/M^2 := by field_simp
  have poscap := mul_le_mul_of_nonneg_right qhi H
  have negcap := mul_le_mul_of_nonneg_right phi H
  rw [e] at poscap negcap
  have he :
    (-3*b*u+3*a*b-a^2)*A+(3*b*u+6*a*b+a^2)*B+
    (-3*b*(u+b)+3*a*b+a^2)*C+(3*b*(u+b)+6*a*b-a^2)*D -x*four u a b =
    q*(B-x/(u+a)^3)+s*(D-x/(u+a+b)^3)-p*(A-x/u^3)-r*(C-x/(u+b)^3) := by
    unfold four
    dsimp [p,q,r,s]
    ring
  rw [he,abs_le]
  constructor
  · linarith only [negcap,mul_le_mul_of_nonneg_left h1.2 hp,mul_le_mul_of_nonneg_left h3.2 hr,
                    mul_nonneg hq h2.1,mul_nonneg hs h4.1]
  · linarith only [poscap,mul_le_mul_of_nonneg_left h2.2 hq,mul_le_mul_of_nonneg_left h4.2 hs,
                    mul_nonneg hp h1.1,mul_nonneg hr h3.1]

private theorem four_quant {x h M u a b : ℝ} {j : ℤ} (hx : 0<x) (hM : 8000≤M)
    (hh : 0≤h) (hm : 8*h≤M) (hu : M≤u) (ha : 0<a) (hab : a≤b) (hb : 2≤b)
    (hend : u+a+b≤26/25*M) (hpair : 999/10000*M^6≤x*a^3*b)
    (hsmall : 100*b≤M)
    (herr : |2*(j:ℝ)-x*four u a b| ≤ 635/100*b*h/M^2) :
    664/10000*M^7 ≤ x*a^3*b^3 := by
  have hM' : 0<M := by linarith
  have hu' := hM'.trans_le hu
  have hb' : 0<b := by linarith
  have H := four_estimates ha hab (hsmall.trans hu)
  have lo := mul_le_mul_of_nonneg_left H.1 hx.le
  have hi := mul_le_mul_of_nonneg_left H.2 hx.le
  rw [←mul_div_assoc] at lo hi
  have hlt : 635/100*b*h/M^2 < x*(24*a^3*b^3)/(u+a+b)^7 := by
    apply (lt_div_iff₀ (by positivity)).2
    calc
      _ ≤ (635/100*b*h/M^2)*(26/25*M)^7 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hend 7) (by positivity)
      _ = 635/100*(26/25)^7*b*h*M^5 := by field_simp
      _ < _ := by
        have h1 := mul_le_mul_of_nonneg_right hm (show 0≤b*M^5 by positivity)
        have h2 := mul_le_mul_of_nonneg_right hpair (sq_nonneg b)
        have h3 := mul_le_mul_of_nonneg_right hb (show 0≤M^6*b by positivity)
        nlinarith only [h1,h2,h3,show 0<M^6*b by positivity]
  have hj : 1≤j := by
    by_contra! hh
    have hz : (j:ℝ)≤0 := by exact_mod_cast (show j≤0 by omega)
    linarith only [(abs_le.mp herr).1,hlt,lo,hz]
  have hcap : 635/100*b*h/M^2 ≤ 8/1000 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_right hsmall hh,mul_le_mul_of_nonneg_left hm hM'.le,sq_nonneg M]
  have hj' : (1:ℝ)≤j := by exact_mod_cast hj
  have hl : 1992/1000 ≤ x*four u a b := by linarith only [hj',hcap,(abs_le.mp herr).2]
  have he := (le_div_iff₀ (by positivity)).1 (hl.trans hi)
  nlinarith only [he,pow_le_pow_left₀ hM'.le hu 7]
end Cubefree

namespace Cubefree
set_option maxHeartbeats 4000000 in
theorem four_point_spacing {x h M : ℝ} {u d e : ℕ}
    (hx : 0<x) (hs : h≤3*x^(2/3:ℝ)) (hm : 8*h≤M) (hM : 8000≤M)
    (hu : M≤u) (hd : 0<d) (hde : d≤e) (hend : (u:ℝ)+2*d+2*e≤26/25*M)
    (h₁ : Hit x h u) (h₂ : Hit x h (u+2*d)) (h₃ : Hit x h (u+2*e))
    (h₄ : Hit x h (u+2*e+2*d)) :
    664/10000*M^7 ≤ x*(2*(d:ℝ))^3*(2*(e:ℝ))^3 := by
  obtain ⟨k₁,l₁,r₁⟩ := h₁
  obtain ⟨k₂,l₂,r₂⟩ := h₂
  obtain ⟨k₃,l₃,r₃⟩ := h₃
  obtain ⟨k₄,l₄,r₄⟩ := h₄
  push_cast at l₂ r₂ l₃ r₃ l₄ r₄
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have he' : (d:ℝ)≤e := by exact_mod_cast hde
  have hh : 0≤h := by linarith only [l₁,r₁]
  have m : 0<M := by linarith
  have hp := two_point_spacing (a:=2*d) hx hs (by linarith) (by linarith) hu (by omega)
    (by push_cast; linarith) l₁ r₁ (by push_cast; exact l₂) (by push_cast; exact r₂)
  push_cast at hp
  have t₁ := hit_theta m hu l₁ r₁
  have t₂ := hit_theta m (by linarith) l₂ r₂
  have t₃ := hit_theta m (by linarith) l₃ r₃
  have t₄ := hit_theta m (by linarith) l₄ r₄
  have E := gerror m hu (a:=2*(d:ℝ)) (by linarith) (by linarith) t₁ t₂
  have F := gerror m (u:=(u:ℝ)+2*e) (a:=2*(d:ℝ)) (by linarith) (by linarith) (by linarith) t₃ t₄
  let i : ℤ := ((u:ℤ)+4*d)*k₂-(u-2*(d:ℤ))*k₁-
    (((u:ℤ)+2*e+4*d)*k₄-(u+2*(e:ℤ)-2*d)*k₃)
  have hp' : 999/10000*M^6 ≤ x*(2*(d:ℝ))^3*(2*e) := by
    apply gquant (j:=i) hx hM hh hm hu (by linarith) (by linarith) hend hp
    dsimp [i]
    push_cast
    rw [abs_le] at E F ⊢
    constructor
    · convert sub_le_sub E.1 F.2 using 1 <;> ring
    · convert sub_le_sub E.2 F.1 using 1 <;> ring
  by_cases hb : 100*(2*(e:ℝ))≤M
  · have t₄' := t₄
    rw [add_right_comm (u:ℝ)] at t₄'
    have R := four_round m hu (a:=2*(d:ℝ)) (b:=2*(e:ℝ)) (by linarith) (by linarith) hb hend t₁ t₂ t₃ t₄'
    let j : ℤ := (-3*(e:ℤ)*u+6*d*e-2*d^2)*k₁+
      (3*(e:ℤ)*u+12*d*e+2*d^2)*k₂+
      (-3*(e:ℤ)*(u+2*e)+6*d*e+2*d^2)*k₃+
      (3*(e:ℤ)*(u+2*e)+12*d*e-2*d^2)*k₄
    apply four_quant (j:=j) hx hM hh hm hu (by linarith) (by linarith) (by linarith) hend hp' hb
    dsimp [j]
    push_cast
    convert R using 2 ; ring
  · have hp₂ := mul_le_mul_of_nonneg_right hp' (sq_nonneg (2*(e:ℝ)))
    have hb₂ := pow_le_pow_left₀ m.le (le_of_not_ge hb) 2
    have h₁ := mul_le_mul_of_nonneg_right hb₂ (show 0≤M^6 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hM (show 0≤M^7 by positivity)
    nlinarith only [hp₂,h₁,h₂,show 0≤M^7 by positivity]
end Cubefree
