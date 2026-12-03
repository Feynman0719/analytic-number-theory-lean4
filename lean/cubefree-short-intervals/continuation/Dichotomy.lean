import Spacing
namespace Cubefree

private noncomputable def f (u a : ℝ) := a^5/(u^3*(u+a)^3)
private def p (u a : ℝ) := 6*u^2-3*u*a+a^2
private def q (u a : ℝ) := 6*u^2+15*u*a+10*a^2

private theorem identity₂ {u a : ℝ} (hu : 0<u) (ha : 0<a) :
    f u a = p u a/u^3-q u a/(u+a)^3 := by
  unfold f p q
  field_simp
  ring

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem decay {u a b : ℝ} (hu : 0<u) (ha : 0<a) (hb : 0<b) :
   6*a^5*b/(u+a+b)^7 < f u a-f (u+b) a ∧ f u a-f (u+b) a < 6*a^5*b/u^7 := by
  unfold f
  constructor <;> field_simp <;> ring_nf <;> apply sub_pos.mp <;> ring_nf <;> positivity

private theorem rounding {x h M u a b A B C D : ℝ} (hM : 0<M) (hu : M≤u) (ha : 0<a)
    (hab : a≤b) (hend : u+a+b≤26/25*M)
    (h1 : 0≤A-x/u^3 ∧ A-x/u^3≤h/M^3)
    (h2 : 0≤B-x/(u+a)^3 ∧ B-x/(u+a)^3≤h/M^3)
    (h3 : 0≤C-x/(u+b)^3 ∧ C-x/(u+b)^3≤h/M^3)
    (h4 : 0≤D-x/(u+b+a)^3 ∧ D-x/(u+b+a)^3≤h/M^3) :
   |p u a*A-q u a*B-p (u+b) a*C+q (u+b) a*D-x*(f u a-f (u+b) a)| ≤ 12*(26/25)^2*h/M := by
  have hu' := hM.trans_le hu
  have hb := ha.trans_le hab
  have posp (v : ℝ) : 0≤p v a := by unfold p; nlinarith [sq_nonneg (v-a),sq_nonneg v,sq_nonneg (2*v-a)]
  have posq (v : ℝ) (hv : 0<v) : 0≤q v a := by unfold q; positivity
  have he := h1.1.trans h1.2
  have cap := pow_le_pow_left₀ (show 0≤u+a+b by positivity) hend 2
  have cap₁ : p u a + q (u+b) a ≤ 12*(26/25*M)^2 := by
    unfold p q
    nlinarith only [cap,mul_nonneg ha.le hu'.le,mul_nonneg hb.le hu'.le,
       mul_nonneg ha.le hb.le,sq_nonneg a,sq_nonneg b]
  have cap₂ : q u a + p (u+b) a ≤ 12*(26/25*M)^2 := by
    unfold p q
    nlinarith only [cap,mul_nonneg ha.le hu'.le,mul_nonneg hb.le hu'.le,
       mul_nonneg ha.le hb.le,sq_nonneg a,sq_nonneg b]
  have eq : 12*(26/25*M)^2*(h/M^3)=12*(26/25)^2*h/M := by field_simp
  have c₁ := mul_le_mul_of_nonneg_right cap₁ he
  have c₂ := mul_le_mul_of_nonneg_right cap₂ he
  rw [eq] at c₁ c₂
  rw [identity₂ hu' ha,identity₂ (u:=u+b) (by positivity) ha,abs_le]
  have P := posp u
  have Q := posq u hu'
  have R := posp (u+b)
  have S := posq (u+b) (by positivity)
  have iden : p u a*A-q u a*B-p (u+b) a*C+q (u+b) a*D-
      x*(p u a/u^3-q u a/(u+a)^3-(p (u+b) a/(u+b)^3-q (u+b) a/(u+b+a)^3)) =
      p u a*(A-x/u^3)-q u a*(B-x/(u+a)^3)-p (u+b) a*(C-x/(u+b)^3)+q (u+b) a*(D-x/(u+b+a)^3) := by ring
  rw [iden]
  constructor
  · linarith only [c₂,mul_nonneg P h1.1,mul_nonneg S h4.1,
       mul_le_mul_of_nonneg_left h2.2 Q,mul_le_mul_of_nonneg_left h3.2 R]
  · linarith only [c₁,mul_nonneg Q h2.1,mul_nonneg R h3.1,
       mul_le_mul_of_nonneg_left h1.2 P,mul_le_mul_of_nonneg_left h4.2 S]
end Cubefree

namespace Cubefree
private theorem dich_quant {x h u a b M : ℝ} {j : ℤ} (hx : 0<x) (hh : 0≤h)
    (hm : 0<M) (hu : M≤u) (ha : 0<a) (hb : 0<b) (hend : u+a+b≤26/25*M)
    (err : |2*(j:ℝ)-x*(f u a-f (u+b) a)| ≤ 12*(26/25)^2*h/M) :
    x*a^5*b < 2*(26/25)^9*h*M^6 ∨
    (M/3-2*(26/25)^2*h)*M^6 < x*a^5*b := by
  have hu' := hm.trans_le hu
  have dec := decay hu' ha hb
  have lo := mul_lt_mul_of_pos_left dec.1 hx
  have hi := mul_lt_mul_of_pos_left dec.2 hx
  rw [←mul_div_assoc] at lo hi
  by_cases hz : j≤0
  · left
    have hj : (j:ℝ)≤0 := by exact_mod_cast hz
    have hc : x*(6*a^5*b)/(u+a+b)^7 < 12*(26/25)^2*h/M := by linarith only [hj,lo,(abs_le.mp err).1]
    have H := (div_lt_iff₀ (show 0<(u+a+b)^7 by positivity)).1 hc
    have B := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hend 7)
      (show 0≤12*(26/25)^2*h/M by positivity)
    have eq : 12*(26/25)^2*h/M*(26/25*M)^7=12*(26/25)^9*h*M^6 := by field_simp
    rw [eq] at B
    linarith only [H.trans_le B]
  · right
    have hj : (1:ℝ)≤j := by exact_mod_cast (show 1≤j by omega)
    have H : 2-12*(26/25)^2*h/M < x*(6*a^5*b)/u^7 := by linarith only [hi,hj,(abs_le.mp err).2]
    have H' := H.trans_le (div_le_div_of_nonneg_left (by positivity) (pow_pos hm _) (pow_le_pow_left₀ hm.le hu 7))
    have Q := (lt_div_iff₀ (pow_pos hm 7)).1 H'
    have eq : (2-12*(26/25)^2*h/M)*M^7=6*((M/3-2*(26/25)^2*h)*M^6) := by field_simp; ring
    rw [eq] at Q
    linarith only [Q]

theorem hit_dichotomy {x h M : ℝ} {u d e : ℕ} (hx : 0<x) (hm : 0<M)
    (hu : M≤u) (hd : 0<d) (hde : d≤e) (hend : (u:ℝ)+2*d+2*e≤26/25*M)
    (h₁ : Hit x h u) (h₂ : Hit x h (u+2*d)) (h₃ : Hit x h (u+2*e))
    (h₄ : Hit x h (u+2*e+2*d)) :
    x*(2*(d:ℝ))^5*(2*e) < 2*(26/25)^9*h*M^6 ∨
    (M/3-2*(26/25)^2*h)*M^6 < x*(2*(d:ℝ))^5*(2*e) := by
  obtain ⟨k₁,l₁,r₁⟩ := h₁
  obtain ⟨k₂,l₂,r₂⟩ := h₂
  obtain ⟨k₃,l₃,r₃⟩ := h₃
  obtain ⟨k₄,l₄,r₄⟩ := h₄
  push_cast at l₂ r₂ l₃ r₃ l₄ r₄
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have he' : (d:ℝ)≤e := by exact_mod_cast hde
  have R := rounding (a:=2*(d:ℝ)) (b:=2*(e:ℝ)) hm hu (by linarith) (by linarith) hend
    (hit_theta hm hu l₁ r₁) (hit_theta hm (by linarith) l₂ r₂) (hit_theta hm (by linarith) l₃ r₃)
    (hit_theta hm (by linarith) l₄ r₄)
  let P (v w : ℤ) := 3*v^2-3*v*w+2*w^2
  let Q (v w : ℤ) := 3*v^2+15*v*w+20*w^2
  let j : ℤ := P u d*k₁-Q u d*k₂-P ((u:ℤ)+2*e) d*k₃+Q ((u:ℤ)+2*e) d*k₄
  apply dich_quant (j:=j) hx (by linarith only [l₁,r₁]) hm hu (by linarith) (by linarith) hend
  dsimp [j,P,Q]
  unfold p q at R
  push_cast
  convert R using 2 ; ring
end Cubefree
