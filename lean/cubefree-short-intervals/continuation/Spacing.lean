import ThreePoint
namespace Cubefree

def Hit (x h : ℝ) (n : ℕ) : Prop :=
  ∃ k : ℕ, x < (k:ℝ)*n^3 ∧ (k:ℝ)*n^3 ≤ x+h

theorem hit_theta {x h M v k : ℝ} (hM : 0<M) (hv : M≤v)
    (hl : x<k*v^3) (hu : k*v^3≤x+h) :
    0 ≤ k-x/v^3 ∧ k-x/v^3 ≤ h/M^3 := by
  have hv' : 0<v^3 := pow_pos (hM.trans_le hv) _
  refine ⟨by linarith [(div_lt_iff₀ hv').2 hl],?_⟩
  calc
    _ ≤ h/v^3 := by have H := (le_div_iff₀ hv').2 hu; rw [add_div] at H; linarith
    _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (pow_pos hM _) (pow_le_pow_left₀ hM.le hv 3)

private theorem triple_round {u a b x h M K₁ K₂ K₃ : ℝ}
    (hM : 0<M) (hu : M≤u) (ha : 0<a) (hb : a≤b) (hend : u+b≤26/25*M)
    (h1 : 0≤K₁-x/u^3 ∧ K₁-x/u^3≤h/M^3)
    (h2 : 0≤K₂-x/(u+a)^3 ∧ K₂-x/(u+a)^3≤h/M^3)
    (h3 : 0≤K₃-x/(u+b)^3 ∧ K₃-x/(u+b)^3≤h/M^3) :
    let N := (b-a)*(a+b-3*u)*K₁ + b*(5*a-b+3*u)*K₂ + a*(a-5*b-3*u)*K₃
    |N-x*triple u a b| ≤ (329/100)*b*h/M^2 := by
  dsimp only
  let U := (b-a)*(3*u-a-b)
  let V := a*(5*b+3*u-a)
  have hU : 0≤U := mul_nonneg (by linarith) (by linarith)
  have hV : 0≤V := mul_nonneg ha.le (by linarith)
  have hsum : U+V=b*(5*a-b+3*u) := by dsimp [U,V]; ring
  have hcap : U+V≤329/100*b*M := by
    rw [hsum]
    nlinarith only [mul_nonneg (ha.trans_le hb).le (show 0≤329/100*M-(5*a-b+3*u) by linarith)]
  have hu' := hM.trans_le hu
  have hb' := ha.trans_le hb
  have eqt := pade u a b hu' ha hb'
  change _ = triple u a b at eqt
  rw [←eqt]
  have hE : 0≤h/M^3 := h1.1.trans h1.2
  have top : (U+V)*(h/M^3) ≤ (329/100)*b*h/M^2 := by
    calc
      _ ≤ (329/100*b*M)*(h/M^3) := mul_le_mul_of_nonneg_right hcap hE
      _ = _ := by field_simp
  apply le_trans _ top
  have iden :
      (b-a)*(a+b-3*u)*K₁+b*(5*a-b+3*u)*K₂+a*(a-5*b-3*u)*K₃ -
       x*((b-a)*(a+b-3*u)/u^3+b*(5*a-b+3*u)/(u+a)^3+a*(a-5*b-3*u)/(u+b)^3)
       = (U+V)*(K₂-x/(u+a)^3)-U*(K₁-x/u^3)-V*(K₃-x/(u+b)^3) := by
    dsimp [U,V]
    ring
  rw [iden,abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h1.2 hU,mul_le_mul_of_nonneg_left h3.2 hV,
                    mul_nonneg (add_nonneg hU hV) h2.1]
  · linarith only [mul_le_mul_of_nonneg_left h2.2 (add_nonneg hU hV),mul_nonneg hU h1.1,mul_nonneg hV h3.1]
end Cubefree
namespace Cubefree
private theorem triple_quantize {x h M u a b : ℝ} {j : ℤ}
    (hx : 0<x) (hM : 0<M) (hh : 0≤h) (hm : 4*h≤M) (hu : M≤u)
    (ha : 0<a) (hb : a+2≤b) (hend : u+b≤26/25*M) (hpair : 4995/10000*M^5 ≤ x*a^3)
    (herr : |2*(j:ℝ)-x*triple u a b| ≤ 329/100*b*h/M^2) :
    16*(2*M-329/2500*h)*M^5 ≤ 15*b^5*x := by
  have hb' : 0<b := by linarith
  have hu' := hM.trans_le hu
  have lo := mul_le_mul_of_nonneg_left (triple_lower hu' ha hb) hx.le
  rw [← mul_div_assoc] at lo
  have denom : (u+b)^6 ≤ (26/25*M)^6 := pow_le_pow_left₀ (by positivity) hend 6
  have hstrict : 329/100*b*h/M^2 < x*(10*a^3*b)/(u+b)^6 := by
    apply (lt_div_iff₀ (by positivity)).2
    calc
      _ ≤ (329/100*b*h/M^2)*(26/25*M)^6 := mul_le_mul_of_nonneg_left denom (by positivity)
      _ = (329/100)*(26/25)^6*b*h*M^4 := by field_simp
      _ < x*(10*a^3*b) := by
        have h1 := mul_le_mul_of_nonneg_right hm (show 0≤b*M^4 by positivity)
        have h2 := mul_le_mul_of_nonneg_right hpair hb'.le
        nlinarith only [h1,h2,show 0<b*M^5 by positivity]
  have hj : 1≤j := by
    by_contra! hz
    have hj' : (j:ℝ)≤0 := by exact_mod_cast (show j≤0 by omega)
    linarith only [(abs_le.mp herr).1,hstrict,lo,hj']
  have hj' : (1:ℝ)≤j := by exact_mod_cast hj
  have hcap : 329/100*b*h/M^2 ≤ 329/2500*h/M := by
    apply (div_le_iff₀ (by positivity)).2
    have he : 329/2500*h/M*M^2=329/2500*h*M := by field_simp
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right (show b ≤ M/25 by linarith) hh]
  have hmain : 2-329/2500*h/M ≤ x*triple u a b := by linarith only [(abs_le.mp herr).2,hj',hcap]
  have hi := hmain.trans (mul_le_mul_of_nonneg_left (triple_upper hu' ha (by linarith)) hx.le)
  rw [← mul_div_assoc] at hi
  have hit := (le_div_iff₀ (by positivity)).1 hi
  have hpos : 0≤2-329/2500*h/M := by
    have hh' : 329/2500*h/M ≤ 2 := (div_le_iff₀ hM).2 (by linarith)
    linarith
  have hbnd := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le hu 6) hpos).trans hit
  have he : (2-329/2500*h/M)*M^6 = (2*M-329/2500*h)*M^5 := by field_simp
  rw [he] at hbnd
  linarith only [hbnd]

theorem three_point_spacing {x h M : ℝ} {u d e : ℕ}
    (hx : 0<x) (hs : h≤3*x^(2/3:ℝ)) (hm : 4*h≤M) (hM : 1000≤M)
    (hu : M≤u) (hd : 0<d) (hde : d<e) (hend : (u:ℝ)+2*e≤26/25*M)
    (h₁ : Hit x h u) (h₂ : Hit x h (u+2*d)) (h₃ : Hit x h (u+2*e)) :
    16*(2*M-329/2500*h)*M^5 ≤ 15*(2*(e:ℝ))^5*x := by
  obtain ⟨k₁,hl₁,hu₁⟩ := h₁
  obtain ⟨k₂,hl₂,hu₂⟩ := h₂
  obtain ⟨k₃,hl₃,hu₃⟩ := h₃
  push_cast at hl₂ hu₂ hl₃ hu₃
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have he' : (d:ℝ)+1 ≤ e := by exact_mod_cast hde
  have hp := two_point_spacing (a:=2*d) hx hs hm hM hu (by omega) (by push_cast; linarith)
    hl₁ hu₁ (by push_cast; exact hl₂) (by push_cast; exact hu₂)
  push_cast at hp
  have hM' : 0<M := by linarith
  have ht := triple_round (a:=2*(d:ℝ)) (b:=2*(e:ℝ)) hM' hu (by linarith) (by linarith) hend
    (hit_theta hM' hu hl₁ hu₁) (hit_theta hM' (by linarith) hl₂ hu₂) (hit_theta hM' (by linarith) hl₃ hu₃)
  let j : ℤ := ((e:ℤ)-d)*(2*d+2*e-3*u)*k₁ + e*(10*d-2*e+3*u)*k₂ + d*(2*d-10*e-3*u)*k₃
  apply triple_quantize (j:=j) hx hM' (by linarith only [hl₁,hu₁]) hm hu (by linarith) (by linarith) hend hp
  dsimp [j]
  push_cast
  convert ht using 2 ; ring
end Cubefree
