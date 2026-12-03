import NatBounds
import ScaledShell
namespace Cubefree.Compact
theorem base_cert {p L U z : ℕ} {Y : ℝ} (yl : 1≤L) (lo : (L:ℝ)≤Y) (hi : Y≤U)
    (hp : 0<p) (ph : (p:ℝ)≤Y) (m : 1000≤(z:ℝ)*Y) (pr : 4*p≤z) :
    ((shell (Y^7) (p*Y) (z*Y)).card:ℝ) ≤ ((baseScore p L U z:ℕ):ℝ)/unit*Y := by
  have lp : 0<L := by omega
  have y : 1≤Y := (show (1:ℝ)≤L by exact_mod_cast yl).trans lo
  have pp : 0<(p:ℝ) := by exact_mod_cast hp
  have rz : 4*(p:ℝ)≤z := by exact_mod_cast pr
  have zp : 0<z := by omega
  let b := ceilQ unit L
  have bev : (unit:ℝ)≤(b:ℝ)*L := by exact_mod_cast ceilQ_bound unit lp
  have ub : 1≤(b:ℝ)/unit*Y := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num [unit])]
    linarith only [bev,mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg b : (0:ℝ)≤b)]
  let pa := ceilQ (400*unit*U^3) (3333*z^3)
  have pe : 400*(unit:ℝ)*U^3≤(pa:ℝ)*(3333*z^3) := by
    exact_mod_cast ceilQ_bound (400*unit*U^3) (by positivity : 0<3333*z^3)
  let S : ℝ := (shell (Y^7) (p*Y) (z*Y)).card
  have P : S≤((b+pa:ℕ):ℝ)/unit*Y := by
    have H := pair_score y pp ph m rz hi ub (a:=(pa:ℝ)/unit) (by
      norm_num [unit] at pe ⊢; linarith only [pe])
    push_cast; convert H using 1; ring
  let a := p₂ U z
  let v := p₃ p U z
  let q := if 10000*U^2*unit^3≤4995*(25*a)^3*z^2 then min (b+pa) (b+a) else b+pa
  have keep {i j : ℕ} (li : S≤(i:ℝ)/unit*Y) (lj : S≤(j:ℝ)/unit*Y) :
      S≤((min i j:ℕ):ℝ)/unit*Y := by
    rcases le_total i j with l|l
    · simpa [min_eq_left l] using li
    · simpa [min_eq_right l] using lj
  have Q : S≤(q:ℝ)/unit*Y := by
    dsimp only [q]
    split
    next h =>
      apply keep P
      have h' : 10000*(U:ℝ)^2*(unit:ℝ)^3≤4995*(25*(a:ℝ))^3*z^2 := by exact_mod_cast h
      have H := two_score y pp ph m rz hi ub (a:=(a:ℝ)/unit) (by positivity) (by
        norm_num [unit] at h' ⊢; linarith only [h'])
      push_cast; convert H using 1; ring
    next => exact P
  change S≤((if 32*2500*15*U*unit^5≤(25*v)^5*16*(5000*z-329*p) then min q (2*b+v) else q : ℕ):ℝ)/unit*Y
  split
  next h =>
    apply keep Q
    have sz : 329*p≤5000*z := by omega
    have h' : 32*2500*15*(U:ℝ)*(unit:ℝ)^5≤(25*(v:ℝ))^5*16*(5000*z-329*p) := by
      have cast : 32*2500*15*(U:ℝ)*(unit:ℝ)^5≤(25*(v:ℝ))^5*16*((5000*z-329*p:ℕ):ℝ) := by exact_mod_cast h
      simpa [Nat.cast_sub sz] using cast
    have H := triple_score y pp ph m rz hi ub (a:=(v:ℝ)/unit) (by positivity) (by
      norm_num [unit] at h' ⊢; linarith only [h'])
    push_cast; convert H using 1; ring
  next => exact Q
end Cubefree.Compact
