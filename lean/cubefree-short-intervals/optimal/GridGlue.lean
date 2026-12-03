import Cells
import CompactSieve
import BaseCert
import TrialCert
namespace Cubefree.Compact
theorem score_cert {p L U z : ℕ} {Y : ℝ} (yl : 1≤L) (lo : (L:ℝ)≤Y) (hi : Y≤U) (hp : 0<p)
    (ph : (p:ℝ)≤Y) (m : 16384≤(z:ℝ)*Y) (pr : 4*p≤z) :
    ((shell (Y^7) (p*Y) (z*Y)).card:ℝ) ≤ (score p L U z:ℝ)/unit*Y := by
  let P (n : ℕ) := ((shell (Y^7) (p*Y) (z*Y)).card:ℝ) ≤ (n:ℝ)/unit*Y
  have init : P (baseScore p L U z) := base_cert yl lo hi hp ph (by linarith) pr
  unfold score
  dsimp only
  split
  next eight =>
    split
    next ok =>
      have loop (ws : List ℕ) (c : ℕ) (h : P c) : P (ws.foldl (trial p L z (rGap p U z) (dGap p z)
          (invCost L (rGap p U z) (dGap p z))) c) := by
        induction ws generalizing c with
        | nil => exact h
        | cons w ws ih =>
          apply ih
          exact trial_cert yl lo hi hp ph (by linarith) eight ok.2.1 ok.2.2 h
      exact loop _ _ init
    next => exact init
  next => exact init

theorem grid_cert {p L U top : ℕ} {Y : ℝ} (yl : 1≤L) (lo : (L:ℝ)≤Y) (hi : Y≤U) (hp : 0<p)
    (ph : (p:ℝ)≤Y) (endp : Y^7+p*Y≤top) (f z : ℕ) (m : 16384≤(z:ℝ)*Y) (pr : 4*p≤z)
    (cap : gridCost p L U top f z≤p*unit) :
    ((bad (Y^7) (p*Y) (z*Y)).card:ℝ) ≤ (gridCost p L U top f z:ℝ)/unit*Y := by
  have yp : 0<Y := lt_of_lt_of_le (by exact_mod_cast (by omega : 0<L)) lo
  induction f generalizing z with
  | zero => simp [gridCost,unit,Nat.add_mul] at cap
  | succ f ih =>
    rw [gridCost] at cap ⊢
    by_cases reached : top≤(z*L)^3
    · rw [ite_eq_left reached] at cap ⊢
      have zm : (z:ℝ)*L≤z*Y := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg z)
      have end' : Y^7+p*Y≤((z:ℝ)*Y)^3 :=
        endp.trans ((show (top:ℝ)≤((z:ℝ)*L)^3 by exact_mod_cast reached).trans
          (pow_le_pow_left₀ (by positivity) zm 3))
      rw [bad_stop (by positivity) (by positivity) (by positivity) end']; norm_num
    · rw [ite_eq_right reached] at cap ⊢
      let z' := z+z/25
      have gr : (z:ℝ)≤z' := by exact_mod_cast Nat.le_add_right z (z/25)
      have gt := mul_le_mul_of_nonneg_right gr yp.le
      have restBound := ih z' (m.trans gt) (pr.trans (by dsimp [z']; omega)) (by dsimp [z']; omega)
      have width : (p:ℝ)*Y≤((z:ℝ)*Y)^3 := by
        have h := mul_le_mul_of_nonneg_right (by exact_mod_cast (show p≤z by omega) : (p:ℝ)≤z) yp.le
        exact h.trans (by simpa using pow_le_pow_right₀ (show 1≤(z:ℝ)*Y by linarith) (by decide : 1≤3))
      have stepIneq : (z':ℝ)*Y≤26/25*((z:ℝ)*Y) := by
        have dn := Nat.div_mul_le_self z 25
        have dr : (z/25:ℕ)*25≤(z:ℝ) := by exact_mod_cast dn
        dsimp [z']; push_cast
        linarith only [mul_le_mul_of_nonneg_right dr yp.le]
      have splitB := bad_step (by positivity : 0≤Y^7) (by positivity : 0≤(p:ℝ)*Y)
        (by linarith : 2≤(z:ℝ)*Y) width stepIneq
      have realB : ((bad (Y^7) (p*Y) (z*Y)).card:ℝ) ≤ (shell (Y^7) (p*Y) (z*Y)).card+
          (bad (Y^7) (p*Y) (z'*Y)).card := by exact_mod_cast splitB
      have E := score_cert yl lo hi hp ph m pr
      push_cast
      dsimp only [z'] at restBound realB
      rw [add_div,add_mul]
      exact realB.trans (add_le_add E restBound)
end Cubefree.Compact
