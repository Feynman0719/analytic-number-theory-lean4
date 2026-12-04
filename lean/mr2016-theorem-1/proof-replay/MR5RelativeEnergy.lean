import MR5Spectral

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Complex
open scoped ComplexConjugate
namespace MR2016

/-- Convert an actual Proposition 1 frequency budget to a continuous mean
square for two relative intervals, without any Fourier cutoff hypothesis. -/
theorem relative_energy (S : Finset ℕ) (f : ℕ → ℝ) (pos : ∀ n ∈ S,0<n)
    {r R l H : ℝ} (rp : 0<r) (rr : r≤R) (R1 : R≤1) (ln : 0≤l) (lu : l≤1/r)
    (hp : 0≤H) (bd : ∀ t,‖dirBlock S (fun n => (f n:ℂ)) t‖≤3)
    (budget : ∀ T,1/r≤T →
      (∫ t in l..1/r,‖dirBlock S (fun n => (f n:ℂ)) t‖^2)+
      (1/r)/T*(∫ t in T..2*T,‖dirBlock S (fun n => (f n:ℂ)) t‖^2)≤H) :
    (∫ x : ℝ,‖logWindow S (fun n => (f n:ℂ)) r x-logWindow S (fun n => (f n:ℂ)) R x‖^2) ≤
      36*l^3*R^2+192*H := by
  let F := dirBlock S (fun n => (f n:ℂ))
  let g := fun t => ‖F t‖^2
  let w := fun t => averageMultiplier r t-averageMultiplier R t
  let q := fun t => g t*‖w t‖^2/Real.pi
  have pi := Real.pi_pos
  have p1 : 1≤Real.pi := by linarith [Real.pi_gt_three]
  have RP := rp.trans_le rr
  have gc : Continuous g := (dirBlock_continuous _ _ pos).norm.pow 2
  have qc : Continuous q := (gc.mul (((multiplier_cont r).sub (multiplier_cont R)).norm.pow 2)).div_const _
  have g0 (t : ℝ) : 0≤g t := sq_nonneg _
  have maj (t : ℝ) : q t≤g t*‖w t‖^2 := div_le_self (by exact mul_nonneg (g0 t) (sq_nonneg _)) p1
  have sym (t) : q (-t)=q t := by
    simp only [q,g,F,w,dirBlock_real_neg S f pos,multiplier_neg,←map_sub,Complex.norm_conj]
  have integ := short_long_log_parseval S (fun n => (f n:ℂ)) r R rp RP pos
  simp_rw [frequency_weight] at integ
  change 2*_ = ∫ t : ℝ,q t at integ
  by_cases qi : Integrable q
  · have upper := positive_band_energy (A := 36*l^2*R^2) (K := 64) ln lu (one_div_pos.mpr rp)
      hp (by norm_num) g q gc qc g0 (fun t ht => by
        have a := (multiplier_bounds r t rp).2
        have b := (multiplier_bounds R t RP).2
        have diff := norm_sub_le (averageMultiplier r t-1) (averageMultiplier R t-1)
        rw [sub_sub_sub_cancel_right] at diff
        rw [abs_of_nonneg ht.1] at a b
        have wd : ‖w t‖≤2*l*R := by dsimp [w]; nlinarith only [a,b,diff,mul_le_mul ht.2 rr rp.le ln,
          mul_le_mul_of_nonneg_right ht.2 RP.le]
        have ws := pow_le_pow_left₀ (norm_nonneg _) wd 2
        have fs := pow_le_pow_left₀ (norm_nonneg _) (bd t) 2
        apply (maj t).trans; dsimp [g,F]
        nlinarith only [mul_le_mul fs ws (sq_nonneg _) (by norm_num : 0≤(3:ℝ)^2)])
      (fun t _ => by
        have v := (norm_sub_le (averageMultiplier r t) (averageMultiplier R t)).trans (add_le_add (multiplier_bounds r t rp).1 (multiplier_bounds R t RP).1)
        have sq := pow_le_pow_left₀ (norm_nonneg _) v 2
        apply (maj t).trans
        have a : ‖w t‖^2≤64 := by dsimp [w]; linarith
        nlinarith only [mul_le_mul_of_nonneg_left a (g0 t)])
      (fun T ut t tt => by
        have tp := (one_div_pos.mpr rp).trans_le ut
        have h := tp.trans_le tt.1
        have a := multiplier_decay rp (rr.trans R1) h
        have b := multiplier_decay RP R1 h
        have den := mul_le_mul rr tt.1 tp.le RP.le
        have db := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4) (mul_pos rp tp) den
        have da := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4) (mul_pos rp tp) (mul_le_mul_of_nonneg_left tt.1 rp.le)
        have diff := norm_sub_le (averageMultiplier r t) (averageMultiplier R t)
        have wbound : ‖w t‖≤8*((1/r)/T) := by
          dsimp [w]; have eq : 4/(r*T)=4*((1/r)/T) := by ring
          linarith
        have ws := pow_le_pow_left₀ (norm_nonneg _) wbound 2
        apply (maj t).trans; nlinarith only [mul_le_mul_of_nonneg_left ws (g0 t)])
      budget qi.integrableOn
    rw [whole_even_energy q qi sym] at integ
    nlinarith only [upper,integ]
  · rw [integral_undef qi] at integ
    nlinarith only [integ,mul_nonneg (pow_nonneg ln 3) (sq_nonneg R),hp]
end MR2016
