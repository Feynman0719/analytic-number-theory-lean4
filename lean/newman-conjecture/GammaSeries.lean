import GaussianShift

noncomputable section
open MeasureTheory Real Complex
namespace Newman

def shifted (ε : ℝ) (s : ℂ) (m : ℕ) : ℂ :=
  (1/(m:ℂ)^s)*(Real.exp (-ε*(Real.log m)^2/4):ℂ)*B ε (s+(ε*Real.log m/2:ℝ))

def dirichletRatio (ε : ℝ) (s : ℂ) (m : ℕ) : ℂ :=
  (Real.exp (-ε*(Real.log m)^2/4):ℂ)*B ε (s+(ε*Real.log m/2:ℝ))/B ε s

theorem shifted_hasSum {ε : ℝ} (he : 0<ε) {s : ℂ} (hs : 1<s.re) :
    HasSum (fun n : ℕ => shifted ε s (n+1)) (X ε s) := by
  apply (X_dirichlet_hasSum he hs).congr_fun
  intro n
  let m : ℝ := n+1
  have hm : 1 ≤ m := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos := zero_lt_one.trans_le hm
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have split (v : ℝ) : dirichletTerm ε s n v = (1/(m:ℂ)^s)*
      ((density ε v : ℂ)*prefactor (s+I*v)*Complex.exp (-I*v*Real.log m)) := by
    change _ * (1/((n:ℂ)+1)^(s+I*v)) = _
    have hc : ((n:ℂ)+1) = (m:ℂ) := by unfold m; push_cast; rfl
    rw [hc,Complex.cpow_add _ _ hn,one_div, mul_inv_rev,
      Complex.cpow_def_of_ne_zero (x := (m:ℂ)) (y := I*v) hn, ← Complex.exp_neg,← Complex.ofReal_log hpos.le]
    rw [show -((Real.log m:ℂ)*(I*v)) = -I*v*Real.log m by ring]
    ring
  simp_rw [split,integral_const_mul,gaussian_tilt he (zero_lt_one.trans hs) (Real.log_nonneg hm)]
  unfold shifted B m
  push_cast
  ring

theorem gamma_dirichlet_expansion {ε : ℝ} (he : 0<ε) {s : ℂ} (hs : 1<s.re) (hB : B ε s ≠ 0) :
    X ε s = B ε s * (1 + ∑' n : ℕ, (1/((n:ℂ)+2)^s)*dirichletRatio ε s (n+2)) := by
  have h := shifted_hasSum he hs
  have shift := (hasSum_nat_add_iff' 1).2 h
  have h1 : shifted ε s 1 = B ε s := by simp [shifted]
  simp [h1] at shift
  rw [mul_add,mul_one,← tsum_mul_left]
  have eq (n : ℕ) : B ε s*((1/((n:ℂ)+2)^s)*dirichletRatio ε s (n+2)) = shifted ε s (n+2) := by
    unfold shifted dirichletRatio
    push_cast
    field_simp [hB]
  simp_rw [eq]
  linear_combination -shift.tsum_eq

end Newman
