import PackedChart
import IntegerArea
open Real SplineGap Set MeasureTheory
noncomputable section
namespace CMQR.Segment

def integralQ (p : List ℤ) (a b : ℚ) (n : ℕ) : ℚ :=
  match p with
  | [] => 0
  | c::s => c*((b^(n+1)-a^(n+1))/(n+1))+integralQ s a b (n+1)

theorem continuousZ (p : List ℤ) : Continuous (zval p) := by
  induction p with
  | nil => exact continuous_const
  | cons c p ih => exact continuous_const.add (continuous_id.mul ih)

theorem integralSound (p : List ℤ) (a b : ℚ) (n : ℕ) :
    (∫ x in (a:ℝ)..b, x^n*zval p x) = (integralQ p a b n : ℝ) := by
  induction p generalizing n with
  | nil => simp [zval,integralQ]
  | cons c p ih =>
    have e (x : ℝ) : x^n*zval (c::p) x = c*x^n+x^(n+1)*zval p x := by
      simp only [zval,pow_succ]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,integral_pow,ih]
    · simp [integralQ]
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact ((continuous_id.pow _).mul (continuousZ p)).intervalIntegrable _ _

def cost (p : List ℤ) (a b : ℚ) : ℝ :=
  ∫ x in (a:ℝ)..b, max (zval p x) 0

theorem join (p : List ℤ) (a b c : ℚ) : cost p a c = cost p a b + cost p b c :=
  (intervalIntegral.integral_add_adjacent_intervals
    (((continuousZ p).max continuous_const).intervalIntegrable _ _)
    (((continuousZ p).max continuous_const).intervalIntegrable _ _)).symm

theorem cell (p : List ℤ) (a b : ℚ) (E : ℤ) (pos : Bool) (hE : 0≤E) (hab : a≤b)
    (h : ∀ x ∈ Ioo (a:ℝ) b, 0≤zval (zadd [E] (zmulC (if pos then 1 else -1) p)) x) :
    cost p a b ≤ (((b-a)*E+(if pos then integralQ p a b 0 else 0):ℚ):ℝ) := by
  have hab' : (a:ℝ)≤b := by exact_mod_cast hab
  have e : (0:ℝ)≤E := by exact_mod_cast hE
  have hc : Continuous (fun x => max (zval p x) 0) := (continuousZ p).max continuous_const
  cases pos with
  | false =>
    have bound : cost p a b ≤ ∫ _ in (a:ℝ)..b, (E:ℝ) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hab' (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      intro x hx
      have H := h x hx
      simp [zaddSpec,zmulCSpec,zval] at H
      exact max_le (by linarith) e
    simpa [intervalIntegral.integral_const,smul_eq_mul] using bound
  | true =>
    have bound : cost p a b ≤ ∫ x in (a:ℝ)..b, ((E:ℝ)+zval p x) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hab' (hc.intervalIntegrable _ _) ((continuous_const.add (continuousZ p)).intervalIntegrable _ _)
      intro x hx
      have H := h x hx
      simp [zaddSpec,zmulCSpec,zval] at H
      change max (zval p x) 0 ≤ E + zval p x
      exact max_le (by linarith) H
    have I := integralSound p a b 0
    simp only [pow_zero,one_mul] at I
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) ((continuousZ p).intervalIntegrable _ _),I,intervalIntegral.integral_const] at bound
    simpa [smul_eq_mul] using bound

theorem whole (p : List ℤ) : zPositive p = cost p 0 1 := by
  simp [cost,zPositive,positiveArea,zval_eq,toRat]
end CMQR.Segment
