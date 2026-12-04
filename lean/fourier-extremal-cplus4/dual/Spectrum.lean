import Mathlib.MeasureTheory.Function.Floor
import Extremal
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
open MeasureTheory Real Set
noncomputable section
namespace SplineGap.Dual
def principal (n k : ℕ) := min (k%(2*n)) (2*n-1-k%(2*n))
def oddMode (k : ℕ) : ℝ := 2*k+1
def aliasRatio (n k : ℕ) := oddMode (principal n k)/oddMode k
def spectrum (L n : ℕ) (w : ℕ → ℝ) (t : ℝ) :=
  if |t|≤1 then 1 else
    let k := ⌊(L:ℝ)*|t|⌋₊
    w (principal n k)*(aliasRatio n k)^2

theorem principal_lt {n : ℕ} (hn : 0<n) (k : ℕ) : principal n k < n := by
  unfold principal
  have h := Nat.mod_lt k (by omega : 0<2*n)
  omega
theorem aliasRange (n k : ℕ) : 0 ≤ aliasRatio n k ∧ aliasRatio n k ≤ 1 := by
  have h : principal n k ≤ k := (min_le_left _ _).trans (Nat.mod_le _ _)
  unfold aliasRatio oddMode
  constructor
  · positivity
  · apply (div_le_one (by positivity)).2
    exact_mod_cast (by omega : 2 * principal n k + 1 ≤ 2*k+1)

theorem spectrumBox {L n : ℕ} (hn : 0<n) {w : ℕ → ℝ}
    (hw : ∀ k<n, -3 ≤ w k ∧ w k ≤ 1) (t : ℝ) :
    (|t|≤1 → spectrum L n w t=1) ∧ (-3 ≤ spectrum L n w t ∧ spectrum L n w t ≤ 1) := by
  unfold spectrum
  split_ifs with h
  · norm_num
  · refine ⟨fun e => (h e).elim,?_⟩
    let k := ⌊(L:ℝ)*|t|⌋₊
    have h' := hw _ (principal_lt hn k)
    have r := aliasRange n k
    have sq : aliasRatio n k ^2 ≤ 1 := by nlinarith [mul_nonneg r.1 (sub_nonneg.mpr r.2)]
    constructor
    · nlinarith only [sq,mul_le_mul_of_nonneg_right h'.1 (sq_nonneg (aliasRatio n k))]
    · nlinarith only [sq,mul_le_mul_of_nonneg_right h'.2 (sq_nonneg (aliasRatio n k))]

theorem spectrumIntegrable {L n : ℕ} (hL : 0<L) (hn : 0<n) {w : ℕ → ℝ}
    (hw : ∀ k<n, -3 ≤ w k ∧ w k ≤ 1) : Integrable (spectrum L n w) := by
  have hm : Measurable (fun t : ℝ => ⌊(L:ℝ)*|t|⌋₊) := by fun_prop
  have hs : Measurable (spectrum L n w) := by
    unfold spectrum
    apply Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const
    exact (measurable_of_countable (f := fun k : ℕ => w (principal n k)*(aliasRatio n k)^2)).comp hm
  have h := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := (2:ℝ)) (by norm_num)).const_mul (3*(4*(n:ℝ))^2)
  apply h.mono' hs.aestronglyMeasurable
  filter_upwards with t
  simp only [Real.norm_eq_abs,Real.rpow_neg (by positivity : 0 ≤ 1+|t|), Real.rpow_two,←div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [spectrum]
  split_ifs with ht
  · rw [abs_one,one_mul]
    nlinarith [sq_nonneg (1-|t|),mul_self_le_mul_self (by positivity : 0≤1+|t|) (by linarith : 1+|t|≤2),
      mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hn']
  · let k := ⌊(L:ℝ)*|t|⌋₊
    have hl : (1:ℝ)≤L := by exact_mod_cast hL
    have hk := Nat.lt_floor_add_one ((L:ℝ)*|t|)
    have hkt : 1+|t| ≤ 2*oddMode k := by
      change (L:ℝ)*|t| < (k:ℝ)+1 at hk
      unfold oddMode
      nlinarith [mul_le_mul_of_nonneg_right hl (abs_nonneg t),show (0:ℝ) ≤ k by positivity]
    have hm0 : 0 < oddMode k := by unfold oddMode; positivity
    have hp : 0 ≤ oddMode (principal n k) := by unfold oddMode; positivity
    have hk' : oddMode (principal n k) ≤ 2*(n:ℝ) := by
      unfold oddMode
      exact_mod_cast (by have := principal_lt hn k; omega : 2*principal n k+1 ≤ 2*n)
    have hratio : aliasRatio n k*(1+|t|) ≤ 4*(n:ℝ) := calc
      _ ≤ aliasRatio n k * (2*oddMode k) := mul_le_mul_of_nonneg_left hkt (aliasRange n k).1
      _ = 2*oddMode (principal n k) := by unfold aliasRatio; field_simp
      _ ≤ _ := by linarith
    have ha : |w (principal n k)| ≤ 3 := abs_le.mpr ⟨(hw _ (principal_lt hn k)).1, (hw _ (principal_lt hn k)).2.trans (by norm_num)⟩
    change |w (principal n k)*aliasRatio n k^2| * _ ≤ _
    rw [abs_mul,abs_of_nonneg (sq_nonneg (aliasRatio n k)),mul_assoc,←mul_pow]
    exact mul_le_mul ha (pow_le_pow_left₀ (mul_nonneg (aliasRange n k).1 (by positivity)) hratio 2) (sq_nonneg _) (by norm_num)
end SplineGap.Dual
