module
public import W10EPInfimum
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Analytic.Order
@[expose] public section
namespace PairCorrelation
noncomputable section
open Filter Set MeasureTheory W10EPDensity W10EPFirstStage
open scoped BigOperators Topology SchwartzMap

def stripZeros (T : ℝ) : Set ℂ :=
  {z | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ T}

def window (T : ℝ) : Finset ℂ := by
  classical
  exact if h : (stripZeros T).Finite then h.toFinset else ∅

def mult (z : ℂ) : ℕ := (analyticOrderAt riemannZeta z).toNat
def N (T : ℝ) : ℝ := ∑ z ∈ window T, (mult z : ℝ)
def Nstar (T : ℝ) : ℝ := ∑ z ∈ window T, (mult z : ℝ)^2
def Ns (T : ℝ) : ℝ := ∑ z ∈ window T, if mult z = 1 then (1:ℝ) else 0
def m₁ : ℝ := liminf (fun T => Ns T / N T) atTop
def weight (x : ℝ) := 4/(4+x^2)
def spacing (T : ℝ) (z w : ℂ) := (z.im-w.im)*Real.log T/(2*Real.pi)
def pair (T : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∑ z ∈ window T, ∑ w ∈ window T,
    (mult z : ℝ)*(mult w : ℝ)*weight (z.im-w.im)*h (spacing T z w)
def formFactor (T u : ℝ) : ℝ :=
  pair T (fun x => Real.cos (2*Real.pi*x*u)) / N T

/-- Classical zero-count and Fourier identities together with Montgomery's
unit-band asymptotic. Each quantity is defined from the zeros of zeta. -/
structure MontgomeryInput : Prop where
  finite_window : ∀ T, (stripZeros T).Finite
  positive_count : ∀ᶠ T in atTop, 0 < N T
  positive_factor : ∀ᶠ T in atTop, ∀ u, 0 ≤ formFactor T u
  pairing : ∀ h : 𝓢(ℝ,ℝ), Function.Even (⇑h) → ∀ᶠ T in atTop,
    Integrable (fun u => hat h u * formFactor T u) ∧
    pair T h / N T = ∫ u, hat h u * formFactor T u
  unit_band : ∀ g : ℝ → ℝ, Continuous g →
    Tendsto (fun T => ∫ u in Icc (-1:ℝ) 1, g u * formFactor T u) atTop
      (𝓝 (g 0 + ∫ u in (-1:ℝ)..1, |u| * g u))

theorem diagonal (T : ℝ) : 2*N T - Nstar T ≤ Ns T := by
  unfold N Nstar Ns
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro z _
  cases hx : mult z with
  | zero => norm_num
  | succ n =>
    cases n with
    | zero => norm_num
    | succ n => simp only [Nat.cast_succ]; split <;> nlinarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α:=ℝ) n]

theorem weighted_diagonal (T : ℝ) (h : ℝ → ℝ) (hp : ∀ x, 0 ≤ h x) :
    Nstar T * h 0 ≤ pair T h := by
  classical
  unfold pair Nstar
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z hz
  calc
    _ = (mult z : ℝ)*(mult z : ℝ)*weight (z.im-z.im)*h (spacing T z z) := by
      simp [weight, spacing, pow_two]
    _ ≤ _ := Finset.single_le_sum (f:=fun w : ℂ =>
      (mult z : ℝ)*(mult w : ℝ)*weight (z.im-w.im)*h (spacing T z w))
      (fun w _ => mul_nonneg (by unfold weight; positivity) (hp _)) hz

theorem transfer (inputs : MontgomeryInput) : 2-W10EPInfimum.C₁ ≤ m₁ := by
  have ratio_le (T : ℝ) : Ns T / N T ≤ 1 := by
    have hn : 0 ≤ N T := by unfold N; positivity
    rcases hn.eq_or_lt with hz|hz
    · simp [← hz]
    apply (div_le_iff₀ hz).2
    rw [one_mul]
    apply Finset.sum_le_sum
    intro z _
    split_ifs with h <;> simp [*]
  suffices h : 2-m₁ ≤ W10EPInfimum.C₁ by linarith
  apply W10EPInfimum.infimum_lower
  intro h ha
  have h₀ := ha.2.2.2.2.1
  have low : 2-cost h/h 0 ≤ m₁ := by
    by_contra! hn
    obtain ⟨y, hym, hy⟩ := exists_between hn
    apply (not_le_of_gt hym)
    apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop ratio_le)
    have gap : cost h < (2-y)*h 0 := by
      apply (div_lt_iff₀ h₀).mp
      linarith
    have hb := (inputs.unit_band (hat h) (hat_continuous h ha.2.2.2.1 ha.2.1)).eventually
      (gt_mem_nhds gap)
    filter_upwards [inputs.positive_count, inputs.positive_factor, inputs.pairing h ha.2.1, hb] with T hN hF hpair hband
    have tail : (∫ u in (Icc (-1:ℝ) 1)ᶜ, hat h u * formFactor T u) ≤ 0 := by
      apply setIntegral_nonpos measurableSet_Icc.compl
      intro u hu
      apply mul_nonpos_of_nonpos_of_nonneg _ (hF u)
      apply ha.2.2.2.2.2
      by_contra! hc
      exact hu ⟨(abs_lt.mp hc).1.le,(abs_lt.mp hc).2.le⟩
    have total := integral_add_compl (s := Icc (-1:ℝ) 1) measurableSet_Icc hpair.1
    have hp : pair T h / N T < (2-y)*h 0 := by linarith [hpair.2, total]
    have hd := weighted_diagonal T h ha.2.2.1
    have hs := diagonal T
    apply (le_div_iff₀ hN).2
    have hpr := (div_lt_iff₀ hN).1 hp
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) h₀.le, mul_pos (show 0 < h 0 from h₀) hN]
  apply (le_div_iff₀ h₀).mp
  linarith
end
end PairCorrelation
