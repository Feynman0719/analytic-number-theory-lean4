import NormCells
import AbsCheck
open MeasureTheory Set Real
noncomputable section
namespace SplineGap
def v0 (u : ℝ) := W (u/28)
def v1 (u : ℝ) := deriv W (u/28)/28
def v2 (u : ℝ) := deriv (deriv W) (u/28)/784
def unitAbs (g : ℝ → ℝ) (m : ℕ) := ∫ u in (0:ℝ)..1, |g ((m:ℝ)+u)|
def unitPositive (g : ℝ → ℝ) (m : ℕ) := ∫ u in (0:ℝ)..1, max (g ((m:ℝ)+u)) 0
def realRow (p : List ℤ) := p.map (fun i : ℤ => (i:ℚ))
def normCap (p : List ℤ) := 2*certifyArea (realRow p) 8-qArea (realRow p) 0
structure LocalNorms (m : ℕ) (a b c r : ℚ) : Prop where
  sup : ∀ u ∈ Set.Icc (0:ℝ) 1, |v0 ((m:ℝ)+u)| ≤ 0.692
  i0 : unitAbs v0 m ≤ a
  i1 : unitAbs v1 m ≤ b
  i2 : unitAbs v2 m ≤ c
  rise : unitPositive v1 m ≤ r
private theorem absUnit {g : ℝ→ℝ} (m : ℕ) (p : List ℤ) (upper : ℚ)
    (he : ∀ u ∈ Set.Ioo (0:ℝ) 1, g ((m:ℝ)+u) = zval p u / (unitScale:ℝ))
    (hc : normCap p ≤ upper*unitScale) : unitAbs g m ≤ upper := by
  have hs : (0:ℝ)<(unitScale:ℝ) := by norm_num [unitScale]
  have e : unitAbs g m = absArea (realRow p) / (unitScale:ℝ) := by
    unfold unitAbs absArea
    rw [←intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro u hu
    dsimp only
    rw [he u hu,abs_div,abs_of_pos hs,zval_eq]
    rfl
  rw [e]
  apply (div_le_iff₀ hs).2
  exact (absUpper (realRow p) 8).trans (by exact_mod_cast hc)
private theorem posUnit {g : ℝ→ℝ} (m : ℕ) (p : List ℤ) (upper : ℚ)
    (he : ∀ u ∈ Set.Ioo (0:ℝ) 1, g ((m:ℝ)+u) = zval p u / (unitScale:ℝ))
    (hc : certifyArea (realRow p) 8 ≤ upper*unitScale) : unitPositive g m ≤ upper := by
  have hs : (0:ℝ)<(unitScale:ℝ) := by norm_num [unitScale]
  have e : unitPositive g m = positiveArea (realRow p) / (unitScale:ℝ) := by
    unfold unitPositive positiveArea
    rw [←intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro u hu
    dsimp only
    rw [he u hu,zval_eq,←max_div_div_right hs.le,zero_div]
    rfl
  rw [e]
  apply (div_le_iff₀ hs).2
  exact (certifySound 8 (realRow p)).trans (by exact_mod_cast hc)

theorem normsChecked (m : ℕ) (p : List ℤ) (a b c r : ℚ) (hlen : p.length=14) (hrow : coeffMatch m p = true)
    (supb : -(692/1000:ℚ)*unitScale ≤ (rangeBox (realRow p)).1 ∧
      (rangeBox (realRow p)).2 ≤ (692/1000:ℚ)*unitScale)
    (b0 : normCap p ≤ a*unitScale) (b1 : normCap (zdiff p) ≤ b*unitScale)
    (b2 : normCap (zdiff (zdiff p)) ≤ c*unitScale) (br : certifyArea (realRow (zdiff p)) 8 ≤ r*unitScale) :
    LocalNorms m a b c r := by
  have h (u : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1) := rowDerivatives m p hlen hrow hu
  have h₁ : ∀ u ∈ Set.Ioo (0:ℝ) 1, v1 ((m:ℝ)+u) = zval (zdiff p) u / (unitScale:ℝ) := by
    intro u hu; unfold v1; rw [(h u hu).1]; ring
  have h₂ : ∀ u ∈ Set.Ioo (0:ℝ) 1, v2 ((m:ℝ)+u) = zval (zdiff (zdiff p)) u / (unitScale:ℝ) := by
    intro u hu; unfold v2; rw [(h u hu).2]; ring
  refine ⟨?_,absUnit m p a (fun _ hu => rowClosure m p hlen hrow ⟨hu.1.le,hu.2.le⟩) b0,
    absUnit m _ b h₁ b1,absUnit m _ c h₂ b2,posUnit m _ r h₁ br⟩
  intro u hu
  rw [v0,rowClosure m p hlen hrow hu,zval_eq,abs_div,abs_of_pos (by norm_num [unitScale] : (0:ℝ)<unitScale)]
  apply (div_le_iff₀ (by norm_num [unitScale] : (0:ℝ)<unitScale)).2
  have hbox := boxSound (realRow p) hu.1 hu.2
  have hl := (Rat.cast_le (K := ℝ)).mpr supb.1
  have hh := (Rat.cast_le (K := ℝ)).mpr supb.2
  push_cast at hl hh
  change |peval (realRow p) u| ≤ _
  exact abs_le.mpr ⟨by linarith [hbox.1],by linarith [hbox.2]⟩
end SplineGap
