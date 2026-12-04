module

public import W10BandInterpolation
public import W10HostileBand
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace W10BandMesh
open MeasureTheory Set W10DualFixedPoint
open scoped ENNReal
noncomputable section

def index (n : ℕ) (k : ℤ) := foldIndex n (k % (n:ℤ)).toNat

def w (n den : ℕ) (v : Array ℕ) (k : ℤ) : ℝ := (v[index n k]! : ℝ) / den

/-- Infinite periodic grid with an atom and a compactly supported hat at each lattice site. -/
def gridMeasure (n s den : ℕ) (a v : Array ℕ) : Measure ℝ :=
  Measure.sum fun k : ℤ =>
    ENNReal.ofReal (w n den a k) • Measure.dirac ((k:ℝ)/(s:ℝ)) +
      volume.withDensity (fun x : ℝ => ENNReal.ofReal (w n den v k * hat ((s:ℝ)*x) k))

def CellRestriction (μ : Measure ℝ) : Prop :=
  μ.restrict (Ioo (-1:ℝ) 1) =
    (Measure.dirac 0 + volume.withDensity (fun x : ℝ => ENNReal.ofReal |x|)).restrict (Ioo (-1) 1)

theorem index_inner (n s : ℕ) (hn : 0 < n) (hs : 2*s ≤ n) (k : ℤ) (hk : k.natAbs ≤ s) :
    index n k = k.natAbs := by
  unfold index foldIndex
  by_cases hz : 0 ≤ k
  · rw [Int.emod_eq_of_lt hz (by omega)]
    omega
  · rw [← Int.add_emod_right k (n:ℤ), Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem unpack {s den : ℕ} {a v : Array ℕ} (h : W10HostileBand.innerMesh s den a v = true) :
    a[0]! = den ∧ (∀ j < s, j ≠ 0 → a[j]! = 0) ∧ (∀ j ≤ s, s*v[j]! = den*j) := by
  simp only [W10HostileBand.innerMesh,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at h
  exact ⟨h.1.1.1, fun j hj hj' => (h.1.2 j hj).resolve_left hj', fun j hj => h.2 j (by omega)⟩

theorem atoms_restrict {s : ℕ} (hs : 0 < s) (a : ℤ → ℝ) (h0 : a 0 = 1)
    (hi : ∀ k : ℤ, k ≠ 0 → k.natAbs < s → a k = 0) :
    (Measure.sum fun k : ℤ => ENNReal.ofReal (a k) • Measure.dirac ((k:ℝ)/s)).restrict (Ioo (-1:ℝ) 1) =
      (Measure.dirac 0).restrict (Ioo (-1:ℝ) 1) := by
  classical
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  rw [Measure.restrict_sum _ measurableSet_Ioo]
  ext1 t ht
  rw [Measure.sum_apply _ ht, tsum_eq_single (0:ℤ)]
  · simp [h0]
  · intro k hk
    by_cases hmem : (k:ℝ)/s ∈ Ioo (-1:ℝ) 1
    · have hl := (lt_div_iff₀ hs').mp hmem.1
      have hr := (div_lt_iff₀ hs').mp hmem.2
      have h₁ : -(s:ℤ) < k := by exact_mod_cast (show -(s:ℝ) < (k:ℝ) by linarith)
      have h₂ : k < (s:ℤ) := by exact_mod_cast (show (k:ℝ) < s by linarith)
      simp [hi k hk (by omega)]
    · simp [Measure.restrict_smul,restrict_dirac,hmem]

theorem grid_restriction (n s den : ℕ) (a v : Array ℕ)
    (hn : 0 < n) (hs : 0 < s) (hden : 0 < den) (hsn : 2*s ≤ n)
    (hm : W10HostileBand.innerMesh s den a v = true) : CellRestriction (gridMeasure n s den a v) := by
  obtain ⟨h0,hai,hvi⟩ := unpack hm
  have hden' : (den:ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have h0' : w n den a 0 = 1 := by
    simp [w,index,foldIndex,h0,hden']
  have ha' (k : ℤ) (hk : k ≠ 0) (hb : k.natAbs < s) : w n den a k = 0 := by
    simp only [w,index_inner n s hn hsn k hb.le,hai k.natAbs hb (by omega),Nat.cast_zero,zero_div]
  have hv' (k : ℤ) (hb : k.natAbs ≤ s) : w n den v k = |(k:ℝ)| / s := by
    simp only [w,index_inner n s hn hsn k hb]
    have hj : (s:ℝ)*(v[k.natAbs]! : ℝ) = (den:ℝ)*(k.natAbs:ℝ) := by exact_mod_cast hvi _ hb
    rw [Nat.cast_natAbs,Int.cast_abs] at hj
    field_simp
    linarith only [hj]
  let D : ℤ → ℝ → ℝ≥0∞ := fun k x => ENNReal.ofReal (w n den v k * hat ((s:ℝ)*x) k)
  have hDm (k : ℤ) : Measurable (D k) := by
    apply ENNReal.measurable_ofReal.comp
    apply Continuous.measurable
    dsimp [hat]
    fun_prop
  have hD : (Measure.sum fun k : ℤ => volume.withDensity (D k)).restrict (Ioo (-1:ℝ) 1) =
      (volume.withDensity (fun x:ℝ => ENNReal.ofReal |x|)).restrict (Ioo (-1:ℝ) 1) := by
    rw [← withDensity_tsum hDm, restrict_withDensity measurableSet_Ioo,
      restrict_withDensity measurableSet_Ioo]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Pi.tsum_apply (Pi.summable.mpr (fun _ => CompleteLattice.summable))]
    exact interp_knots s hs (w n den v) hv' x hx
  unfold CellRestriction gridMeasure
  rw [← Measure.sum_add_sum, Measure.restrict_add, Measure.restrict_add, atoms_restrict hs _ h0' ha']
  exact congrArg (fun m : Measure ℝ => (Measure.dirac 0).restrict (Ioo (-1:ℝ) 1) + m) hD

theorem grid20_restriction : CellRestriction (gridMeasure 400 20 200000000000 Grid20.atoms Grid20.knots) :=
  grid_restriction _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) W10HostileBand.openMesh20

theorem grid24_restriction : CellRestriction (gridMeasure 384 16 160000000000 Grid24.atoms Grid24.knots) :=
  grid_restriction _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) W10HostileBand.openMesh24

end
end W10BandMesh
