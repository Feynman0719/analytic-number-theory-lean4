import MR3PrefixBand
import TrackARegion

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
namespace MR2016

def primeWidth (d : ℕ) : ℝ := (d:ℝ)^((3:ℝ)/4)/4
def primeWindow (d : ℕ) : Set ℝ := Ico ((d:ℝ)-primeWidth d) d

private lemma uniform_psi : ∃ C : ℝ, 0<C ∧ ∀ y : ℝ, 1/2≤y →
    Chebyshev.psi (y+y^((3:ℝ)/4))-Chebyshev.psi y ≤ C*y^((3:ℝ)/4) := by
  have ev := (ShortPrimes.track_a.1 (3/4) (by norm_num)).eventually_lt_const (by norm_num : (1:ℝ)<2)
  obtain ⟨a,ha⟩ := eventually_atTop.1 ev
  let b := max a 2
  let K := Chebyshev.psi (b+b^((3:ℝ)/4))
  have bb : 2≤b := le_max_right .. 
  have kn : 0≤K := Chebyshev.psi_nonneg _
  refine ⟨2+2*K,by positivity,?_⟩
  intro y hy
  have yp : 0<y := by linarith
  have rp : 0<y^((3:ℝ)/4) := Real.rpow_pos_of_pos yp _
  by_cases h : a≤y
  · have k := (div_lt_iff₀ rp).mp (ha y h)
    nlinarith [mul_nonneg kn rp.le]
  · have hle : y≤b := (le_of_not_ge h).trans (le_max_left ..)
    have l : Chebyshev.psi (y+y^((3:ℝ)/4))≤K := Chebyshev.psi_mono (add_le_add hle (Real.rpow_le_rpow yp.le hle (by norm_num)))
    have r : 1/2≤y^((3:ℝ)/4) := by
      calc
        _ = (1/2:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ (1/2:ℝ)^((3:ℝ)/4) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) hy (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left r kn,Chebyshev.psi_nonneg y]

lemma window_geometry (d : ℕ) (hd : 1≤d) (y : ℝ) (h : y∈primeWindow d) :
    (d:ℝ)/2≤y ∧ y<(d:ℝ) ∧ (d:ℝ)≤y+y^((3:ℝ)/4) := by
  have dd : 1≤(d:ℝ) := by exact_mod_cast hd
  have w : (d:ℝ)^((3:ℝ)/4)≤d := by simpa using Real.rpow_le_rpow_of_exponent_le dd (by norm_num : (3:ℝ)/4≤1)
  obtain ⟨lo,hi⟩ := h
  dsimp only [primeWidth] at lo
  have yd : (d:ℝ)/2≤y := by linarith
  have yp : 0≤y := by linarith
  have r := Real.rpow_le_rpow (show 0≤(d:ℝ)/2 by positivity) yd (by norm_num : (0:ℝ)≤3/4)
  rw [Real.div_rpow (by positivity) (by norm_num)] at r
  have tw : (2:ℝ)^((3:ℝ)/4)≤2 := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ)) (by norm_num : (3:ℝ)/4≤1)
  have z : (d:ℝ)^((3:ℝ)/4)/2 ≤ y^((3:ℝ)/4) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) tw).trans r
  exact ⟨yd,hi,by linarith [show 0≤(d:ℝ)^((3:ℝ)/4) by positivity]⟩

/-- Uniform multiplicity, with Mangoldt weights, of the short intervals used to average S(N/d). -/
theorem prime_window_density : ∃ K : ℝ, 0<K ∧ ∀ (N : ℕ) (y : ℝ),
    (∑ d ∈ Finset.Icc 1 N, (primeWindow d).indicator (fun _ => ArithmeticFunction.vonMangoldt d/primeWidth d) y)≤K := by
  classical
  obtain ⟨C,hC,H⟩ := uniform_psi
  refine ⟨4*C,by positivity,?_⟩
  intro N y
  let D := (Finset.Icc 1 N).filter fun d => y∈primeWindow d
  have eq : (∑ d ∈ Finset.Icc 1 N, (primeWindow d).indicator (fun _ => ArithmeticFunction.vonMangoldt d/primeWidth d) y)=
      ∑ d ∈ D, ArithmeticFunction.vonMangoldt d/primeWidth d := by simp [D,Finset.sum_filter,Set.indicator]
  rw [eq]
  by_cases ne : D.Nonempty
  · obtain ⟨d0,h0⟩ := ne
    have geom {d : ℕ} (hd : d∈D) := window_geometry d (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1 y (Finset.mem_filter.mp hd).2
    have yp : 1/2≤y := by
      have h := (geom h0).1
      have dd : 1≤(d0:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp h0).1).1
      linarith
    let r := y^((3:ℝ)/4)
    have rp : 0<r := Real.rpow_pos_of_pos (by linarith) _
    have sub : D ⊆ Finset.Ioc ⌊y⌋₊ ⌊y+r⌋₊ := by
      intro d hd
      exact Finset.mem_Ioc.mpr ⟨Nat.floor_lt (by linarith) |>.mpr (geom hd).2.1,Nat.le_floor (geom hd).2.2⟩
    have mass : ∑ d ∈ D, ArithmeticFunction.vonMangoldt d ≤ C*r := by
      apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
      have floor := Nat.floor_le_floor (show y≤y+r by linarith)
      have eq : (∑ d ∈ Finset.Ioc ⌊y⌋₊ ⌊y+r⌋₊, ArithmeticFunction.vonMangoldt d) =
        Chebyshev.psi (y+r)-Chebyshev.psi y := by
        simp only [Chebyshev.psi_eq_sum_Icc]
        have union : Finset.Icc 0 ⌊y⌋₊ ∪ Finset.Ioc ⌊y⌋₊ ⌊y+r⌋₊ = Finset.Icc 0 ⌊y+r⌋₊ := by
          ext d; simp only [Finset.mem_union,Finset.mem_Icc,Finset.mem_Ioc]; omega
        rw [←union,Finset.sum_union]
        · ring
        · exact Finset.disjoint_left.mpr fun d h j => (Finset.mem_Ioc.mp j).1.not_ge (Finset.mem_Icc.mp h).2
      rw [eq]; exact H y yp
    calc
      _ ≤ ∑ d ∈ D, (4/r)*ArithmeticFunction.vonMangoldt d := Finset.sum_le_sum fun d hd => by
        have powd := Real.rpow_le_rpow (by linarith : 0≤y) (geom hd).2.1.le (by norm_num : (0:ℝ)≤3/4)
        change _/((d:ℝ)^((3:ℝ)/4)/4)≤_
        rw [div_div_eq_mul_div]
        apply (div_le_div_of_nonneg_left (by positivity [ArithmeticFunction.vonMangoldt_nonneg (n := d)]) rp powd).trans_eq
        ring
      _ = (4/r)*∑ d ∈ D, ArithmeticFunction.vonMangoldt d := (Finset.mul_sum ..).symm
      _ ≤ (4/r)*(C*r) := mul_le_mul_of_nonneg_left mass (by positivity)
      _ = _ := by field_simp
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne,hC.le]
end MR2016
