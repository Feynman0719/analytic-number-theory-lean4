import MR4Rough
import MR4Restriction

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Finset Set MeasureTheory Filter Complex
namespace MR2016

theorem remove_aux_mean : ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop,
    let L := Real.log X
    let a := Real.exp (L^((47:ℝ)/48))
    let z := Real.exp (L/Real.log L)
    ∀ (T : ℝ), 0≤T → T≤X → ∀ (B : List (ℝ × ℝ)) (f : ℕ → ℝ), PositiveMultiplicative f →
    ∀ U : Set ℝ, MeasurableSet U → U ⊆ Set.Ioc (-T) T →
    (∫ t in U, ‖mainPoly X t B f‖^2) ≤ 2*(∫ t in U, ‖mainPoly X t ((a,z)::B) f‖^2)+C*L^(-(1/50):ℝ) := by
  obtain ⟨A,ap,roughBound⟩ := rough_harmonic_mass
  obtain ⟨K,kp,mean⟩ := dirBlock_mean
  refine ⟨2*(2+2*K)*A,by positivity,?_⟩
  filter_upwards [roughBound,eventually_ge_atTop (1:ℝ)] with X mass x1
  intro L a z T tp tx B f hf U mU sub
  have xp := zero_lt_one.trans_le x1
  let S := (dyadicNaturals X).filter (fun n => primeCountIn a z n=0)
  let c := fun n : ℕ => (sift B f n:ℂ)
  let E := dirBlock S c
  let F := fun t => mainPoly X t B f
  let G := fun t => mainPoly X t ((a,z)::B) f
  let d := L^(-(1/50):ℝ)
  have nX {n : ℕ} (m : n∈S) : X≤(n:ℝ) := ((mem_dyadic _ xp.le n).mp (Finset.mem_filter.mp m).1).1
  have positive {n : ℕ} (m : n∈S) : 0<n := Nat.cast_pos.mp (xp.trans_le (nX m))
  have supp : S⊆Finset.Icc 1 ⌊2*X⌋₊ := fun n m => Finset.mem_Icc.mpr ⟨positive m,(Finset.mem_Icc.mp (Finset.mem_filter.mp m).1).2⟩
  have identity (t : ℝ) : F t=G t+E t := by
    dsimp only [F,G,E,mainPoly,dyadicF,dirBlock,S,c]
    rw [show dyadicSet X=dyadicNaturals X from rfl,Finset.sum_filter,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases zero : primeCountIn a z n=0
    · simp [sift,meetsBlocks,zero]
    · have yes : 0<primeCountIn a z n := Nat.pos_of_ne_zero zero
      have same : meetsBlocks ((a,z)::B) n=meetsBlocks B n := by
        change (decide (0<primeCountIn a z n) && meetsBlocks B n)=_; rw [decide_eq_true yes,Bool.true_and]
      simp only [sift,same,ite_eq_right zero,add_zero]
  have ei := dirBlock_continuous S c (fun n m => positive m)
  have ec : Continuous (fun t => ‖E t‖^2) := ei.norm.pow 2
  have fc : Continuous (fun t => ‖F t‖^2) := (main_cont B X xp f).norm.pow 2
  have gc : Continuous (fun t => ‖G t‖^2) := (main_cont ((a,z)::B) X xp f).norm.pow 2
  have fi {g : ℝ → ℝ} (hg : Continuous g) : IntegrableOn g U := hg.integrableOn_Icc.mono_set (sub.trans Set.Ioc_subset_Icc_self)
  have bound := setIntegral_mono_on (fi fc) (((fi gc).add (fi ec)).const_mul 2) mU (fun t _ => by
    change ‖F t‖^2 ≤ 2*(‖G t‖^2+‖E t‖^2)
    rw [identity]; exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans (by nlinarith only [sq_nonneg (‖G t‖-‖E t‖)]))
  change (∫ t in U, ‖F t‖^2)≤∫ t in U,2*(‖G t‖^2+‖E t‖^2) at bound
  rw [integral_const_mul,integral_add (f := fun t => ‖G t‖^2) (g := fun t => ‖E t‖^2) (fi gc) (fi ec)] at bound
  have ie : IntegrableOn (fun t => ‖E t‖^2) (Set.Ioc (-T) T) := ec.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have I := setIntegral_mono_set ie (.of_forall fun t => sq_nonneg _) (.of_forall sub)
  rw [←intervalIntegral.integral_of_le (by linarith : -T≤T)] at I
  have M := (I.trans (mean S c _ supp (-T) T (by linarith)))
  have coeff : (∑ n ∈ S, ‖c n‖^2/(n:ℝ)^2) ≤ (1/X)*(A*d) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left mass (by positivity : 0≤1/X))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro n hn
    have cn : ‖c n‖≤1 := by dsimp [c]; rw [Complex.norm_real,Real.norm_eq_abs]; exact sift_bounded B f hf (positive hn)
    have np : 0<(n:ℝ) := Nat.cast_pos.mpr (positive hn)
    calc
      _ ≤ 1/(n:ℝ)^2 := div_le_div_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) cn 2).trans_eq (one_pow _)) (sq_nonneg _)
      _ = 1/(n:ℝ)*(1/n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le xp (nX hn)) (by positivity)
  have front : T-(-T)+K*(⌊2*X⌋₊:ℝ)≤(2+2*K)*X := by nlinarith only [tx,mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0≤2*X)) kp.le]
  have Ebound := M.trans (mul_le_mul front coeff (Finset.sum_nonneg fun n _ => by positivity) (by positivity))
  have cancel : (2+2*K)*X*((1/X)*(A*d))=(2+2*K)*A*d := by field_simp
  rw [cancel] at Ebound
  linarith
end MR2016
