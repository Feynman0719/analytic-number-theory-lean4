import MR4Decomposition
import MR4Regular

noncomputable section
set_option autoImplicit false
open Finset Set Complex MeasureTheory
namespace MR2016

lemma bin_cont (lo hi H : ℝ) (hip : 0≤hi) (f : ℕ → ℝ) (v : ℕ) : Continuous (binPoly lo hi H f v) :=
  dirBlock_continuous _ _ (fun _p h => ((mem_intervalPrimes hip).mp (Finset.mem_filter.mp h).1).1.pos)

lemma bin_product_cont (X lo hi H : ℝ) (xp : 0<X) (hip : 0≤hi) (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (v : ℕ) :
    Continuous (binProduct X lo hi H B f v) := by
  let x := X/binBase H v
  have xx : 0<x := div_pos xp (Real.exp_pos _)
  have c : Continuous (fun t => cofactorPoly x lo hi t B f) := by
    simp_rw [cofactor_eq]; exact dirBlock_continuous _ _ (fun n h => Nat.cast_pos.mp (xx.trans_le ((mem_dyadic _ xx.le n).mp h).1))
  exact (bin_cont lo hi H hip f v).mul c

/-- Sieve-block extraction on a measurable set of frequencies, as used in (22). -/
theorem main_bin_restriction : ∃ C : ℝ, 0<C ∧ ∀ X lo hi H T : ℝ, 2≤H → H≤X → 0<lo → 0≤hi → 0≤T →
    ∀ (B : List (ℝ × ℝ)) (f : ℕ → ℝ), PositiveMultiplicative f →
    (∀ p ∈ intervalPrimes lo hi, ∀ r ∈ B, ¬(r.1≤(p:ℝ) ∧ (p:ℝ)≤r.2)) →
    ∀ U : Set ℝ, MeasurableSet U → U ⊆ Set.Ioc (-T) T →
    (∫ t in U, ‖mainPoly X t ((lo,hi)::B) f‖^2) ≤
      2*((binSet lo hi H).card:ℝ)*(∑ v ∈ binSet lo hi H, ∫ t in U, ‖binProduct X lo hi H B f v t‖^2) +
      C*(1+T/X)*(1/H+1/lo) := by
  obtain ⟨C,cp,H⟩ := main_bin_error
  refine ⟨2*C,by positivity,?_⟩
  intro X lo hi h T h2 hx lop hip tp B f hf outside U mu sub
  let I := binSet lo hi h
  let g := binProduct X lo hi h B f
  let F := fun t => mainPoly X t ((lo,hi)::B) f
  let e := fun t => F t-∑ v ∈ I,g v t
  have xp : 0<X := by linarith
  have gc (v : ℕ) : Continuous (g v) := bin_product_cont X lo hi h xp hip B f v
  have fc : Continuous F := main_cont _ _ xp _
  have ec : Continuous e := fc.sub (continuous_finsetSum I (fun v _ => gc v))
  have fi {a : ℝ → ℝ} (ha : Continuous a) : IntegrableOn a U := ha.integrableOn_Icc.mono_set (sub.trans Set.Ioc_subset_Icc_self)
  have ei : IntegrableOn (fun t => ‖e t‖^2) (Set.Ioc (-T) T) := (ec.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have gi : IntegrableOn (fun t => ∑ v ∈ I, ‖g v t‖^2) U := integrable_finsetSum I (fun v _ => fi ((gc v).norm.pow 2))
  have hb (t : ℝ) : ‖F t‖^2 ≤ 2*(I.card:ℝ)*(∑ v ∈ I, ‖g v t‖^2)+2*‖e t‖^2 := by
    have te : F t=(∑ v ∈ I,g v t)+e t := by dsimp [e]; abel
    have cs := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun v => ‖g v t‖)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at cs
    have v := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I (g · t)) 2
    have h0 := sq_nonneg (‖∑ v ∈ I,g v t‖-‖e t‖)
    nth_rw 1 [te]; exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans (by nlinarith only [cs,v,h0])
  have tint := setIntegral_mono_on (fi (fc.norm.pow 2)) ((gi.const_mul (2*(I.card:ℝ))).add ((ei.mono_set sub).const_mul 2)) mu (fun t _ => hb t)
  change (∫ t in U, ‖F t‖^2) ≤ ∫ t in U, 2*(I.card:ℝ)*(∑ v ∈ I, ‖g v t‖^2)+2*‖e t‖^2 at tint
  rw [integral_add (f := fun t => 2*(I.card:ℝ)*(∑ v ∈ I, ‖g v t‖^2)) (g := fun t => 2*‖e t‖^2) (gi.const_mul _) ((ei.mono_set sub).const_mul _),integral_const_mul,integral_const_mul,integral_finsetSum (f := fun v t => ‖g v t‖^2) I (fun v _ => fi ((gc v).norm.pow 2))] at tint
  refine tint.trans (add_le_add le_rfl ?_)
  have eh := (setIntegral_mono_set ei (.of_forall fun t => sq_nonneg _) (.of_forall sub))
  rw [←intervalIntegral.integral_of_le (by linarith : -T≤T)] at eh
  exact (mul_le_mul_of_nonneg_left (eh.trans (H X lo hi h T h2 hx lop hip tp B f hf outside)) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

lemma bin_card {lo hi H : ℝ} (hhi : 1≤hi) (hh : 0<H) :
    ((binSet lo hi H).card:ℝ)≤H*Real.log hi+1 := by
  have lg := Real.log_nonneg hhi
  have sub : binSet lo hi H ⊆ Finset.range (⌊H*Real.log hi⌋₊+1) := by
    intro v hv; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    have prop := (mem_intervalPrimes (zero_le_one.trans hhi)).mp hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr prop.1.pos) prop.2.2) hh.le)))
  have k := Finset.card_le_card sub
  rw [Finset.card_range] at k; exact (by exact_mod_cast k : ((binSet lo hi H).card:ℝ)≤((⌊H*Real.log hi⌋₊+1:ℕ):ℝ)).trans (by rw [Nat.cast_add_one]; linarith [Nat.floor_le (mul_nonneg hh.le lg)])

end MR2016
