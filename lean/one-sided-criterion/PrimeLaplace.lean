import PrimeDirichlet
import LandauLemma
open Complex Real MeasureTheory Set Filter ArithmeticFunction
open scoped Topology LSeries.notation
namespace OneSided
noncomputable section
variable (d : Nat.Primes) (q : ℕ)
theorem weight_bounds (n : ℕ) : 0 ≤ weight d q n ∧ weight d q n ≤ 2*vonMangoldt n := by
  have H := vonMangoldt_nonneg (n := n)
  unfold weight
  split_ifs
  · rcases jacobiSym.trichotomy n d.val with e|e|e <;> rw [e] <;> push_cast <;> constructor <;> linarith
  · exact ⟨le_rfl,by linarith⟩

def smooth (v : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, weight d q n*((n:ℝ)⁻¹-(Real.exp v)⁻¹)

def atom (s : ℂ) (n : ℕ) (v : ℝ) : ℂ :=
  if n = 0 then 0 else
    (Ici (Real.log (n:ℝ))).indicator (fun u : ℝ ↦
      (weight d q n:ℂ)*((n:ℂ)⁻¹*Complex.exp ((1-s)*u)-Complex.exp (-s*u))) v

private theorem atom_eq {s : ℂ} {v : ℝ} {n : ℕ} (hn : n ≠ 0) :
    atom d q s n v = if n ≤ ⌊Real.exp v⌋₊ then
      ((weight d q n * ((n:ℝ)⁻¹-(Real.exp v)⁻¹):ℝ):ℂ)*Complex.exp ((1-s)*v) else 0 := by
  have he : Real.log (n:ℝ) ≤ v ↔ n ≤ ⌊Real.exp v⌋₊ := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero hn),Nat.le_floor_iff (Real.exp_pos _).le]
  simp only [atom,hn,ite_false,indicator_apply,mem_Ici,he]
  split_ifs
  · push_cast
    have hh : (Complex.exp v)⁻¹ * Complex.exp ((1-s)*v) = Complex.exp (-s*v) := by
      rw [← Complex.exp_neg,← Complex.exp_add]; congr 1;ring
    rw [← hh]; ring
  · rfl

theorem sum_atom (s : ℂ) (v : ℝ) : ∑' n, atom d q s n v = (smooth d q v:ℂ)*Complex.exp ((1-s)*v) := by
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp v⌋₊)]
  · simp only [smooth,Complex.ofReal_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    have hh := Finset.mem_Icc.mp hn
    rw [atom_eq d q (by omega : n ≠ 0),ite_eq_left_iff.mpr (fun h ↦ (h hh.2).elim)]
  · intro n hn
    by_cases h : n=0
    · simp [atom,h]
    · rw [atom_eq d q h,ite_eq_right_iff.mpr (fun e ↦ (hn (Finset.mem_Icc.mpr ⟨by omega,e⟩)).elim)]

private theorem atom_int (s : ℂ) (hs : 1<s.re) (n : ℕ) :
    IntegrableOn (atom d q s n) (Ioi 0) := by
  by_cases hn : n=0
  · subst n; change IntegrableOn (fun _ : ℝ ↦ (0:ℂ)) _; exact integrableOn_zero
  · have h1 := integrableOn_exp_mul_complex_Ioi (a := 1-s) (by simp;linarith) (Real.log n)
    have h2 := integrableOn_exp_mul_complex_Ioi (a := -s) (by simp;linarith) (Real.log n)
    have H := (((h1.const_mul (n:ℂ)⁻¹).sub h2).const_mul (weight d q n:ℂ))
    have H' := (integrable_indicator_iff measurableSet_Ici).mpr (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi H)
    unfold atom; simp only [hn,ite_false]; exact H'.integrableOn

theorem integral_atom {s : ℂ} (hs : 1<s.re) (n : ℕ) :
    (∫ v : ℝ in Ioi 0, atom d q s n v) = LSeries.term (fun k ↦ (weight d q k:ℂ)) s n / (s*(s-1)) := by
  by_cases hn : n=0
  · simp [atom,hn]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have ha : (1-s).re < 0 := by simp; linarith
  have hb : (-s).re < 0 := by simp; linarith
  have he {z : ℂ} : Complex.exp (z*(Real.log (n:ℝ):ℝ)) = (n:ℂ)^z := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),mul_comm,Complex.natCast_log]
  simp only [atom,hn,ite_false,LSeries.term_of_ne_zero hn]
  rw [setIntegral_indicator measurableSet_Ici,← setIntegral_congr_set (Filter.EventuallyEqSet.inter (.rfl (s := Ioi (0:ℝ))) (Ioi_ae_eq_Ici (a := Real.log (n:ℝ))))]
  have hset : Ioi (0:ℝ) ∩ Ioi (Real.log (n:ℝ)) = Ioi (Real.log (n:ℝ)) :=
    inter_eq_right.mpr (Ioi_subset_Ioi h0)
  rw [hset,integral_const_mul,integral_sub ((integrableOn_exp_mul_complex_Ioi ha _).const_mul _)
    (integrableOn_exp_mul_complex_Ioi hb _),integral_const_mul,integral_exp_mul_complex_Ioi ha,integral_exp_mul_complex_Ioi hb,
    he,he,Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn),Complex.cpow_one,Complex.cpow_neg]
  have hsz : s ≠ 0 := fun e ↦ by norm_num [e] at hs
  have hs1 : s ≠ 1 := fun e ↦ by simp [e] at hs
  have hpow := Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn) : (n:ℂ) ≠ 0 ∨ s=0)
  field_simp [Nat.cast_ne_zero.mpr hn,hpow,hsz,sub_ne_zero.mpr hs1,sub_ne_zero.mpr hs1.symm];ring

theorem smooth_transform {s : ℂ} (hs : 1<s.re) :
    laplace (smooth d q) s = LSeries (fun n ↦ (weight d q n:ℂ)) s / (s*(s-1)) := by
  have hn (n : ℕ) (v : ℝ) : (‖atom d q s n v‖:ℂ) = atom d q (s.re:ℂ) n v := by
    by_cases h : n=0
    · simp [atom,h]
    · rw [atom_eq d q h,atom_eq d q h]
      split_ifs with hn
      · have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
        have he := (Nat.le_floor_iff (Real.exp_pos _).le).mp hn
        have hnn := mul_nonneg (weight_bounds d q n).1 (sub_nonneg.mpr (inv_anti₀ hp he))
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnn]
        simp only [Complex.norm_exp,
          mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,sub_re,one_re,ofReal_mul,ofReal_exp,ofReal_sub,ofReal_one]
      · simp
  have habs (n : ℕ) : (∫ v : ℝ in Ioi 0, ‖atom d q s n v‖) =
      ‖LSeries.term (fun k ↦ (weight d q k:ℂ)) (s.re:ℂ) n / ((s.re:ℂ)*(s.re-1))‖ := by
    rw [← integral_atom d q (by exact hs),← show (∫ v : ℝ in Ioi 0, (↑‖atom d q s n v‖:ℂ)) =
      ∫ v : ℝ in Ioi 0, atom d q (s.re:ℂ) n v from integral_congr_ae (.of_forall (hn n)),
      integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hseries : LSeriesSummable (fun k ↦ (weight d q k:ℂ)) (s.re:ℂ) := by
    apply (LSeriesSummable_vonMangoldt (s := (s.re:ℂ)) hs).norm.mul_left (2:ℝ) |>.of_norm_bounded
    intro k
    by_cases h : k=0
    · simp [h]
    · simp only [LSeries.term_of_ne_zero h,norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (weight_bounds d q k).1,abs_of_nonneg vonMangoldt_nonneg]
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (weight_bounds d q k).2 (norm_nonneg _)
  have hsum := hasSum_integral_of_summable_integral_norm (atom_int d q s hs) (by
    simp_rw [habs]; exact (hseries.div_const ((s.re:ℂ)*(s.re-1))).norm)
  simp_rw [sum_atom,integral_atom d q hs] at hsum
  exact hsum.tsum_eq.symm.trans (tsum_div_const ..)

end
end OneSided
