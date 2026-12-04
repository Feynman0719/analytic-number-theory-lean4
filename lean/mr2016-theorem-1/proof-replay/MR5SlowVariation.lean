import MR5CommonMean
import MR4SieveMask

noncomputable section
set_option autoImplicit false
open Set Finset Filter
namespace MR2016

private lemma closed_prefix_cmp (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) (m : ℕ) :
    |fullPrefix f m| ≤ ‖prefixAt f 0 m‖+2 := by
  have id : (∑ n ∈ Finset.range m,f n)+f m=f 0+fullPrefix f m := by
    rw [←Finset.sum_range_succ,Finset.range_eq_Ico,Finset.Ico_add_one_right_eq_Icc,
      ←Finset.add_sum_Ioc_eq_sum_Icc (f := f) (Nat.zero_le m)]; rfl
  have norm : ‖prefixAt f 0 m‖=|∑ n ∈ Finset.range m,f n| := by
    simp only [prefixAt,twistedTerm,phase,neg_zero,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,
      ←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  rw [norm]
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp (hf 0)).1,(abs_le.mp (hf 0)).2,(abs_le.mp (hf m)).1,(abs_le.mp (hf m)).2,
    le_abs_self (∑ n ∈ Finset.range m,f n),neg_abs_le (∑ n ∈ Finset.range m,f n)]

/-- There is one center for all comparable sharp prefixes of each real
multiplicative function; the exponent leaves room to difference long windows. -/
theorem common_prefix_center : ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ f : ℕ → ℝ, PositiveMultiplicative f → ∃ A : ℝ, ∀ m : ℕ, m≤N → N≤8*m →
      |fullPrefix f m-m*A|≤C*N*(Real.log N)^(-(19/100):ℝ) := by
  obtain ⟨B,bp,E⟩ := mobius_mean_bound
  obtain ⟨C,cp,H⟩ := large_distance_prefix
  obtain ⟨K,hK⟩ := eventually_atTop.mp H
  let atN : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨B+2*C+2,by positivity,?_⟩
  filter_upwards [E,atN.eventually_ge_atTop 1600,eventually_ge_atTop (8*K+1),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 16] with N e big NK Lb
  intro f hf
  let g := fun n : ℕ => normalizedAF f n
  have gm : RealMultiplicative g := by
    have ar : (normalizedAF f).IsMultiplicative := ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
      ⟨(normalizedAF_apply _ one_ne_zero).trans hf.1,fun a b cop => by rw [normalizedAF_apply _ (mul_ne_zero a b),normalizedAF_apply _ a,normalizedAF_apply _ b,hf.2.1 _ _ (Nat.pos_of_ne_zero a) (Nat.pos_of_ne_zero b) cop]⟩
    exact ⟨ar.1,fun _ _ cop => ar.2 cop⟩
  have gb (n : ℕ) : |g n|≤1 := by
    obtain rfl|nn := Nat.eq_zero_or_pos n
    · simp [g,normalizedAF]
    · rw [show g n=f n from normalizedAF_apply f nn.ne']; exact hf.2.2 n nn
  have same (m) : fullPrefix f m=fullPrefix g m := Finset.sum_congr rfl (fun n hn =>
    (normalizedAF_apply f (Finset.mem_Ioc.mp hn).1.ne').symm)
  let L := Real.log N
  have lp : 0<L := by change 16≤L at Lb; linarith
  have l1 : 1≤L := by change 16≤L at Lb; linarith
  have np : 0<N := by omega
  have nr : 0<(N:ℝ) := Nat.cast_pos.mpr np
  by_cases near : primeDistance N g 0 ≤ (81/100:ℝ)*Real.log L
  · refine ⟨divisorCenter g N,?_⟩
    intro m mn _
    rw [same]
    apply (prefix_floor_error g mn).trans ((e g gm gb).trans _)
    have expo := Real.exp_le_exp.mpr near
    rw [mul_comm (81/100:ℝ),←Real.rpow_def_of_pos lp] at expo
    have calcPow : L^((81:ℝ)/100)/L=L^(-(19/100):ℝ) := by
      rw [show (-(19/100):ℝ)=(81/100:ℝ)-1 by norm_num, Real.rpow_sub lp,Real.rpow_one]
    calc
      _ ≤ B*N*L^((81:ℝ)/100)/L := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left expo (by positivity)) lp.le
      _ = B*N*L^(-(19/100):ℝ) := by rw [mul_div_assoc,calcPow]
      _ ≤ _ := by gcongr; linarith
  · refine ⟨0,?_⟩
    intro m mn nm
    have mp : 0< m := by omega
    have mr : 0<(m:ℝ) := Nat.cast_pos.mpr mp
    have scales : L≤Real.log 8+Real.log m := by
      rw [←Real.log_mul (by norm_num) mr.ne']; exact Real.log_le_log nr (by exact_mod_cast nm)
    have ls : L/2≤Real.log m := by
      change 16≤L at Lb; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
    have lmp : 0<Real.log m := by linarith
    have lu : Real.log (Real.log m)≤Real.log L := Real.log_le_log lmp (Real.log_le_log mr (by exact_mod_cast mn))
    have gap := distance_gap mp mn nm g gb
    have far : (4/5:ℝ)*Real.log (Real.log m)≤primeDistance m g 0 := by
      change 1600≤Real.log L at big; linarith only [lt_of_not_ge near,gap,big,lu]
    have h := hK m (by omega) g gm gb far
    have power : (Real.log m)^(-(19/100):ℝ)≤2*L^(-(19/100):ℝ) := by
      apply (Real.rpow_le_rpow_of_nonpos (by positivity : 0<L/2) ls (by norm_num : (-(19/100):ℝ)≤0)).trans
      rw [Real.div_rpow lp.le (by norm_num : (0:ℝ)≤2),div_eq_mul_inv,←Real.rpow_neg (by norm_num : (0:ℝ)≤2),neg_neg,mul_comm]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg lp.le _)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (19/100:ℝ)≤1)).trans_eq (Real.rpow_one _)
    have unit : 1≤(N:ℝ)*L^(-(19/100):ℝ) := by
      rw [Real.rpow_neg lp.le,←div_eq_mul_inv,one_le_div (Real.rpow_pos_of_pos lp _)]
      exact (Real.rpow_le_rpow_of_exponent_le l1 (by norm_num : (19/100:ℝ)≤1)).trans ((Real.rpow_one L).le.trans (Real.log_le_self nr.le))
    have main : C*m*(Real.log m)^(-(19/100):ℝ)≤C*N*(2*L^(-(19/100):ℝ)) := by gcongr
    rw [mul_zero,sub_zero,same]
    have base := closed_prefix_cmp g gb m
    change _ ≤ (B+2*C+2)*N*L^(-(19/100):ℝ)
    nlinarith only [base,h,main,unit,mul_nonneg bp.le (mul_nonneg nr.le (Real.rpow_nonneg lp.le (-(19/100):ℝ)))]
end MR2016
