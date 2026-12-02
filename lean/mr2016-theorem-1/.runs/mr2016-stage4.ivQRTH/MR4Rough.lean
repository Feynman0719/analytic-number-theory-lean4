import MR4SieveMass
import MR4Exceptional

noncomputable section
set_option autoImplicit false
open Finset Set Filter Complex
namespace MR2016

def rough (p q : ℝ) := countedTwist (fun _ => 1) p q 0

lemma rough_value (p q : ℝ) (n : ℕ) : rough p q n = if primeCountIn p q n=0 then 1 else 0 := by
  by_cases z : primeCountIn p q n=0 <;> simp [rough,countedTwist,z]

/-- The auxiliary prime-free remainder. The corrected Halász theorem is applied
at t=0; every forbidden prime costs exactly 1/p in every twist. -/
theorem rough_harmonic_mass : ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop,
    let L := Real.log X
    let l := L^((47:ℝ)/48)
    let h := L/Real.log L
    (∑ n ∈ (dyadicNaturals X).filter (fun n => primeCountIn (Real.exp l) (Real.exp h) n=0), 1/(n:ℝ)) ≤ C*L^(-(1/50):ℝ) := by
  obtain ⟨A,ap,H⟩ := corrected_lemma_one
  obtain ⟨K,kn,M⟩ := auxiliary_mertens
  let C := 100*Real.exp K+3
  refine ⟨A*C,by dsimp [C]; positivity,?_⟩
  have ev : ∀ᶠ L : ℝ in atTop, 2≤Real.log L ∧ 1≤L ∧
      Real.log L≤L^((1:ℝ)/48) ∧ Real.log (Real.log L)≤Real.log L/2000 := by
    have v := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/48)).bound one_pos
    have w := Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/2000)
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2,eventually_ge_atTop (1:ℝ),v,Real.tendsto_log_atTop.eventually w] with L a b c d
    have lg := Real.log_nonneg b
    have ll := Real.log_nonneg (by linarith : 1≤Real.log L)
    refine ⟨a,b,by simpa only [one_mul,Real.norm_eq_abs,abs_of_nonneg lg,abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans b) _)] using c,?_⟩
    change ‖Real.log (Real.log L)‖≤(1/2000)*‖Real.log L‖ at d
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg lg,abs_of_nonneg ll] at d; linarith
  filter_upwards [H,Real.tendsto_log_atTop.eventually M,Real.tendsto_log_atTop.eventually ev,eventually_ge_atTop (1:ℝ)] with X e m ev x1
  intro L l h
  change 2≤Real.log L ∧ 1≤L ∧ _ at ev
  obtain ⟨ll,L1,lub,llu⟩ := ev
  change Real.log L≤L^((1:ℝ)/48) at lub
  change Real.log (Real.log L)≤Real.log L/2000 at llu
  have xp := zero_lt_one.trans_le x1
  have lp := zero_lt_one.trans_le L1
  have lg : 0<Real.log L := by linarith
  have lp' : 0<l := Real.rpow_pos_of_pos lp _
  have hp : 0<h := div_pos lp lg
  have low : L^((49:ℝ)/64)≤l := Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)
  have lh : l≤h := (le_div_iff₀ lg).mpr <| calc
    _ ≤ l*L^((1:ℝ)/48) := mul_le_mul_of_nonneg_left lub lp'.le
    _ = L := by dsimp [l]; rw [←Real.rpow_add lp]; norm_num
  have hL : h≤L := div_le_self lp.le (by linarith)
  let f := rough (Real.exp l) (Real.exp h)
  have fm : RealMultiplicative f := countedTwist_multiplicative ⟨rfl,by simp⟩ _ _ _
  have fb (n : ℕ) : |f n|≤1 := by dsimp [f]; rw [rough_value]; split <;> norm_num
  let D := minDistance X f 0 L
  obtain ⟨v,_,dist⟩ := minDistance_attained X f 0 L lp.le
  have lower : Real.log (h/l)-K≤D := by
    apply (m l h low lh hL).trans
    rw [show D=primeDistance X f (0+v) from dist,primeDistance]
    let P := primes (cutoff L) l h
    let full := primes (cutoff L) 0 L
    have sub : P⊆full := by
      intro p hp
      obtain ⟨a,pr,b,c⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨a,pr,lp'.trans b,c.trans hL⟩
    have zero (p : ℕ) (hp : p∈P) : f p=0 := by
      obtain ⟨_,pr,b,c⟩ := Finset.mem_filter.mp hp
      rw [show f p=rough (Real.exp l) (Real.exp h) p from rfl,rough_value,primeCountIn,pr.primeFactors]
      have pp : 0<(p:ℝ) := Nat.cast_pos.mpr pr.pos
      simp [(Real.le_log_iff_exp_le pp).mp b.le,(Real.log_le_iff_le_exp pp).mp c]
    calc
      _ = ∑ p ∈ P, (p:ℝ)⁻¹*(1-f p*Real.cos ((0+v)*Real.log p)) := Finset.sum_congr rfl fun p hp => by simp [zero p hp]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun p _ _ => by
        apply mul_nonneg (by positivity); have h := mul_le_mul (fb p) (Real.abs_cos_le_one ((0+v)*Real.log p)) (abs_nonneg _) zero_le_one
        rw [←abs_mul,one_mul] at h; linarith [le_abs_self (f p*Real.cos ((0+v)*Real.log p))]
  have logratio : Real.log (h/l)=(1/48)*Real.log L-Real.log (Real.log L) := by
    dsimp [h,l]; rw [Real.log_div (div_pos lp lg).ne' (Real.rpow_pos_of_pos lp _).ne',Real.log_div lp.ne' lg.ne',Real.log_rpow lp]; ring
  have fac : (1+D)*Real.exp (-D)≤100*Real.exp K*L^(-(1/50):ℝ) := by
    have z := Real.add_one_le_exp (D/100)
    calc
      _ ≤ 100*Real.exp (D/100)*Real.exp (-D) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 100*Real.exp (D/100-D) := by rw [mul_assoc,←Real.exp_add]; rfl
      _ ≤ 100*Real.exp (K+Real.log L*(-(1/50))) := by gcongr; rw [logratio] at lower; linarith
      _ = _ := by rw [Real.exp_add,Real.rpow_def_of_pos lp]; ring
  have inv : 1/L≤L^(-(1/50):ℝ) := by rw [one_div,←Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)
  have err : Real.log L/L≤2*L^(-(1/50):ℝ) := calc
    _ ≤ 2*Real.sqrt L/L := div_le_div_of_nonneg_right (log_sqrt_majorant lp) lp.le
    _ = 2*L^(-(1/2):ℝ) := by rw [Real.sqrt_eq_rpow,show -(1/2:ℝ)=1/2-1 by norm_num,Real.rpow_sub lp,Real.rpow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le L1 (by norm_num : -(1/2:ℝ)≤ -(1/50))) (by norm_num)
  have b := e f fm fb 0 L L1
  have eq : dyadicF X 0 f = ((∑ n ∈ (dyadicNaturals X).filter (fun n => primeCountIn (Real.exp l) (Real.exp h) n=0), 1/(n:ℝ)):ℝ) := by
    unfold dyadicF; rw [Finset.sum_filter,Complex.ofReal_sum]; refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [f]; rw [rough_value]; split <;> simp_all only [Complex.ofReal_zero,Complex.ofReal_one,zero_mul,add_zero,Complex.cpow_one,zero_div,Complex.ofReal_div,Complex.ofReal_natCast]
  rw [eq,Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at b
  apply b.trans; dsimp only [halaszFactor,C]
  rw [mul_assoc A]
  apply mul_le_mul_of_nonneg_left _ ap.le
  change (1+D)*Real.exp (-D)+1/L+Real.log L/L ≤ _
  linarith
end MR2016
