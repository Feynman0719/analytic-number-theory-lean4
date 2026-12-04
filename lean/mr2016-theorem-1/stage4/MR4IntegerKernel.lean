import PhasePrefixes
import MR4Sparse

noncomputable section
set_option autoImplicit false
open Finset Complex Real
open scoped ComplexConjugate
namespace MR2016

def intGram (N : ℕ) (u : ℝ) := ∑ n ∈ Finset.Ioc N (2*N), phase u n

lemma norm_phase (u : ℝ) (n : ℕ) : ‖phase u n‖=1 := by
  rw [phase,Complex.norm_exp]; simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]; ring_nf; exact Real.exp_zero

private lemma intGram_neg (N : ℕ) (u : ℝ) : intGram N (-u)=conj (intGram N u) := by
  simp only [intGram,map_sum]; apply Finset.sum_congr rfl; intro n _
  simp only [phase,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]; congr 1; ring

private lemma intGram_track (N : ℕ) (u : ℝ) : intGram N (-u)=
    ∑ n ∈ Finset.Ioc (N:ℤ) (2*N), Salt.ExpSum.eR (Salt.ExpSum.phi u n) := by
  unfold intGram; apply Finset.sum_nbij' (fun n : ℕ => (n:ℤ)) Int.toNat
  · intro n hn; have := Finset.mem_Ioc.mp hn; apply Finset.mem_Ioc.mpr; omega
  · intro n hn; have := Finset.mem_Ioc.mp hn; apply Finset.mem_Ioc.mpr; omega
  · intro _ _; simp
  · intro n hn; have := Finset.mem_Ioc.mp hn; omega
  · intro n _; unfold phase Salt.ExpSum.eR Salt.ExpSum.phi; push_cast; congr 1; field_simp [Real.pi_ne_zero]

/-- The unweighted integer kernel needed for the small-prime-polynomial class.
Kusmin–Landau controls |u|≤N and the second-derivative estimate handles |u|≥N. -/
theorem integer_gram_kernel (N : ℕ) (N2 : 2≤N) (u : ℝ) :
    ‖intGram N u‖ ≤ 2304*((N:ℝ)/(1+|u|)+(1+Real.sqrt |u|)) := by
  let t := |u|
  have t0 : 0≤t := abs_nonneg _
  have NN : 2≤(N:ℝ) := by exact_mod_cast N2
  have np : 0<(N:ℝ) := by linarith
  have sym : ‖intGram N u‖=‖intGram N (-t)‖ := by
    dsimp [t]; rcases le_or_gt 0 u with h|h
    · rw [abs_of_nonneg h,intGram_neg,Complex.norm_conj]
    · rw [abs_of_neg h,neg_neg]
  rw [sym]; change _≤2304*((N:ℝ)/(1+t)+(1+Real.sqrt t))
  have st := Real.sqrt_nonneg t
  have den : 0<1+t := by linarith
  by_cases one : t≤1
  · have trivial : ‖intGram N (-t)‖≤(N:ℝ) := by
      apply (norm_sum_le ..).trans
      simp only [norm_phase,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
      exact_mod_cast (show 2*N-N≤N by omega)
    apply trivial.trans
    have nle : (N:ℝ)≤2*(N/(1+t)) := by
      rw [←mul_div_assoc,le_div_iff₀ den]; nlinarith only [mul_le_mul_of_nonneg_left one np.le]
    linarith [div_nonneg np.le den.le]
  have tp : 0<t := by linarith
  rw [intGram_track]
  by_cases tn : t≤(N:ℝ)
  · have bound := Salt.ExpSum.zeta_block_kusmin_prefix t tp N tn (by omega) (2*N) (by omega) le_rfl
    apply bound.trans
    have tlarge : 1+t≤2*t := by linarith
    have fac : 2*Real.pi*(2*(N:ℝ)+1)≤24*N := by nlinarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by positivity : 0≤2*(N:ℝ)+1),NN]
    have cmp : (24*(N:ℝ))/t ≤ 48*(N/(1+t)) := by rw [←mul_div_assoc,div_le_div_iff₀ tp den]; nlinarith only [mul_le_mul_of_nonneg_left tlarge np.le]
    linarith [div_le_div_of_nonneg_right fac tp.le,div_nonneg np.le den.le]
  · let d := 2*(N:ℝ)+2
    let lam := t/(2*Real.pi)/d^2
    have dd : 0<d := by dsimp [d]; positivity
    have pos : 0<lam := by dsimp [lam]; positivity
    have bound := Salt.ExpSum.zeta_block_vdC_prefix 2 (by norm_num) t N lam (2*N) tp N2 (by dsimp [lam,d]; push_cast; norm_num [div_eq_mul_inv]) (by omega) le_rfl
    norm_num at bound
    have root : Real.sqrt lam=Real.sqrt t/(Real.sqrt (2*Real.pi)*d) := by
      dsimp [lam]; rw [Real.sqrt_div (by positivity),Real.sqrt_div t0,Real.sqrt_sq dd.le,div_div]
    have pie : 1≤Real.sqrt (2*Real.pi) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [Real.pi_gt_three])
    have piu : Real.sqrt (2*Real.pi)≤3 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
    have pl := Real.sqrt_pos.mpr tp
    have dn : (N:ℝ)≤Real.sqrt (2*Real.pi)*d := by
      have := le_mul_of_one_le_left dd.le pie; dsimp [d] at *; linarith
    have du : Real.sqrt (2*Real.pi)*d≤12*t := by
      have h := mul_le_mul_of_nonneg_right piu dd.le; dsimp [d] at h; linarith
    have near : (N:ℝ)*Real.sqrt lam ≤ Real.sqrt t := by
      rw [root,←mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right dn pl.le]
    have far : (Real.sqrt lam)⁻¹≤12*Real.sqrt t := by
      rw [root,inv_div,div_le_iff₀ pl]; nlinarith only [du,Real.sq_sqrt t0]
    rw [Real.rpow_neg pos.le,←Real.sqrt_eq_rpow] at bound
    linarith [div_nonneg np.le den.le]
end MR2016
