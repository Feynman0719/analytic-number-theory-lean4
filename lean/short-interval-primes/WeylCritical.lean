import WeylWindow
import ZetaTruncation
import UniformGrowthDensity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Real Finset Salt.ExpSum Filter
open scoped Topology ComplexConjugate
namespace ShortPrimes

private theorem critical_truncation {t : ℝ} (ht : 2≤t) (N : ℕ)
    (lo : t^2/2 ≤ N) (hi : (N:ℝ)≤t^2) :
    let s := Fourth.line (1/2) t
    ‖riemannZeta s‖ ≤ ‖∑ n ∈ Icc 1 N, (n:ℂ)^(-s)‖+9 := by
  let s := Fourth.line (1/2) t
  have tp : 0<t := by linarith
  have np : (0:ℝ)<N := by nlinarith [sq_nonneg (t-2)]
  have hN : 1≤N := by exact_mod_cast np
  have rt := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
  have lb : t/2 ≤ Real.sqrt N := by nlinarith [Real.sqrt_nonneg (N:ℝ),sq_nonneg t]
  have ub : Real.sqrt N ≤ t := by nlinarith [Real.sqrt_nonneg (N:ℝ)]
  have hs : ‖s‖≤t+1 := (Complex.norm_le_abs_re_add_abs_im s).trans (by
    change |(1/2:ℝ)|+|t|≤_;rw [abs_of_pos tp];norm_num;linarith)
  let P := ∑ n ∈ Icc 1 N, (n:ℂ)^(-s)
  let Q := (N:ℂ)^(1-s)/(s-1)
  have z := norm_zeta_sub_approx_le (s:=s) (by norm_num [s,Fourth.line]) tp hN
  have qs : ‖Q‖≤1 := by
    have nd : t≤‖s-1‖ := by simpa [s,Fourth.line,abs_of_pos tp] using Complex.abs_im_le_norm (s-1)
    dsimp only [Q]
    rw [norm_div,div_le_one (tp.trans_le nd),show (N:ℂ)=((N:ℝ):ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos np,Complex.sub_re,Complex.one_re]
    change (N:ℝ)^(1-1/2:ℝ)≤_
    rw [show (1-1/2:ℝ)=1/2 by norm_num,← Real.sqrt_eq_rpow]
    exact ub.trans nd
  have eb : ‖riemannZeta s-P-Q‖≤8 := by
    apply z.trans
    change ‖s‖*(N:ℝ)^(-(1/2):ℝ)/(1/2) ≤ 8
    rw [Real.rpow_neg np.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv,div_le_iff₀ (by norm_num)]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr np)];linarith
  have tri : ‖riemannZeta s‖ ≤ ‖riemannZeta s-P-Q‖+‖P‖+‖Q‖ := by
    calc
      _ = ‖(riemannZeta s-P-Q)+P+Q‖ := by congr 1;abel
      _ ≤ _ := (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
  change ‖riemannZeta s‖ ≤ ‖P‖+9
  linarith only [tri,qs,eb]

/-- Weyl's one-sixth estimate with one logarithm, for the actual zeta function. -/
theorem weyl_log_bound {t : ℝ} (ht : 2≤t) :
    ‖riemannZeta (Fourth.line (1/2) t)‖ ≤ 400000*t^(1/6:ℝ)*(1+Real.log t) := by
  have tp : 0<t := by linarith
  obtain ⟨J,jlo,jhi⟩ := exists_nat_pow_near (show 1≤t^2/4 by nlinarith [sq_nonneg (t-2)]) (by norm_num : (1:ℝ)<2)
  rw [pow_succ (2:ℝ) J] at jhi
  let N := 2^J*4
  have cN : (N:ℝ)=(2:ℝ)^J*4 := by dsimp [N];norm_cast
  have lo : t^2/2 ≤ (N:ℝ) := by rw [cN];linarith
  have hi : (N:ℝ)≤t^2 := by rw [cN];linarith
  let s := Fourth.line (1/2) t
  let g := fun n : ℕ => (n:ℂ)^(-s)
  have head : ‖∑ n ∈ Ioc 0 4, g n‖ ≤ 4 := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _n ∈ Ioc (0:ℕ) 4, (1:ℝ) := by
        apply Finset.sum_le_sum;intro n hn
        have hn1 := (Finset.mem_Ioc.mp hn).1
        have nr : (0:ℝ)<n := by exact_mod_cast hn1
        dsimp [g];rw [show (n:ℂ)=((n:ℝ):ℂ) by simp,Complex.norm_cpow_eq_rpow_re_of_pos nr]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num [s,Fourth.line])
      _ = _ := by norm_num
  have slice (j : ℕ) (hj : j ∈ range J) :
      ‖∑ n ∈ Ioc (2^j*4) (2^(j+1)*4), g n‖ ≤ (2*144*256)*t^(1/6:ℝ) := by
    let M := 2^j*4
    have m3 : 3≤M := by dsimp [M];have := Nat.one_le_two_pow (n:=j);omega
    have mN : M≤N := Nat.mul_le_mul_right 4 (Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp hj).le)
    have W := critical_dyadic_block t ht M m3 ((show (M:ℝ)≤N by exact_mod_cast mN).trans hi)
    have htop : 2^(j+1)*4=2*M := by dsimp [M];ring
    simpa only [htop,g,s,Fourth.line_eq,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using W
  have ladder := (norm_sum_le ..).trans (Finset.sum_le_sum slice)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← dyadic_sum_split_gen] at ladder
  have n4 : 4≤N := by dsimp [N];have := Nat.one_le_two_pow (n:=J); omega
  have split := Finset.sum_Ioc_consecutive g (show 0≤4 by decide) n4
  have sumB := (norm_add_le (∑ n ∈ Ioc 0 4, g n) _).trans (add_le_add head ladder)
  rw [split] at sumB
  have Ieq : Icc 1 N=Ioc 0 N := by ext; simp only [mem_Icc,mem_Ioc];omega
  have approx := critical_truncation ht N lo hi
  change ‖riemannZeta s‖ ≤ ‖∑ n ∈ Icc 1 N,g n‖+9 at approx
  rw [Ieq] at approx
  have jl : (J:ℝ)*Real.log 2 ≤ 2*Real.log t := by
    have lg := Real.log_le_log (by positivity : 0<(2:ℝ)^J) (jlo.trans (by nlinarith [sq_nonneg t] : t^2/4≤t^2))
    simpa only [Real.log_pow,Nat.cast_ofNat] using lg
  have jlim : (J:ℝ)≤4*Real.log t := by
    nlinarith only [jl,mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) (show 0 ≤ Real.log 2-1/2 by linarith [Real.log_two_gt_d9])]
  have pow1 := Real.one_le_rpow (by linarith : 1≤t) (by norm_num : (0:ℝ)≤1/6)
  have main := mul_le_mul_of_nonneg_right jlim (Real.rpow_nonneg tp.le (1/6:ℝ))
  have cross := mul_nonneg (Real.log_nonneg (by linarith : 1≤t)) (Real.rpow_nonneg tp.le (1/6:ℝ))
  linarith only [approx,sumB,pow1,main,cross]
end ShortPrimes
