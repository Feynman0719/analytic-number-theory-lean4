import Sieve
import RightMean
noncomputable section
set_option autoImplicit false
open Finset ArithmeticFunction Filter MeasureTheory
open scoped Topology ArithmeticFunction.Moebius LSeries.notation
namespace Ingham

def divisorSum (K n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 K, if d∣n then (moebius d:ℝ) else 0

def lambdaK (K n : ℕ) : ℝ := if K < n then divisorSum K n else 0

private theorem mult_hasSum {d : ℕ} (hd : 0<d) {u : ℝ} (hu : 1<u) :
    HasSum (fun n : ℕ => if d∣n then (n:ℝ)^(-u) else 0)
      ((d:ℝ)^(-u)*(∑' n : ℕ, (n:ℝ)^(-u))) := by
  let g := fun n : ℕ => d*n
  have inj : Function.Injective g := fun _ _ h => Nat.mul_left_cancel hd h
  apply (inj.hasSum_iff ?_).mp
  · apply HasSum.congr_fun ((Real.summable_nat_rpow.mpr (by linarith : -u < -1)).hasSum.mul_left ((d:ℝ)^(-u)))
    intro n
    simp [g,Real.mul_rpow]
  · intro n hn
    have notdvd : ¬d∣n := fun ⟨k,h⟩ => hn ⟨k,h.symm⟩
    simp [notdvd]

theorem coefficient_mass (K : ℕ) {u : ℝ} (hu : 1 < u) (S : Finset ℕ) :
    (∑ n ∈ S, (lambdaK K n)^2*(n:ℝ)^(-u)) ≤ 4*(1+1/(u-1))*(1+Real.log K) := by
  let F := Icc 1 K
  let Z := ∑' n : ℕ, (n:ℝ)^(-u)
  let w (a b : ℕ) := (moebius a:ℝ)*(moebius b:ℝ)
  have pairs (a : ℕ) (ha : a∈F) (b : ℕ) (hb : b∈F) :
      HasSum (fun n : ℕ => w a b * (if a.lcm b ∣ n then (n:ℝ)^(-u) else 0))
        (Z * (w a b * ((a.lcm b:ℕ):ℝ)^(-u))) := by
    convert (mult_hasSum (Nat.lcm_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1) hu).mul_left (w a b) using 1
    ring
  have h := hasSum_sum (s := F) (fun a ha => hasSum_sum (s := F) (pairs a ha))
  have eq (n : ℕ) : (divisorSum K n)^2*(n:ℝ)^(-u) =
      ∑ a ∈ F, ∑ b ∈ F, w a b * (if a.lcm b ∣ n then (n:ℝ)^(-u) else 0) := by
    simp only [divisorSum,pow_two,sum_mul,mul_sum]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    simp only [Nat.lcm_dvd_iff,w]
    by_cases h₁ : a∣n <;> by_cases h₂ : b∣n <;> simp [h₁,h₂,mul_comm]
  have H : HasSum (fun n : ℕ => (divisorSum K n)^2*(n:ℝ)^(-u))
      (Z*(∑ a ∈ F, ∑ b ∈ F, w a b*((a.lcm b:ℕ):ℝ)^(-u))) := by
    simp_rw [eq,mul_sum]; exact h
  apply le_trans (sum_le_sum (g := fun n : ℕ => (divisorSum K n)^2*(n:ℝ)^(-u)) ?_) _
  · intro n _
    unfold lambdaK; split_ifs
    · rfl
    · rw [zero_pow (by decide : 2≠0),zero_mul]; positivity
  · apply (H.summable.sum_le_tsum S (by intros; positivity)).trans
    rw [H.tsum_eq]
    have Q := sieve_quadratic_bound hu.le K
    have z0 : 0≤Z := tsum_nonneg fun _ => by positivity
    calc
      _ ≤ Z*(4*(1+Real.log K)) := mul_le_mul_of_nonneg_left Q z0
      _ ≤ (1+1/(u-1))*(4*(1+Real.log K)) := mul_le_mul_of_nonneg_right (tsum_rpow_neg_le hu)
        (by rcases Nat.eq_zero_or_pos K with rfl|hk
            · norm_num
            · have := Real.log_nonneg (show (1:ℝ)≤K by exact_mod_cast hk)
              positivity)
      _ = _ := by ring

private def muCut (K d : ℕ) : ℂ := if d ∈ Icc 1 K then (moebius d:ℂ) else 0

private theorem muCut_sum (K : ℕ) (s : ℂ) : LSeriesHasSum (muCut K) s (cut K s) := by
  have hf : HasSum (LSeries.term (muCut K) s) (∑ n ∈ Icc 1 K, LSeries.term (muCut K) s n) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    by_cases h : n=0
    · simp [h]
    · simp [LSeries.term_of_ne_zero h,muCut,hn]
  change HasSum _ _
  convert hf using 1
  unfold cut
  apply sum_congr rfl
  intro n hn
  have hp := (mem_Icc.mp hn).1
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n≠0)
  simp [LSeries.term_of_ne_zero (by omega : n≠0),muCut,hn,wave,Complex.cpow_def_of_ne_zero nz,
    Complex.natCast_log,Complex.exp_neg,div_eq_mul_inv]

private theorem raw_eq {n : ℕ} (hn : 0<n) (K : ℕ) :
    (muCut K ⍟ (1:ℕ → ℂ)) n = (divisorSum K n : ℂ) := by
  rw [LSeries.convolution_def]
  change (∑ p ∈ n.divisorsAntidiagonal, muCut K p.1 * 1) = _
  rw [Nat.sum_divisorsAntidiagonal (fun x _ : ℕ => muCut K x * 1)]
  simp only [mul_one,muCut,← sum_filter,divisorSum,Complex.ofReal_sum]
  have eq : n.divisors.filter (· ∈ Icc 1 K) = (Icc 1 K).filter (· ∣ n) := by ext; simp [Nat.mem_divisors,hn.ne',and_comm]
  rw [eq]
  apply sum_congr rfl; intros; norm_cast

private theorem coeff_conv (K : ℕ) (hk : 0<K) :
    (fun n => (lambdaK K n:ℂ)) = (muCut K ⍟ (1:ℕ → ℂ)) - LSeries.delta := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [lambdaK,LSeries.delta]
  rw [Pi.sub_apply,raw_eq hn]
  by_cases h : K<n
  · have one : n≠1 := by omega
    simp [lambdaK,h,LSeries.delta,one]
  · have eq : (Icc 1 K).filter (·∣n) = n.divisors := by
      ext d; simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun hd => ⟨hd.2,hn.ne'⟩,fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd.1 hn,(Nat.le_of_dvd hn hd.1).trans (by omega)⟩,hd.1⟩⟩
    have muSum : divisorSum K n = if n=1 then 1 else 0 := by
      simp only [divisorSum,← sum_filter,eq,← Int.cast_sum,← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
    simp [lambdaK,h,muSum,LSeries.delta]; split_ifs <;> norm_num

theorem remainder_series (X : ℕ) {s : ℂ} (hs : 1<s.re) :
    LSeriesHasSum (fun n => (lambdaK (X+1) n:ℂ)) s (remainderK X s) := by
  have H := (muCut_sum (X+1) s).convolution (LSeriesHasSum_one hs)
  rw [cut_succ] at H
  have one : LSeriesHasSum LSeries.delta s 1 := by
    change HasSum (fun n => LSeries.term LSeries.delta s n) (1:ℂ)
    simp_rw [LSeries.term_delta]
    exact hasSum_ite_eq 1 1 _
  rw [coeff_conv _ (by omega)]
  unfold remainderK
  rw [mul_comm]
  exact H.sub one

#print axioms mult_hasSum
#print axioms muCut
#print axioms muCut_sum
#print axioms raw_eq
#print axioms coeff_conv
end Ingham
