import MobiusCancel
import ZetaMajor
noncomputable section
set_option autoImplicit false
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace Ingham

private def pw (u : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n=0 then 0 else (n:ℝ)^u,by simp⟩

private theorem pw_value (u : ℝ) {n : ℕ} (hn : n ≠ 0) : pw u n = (n:ℝ)^u := by simp [pw,hn]

private theorem pw_mult (u : ℝ) : (pw u).IsMultiplicative := by
  refine ⟨by simp [pw],?_⟩
  intro a b _
  rcases eq_or_ne a 0 with rfl|ha
  · simp
  rcases eq_or_ne b 0 with rfl|hb
  · simp
  simp [pw,ha,hb,Real.mul_rpow]

private def jordan (u : ℝ) := pw u * (μ : ArithmeticFunction ℝ)

private theorem jordan_sum (u : ℝ) {n : ℕ} (hn : 0<n) :
    ∑ d ∈ n.divisors, jordan u d = (n:ℝ)^u := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply]
  simp [jordan,mul_assoc,pw_value _ hn.ne']

private theorem jordan_bounds {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : 0<n) :
    0 ≤ jordan u n ∧ jordan u n ≤ (n:ℝ)^u := by
  have eq : jordan u n = (n:ℝ)^u * ∏ p ∈ n.primeFactors, (1 - pw (-u) p) := by
    rw [(pw_mult (-u)).prodPrimeFactors_one_sub _ hn.ne',mul_sum,jordan,ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (fun x y : ℕ => pw u x * (μ : ArithmeticFunction ℝ) y)]
    apply sum_congr rfl
    intro d hd
    have dn := Nat.dvd_of_mem_divisors hd
    have dp := Nat.pos_of_mem_divisors hd
    have qp := Nat.div_pos (Nat.le_of_dvd hn dn) dp
    rw [pw_value _ qp.ne',pw_value _ dp.ne',Nat.cast_div dn (by exact_mod_cast dp.ne' : (d:ℝ)≠0),
      Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),Real.rpow_neg (Nat.cast_nonneg _)]
    simp only [intCoe_apply]; ring
  have pos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 ≤ pw (-u) p ∧ pw (-u) p ≤ 1 := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    rw [pw_value _ hp'.ne_zero]
    exact ⟨by positivity,Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp'.one_le) (by linarith)⟩
  rw [eq]
  constructor
  · exact mul_nonneg (by positivity) (prod_nonneg fun p hp => sub_nonneg.mpr (pos p hp).2)
  · apply mul_le_of_le_one_right (by positivity)
    calc
      _ ≤ ∏ _p ∈ n.primeFactors, (1:ℝ) := Finset.prod_le_prod₀ (fun p hp => sub_nonneg.mpr (pos p hp).2) (fun p hp => by linarith [(pos p hp).1])
      _ = 1 := by simp

private def weight (u : ℝ) (d : ℕ) := (moebius d:ℝ)*(d:ℝ)^(-u)

private theorem multiple_inner {u : ℝ} (hu : 1 ≤ u) (K g : ℕ) (hg : 0<g) :
    |∑ d ∈ Icc 1 K, if g ∣ d then weight u d else 0| ≤ 2*(g:ℝ)^(-u) := by
  have eq : ∑ d ∈ Icc 1 K, (if g ∣ d then weight u d else 0) =
      ∑ b ∈ Icc 1 (K/g), weight u (g*b) := by
    rw [← sum_filter]
    symm
    apply sum_nbij' (fun b => g*b) (fun d => d/g)
    · intro b hb
      obtain ⟨h1,h2⟩ := mem_Icc.mp hb
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hg h1,by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg).mp h2⟩,dvd_mul_right g b⟩
    · intro d hd
      obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hd).1
      have dv := (mem_filter.mp hd).2
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 dv) hg,Nat.div_le_div_right h2⟩
    · intro b _; simp [Nat.mul_div_right _ hg]
    · intro d hd; exact Nat.mul_div_cancel' (mem_filter.mp hd).2
    · intros; rfl
  have fac (b : ℕ) : weight u (g*b) = (moebius g : ℝ)*(g:ℝ)^(-u) *
      ((if g.Coprime b then (moebius b : ℝ) else 0)*(b:ℝ)^(-u)) := by
    simp only [weight]
    rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    split_ifs with cop
    · rw [isMultiplicative_moebius.map_mul_of_coprime cop,Int.cast_mul]; ring
    · simp [moebius_eq_zero_of_not_squarefree (fun h => cop (Nat.squarefree_mul_iff.mp h).1)]
  simp_rw [eq,fac,← mul_sum,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hb := coprime_moebius_weight g (K/g) hu
  have hm : |(moebius g : ℝ)| ≤ 1 := by rw [← Int.cast_abs]; exact_mod_cast abs_moebius_le_one
  calc
    _ ≤ (1*(g:ℝ)^(-u))*2 := mul_le_mul (mul_le_mul_of_nonneg_right hm (by positivity)) hb (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem lcm_kernel {u : ℝ} {a b : ℕ} (ha : 0<a) (_hb : 0<b) :
    ((a.lcm b : ℕ):ℝ)^(-u) = (a:ℝ)^(-u)*(b:ℝ)^(-u)*((a.gcd b:ℕ):ℝ)^u := by
  have hg : 0 < ((a.gcd b:ℕ):ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  have h := congrArg (fun x : ℝ => x^(-u))
    (show ((a.gcd b:ℕ):ℝ)*((a.lcm b:ℕ):ℝ) = (a:ℝ)*b by exact_mod_cast Nat.gcd_mul_lcm a b)
  simp only [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at h
  rw [Real.rpow_neg hg.le] at h
  field_simp at h
  linarith

theorem sieve_quadratic_bound {u : ℝ} (hu : 1 ≤ u) (K : ℕ) :
    (∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, (moebius a : ℝ)*(moebius b:ℝ)*((a.lcm b:ℕ):ℝ)^(-u)) ≤
      4*(1+Real.log K) := by
  let S := Icc 1 K
  let v := weight u
  have extend {a b : ℕ} (ha : a∈S) (hb : b∈S) :
      ((a.gcd b:ℕ):ℝ)^u = ∑ d ∈ S, if d∣a ∧ d∣b then jordan u d else 0 := by
    rw [← sum_filter]
    have haa := mem_Icc.mp ha
    have hg := Nat.gcd_pos_of_pos_left b haa.1
    have hset : S.filter (fun d => d∣a ∧ d∣b) = (a.gcd b).divisors := by
      ext d; simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
      constructor
      · exact fun h => ⟨h.2,hg.ne'⟩
      · exact fun h => ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1.1 haa.1,(Nat.le_of_dvd haa.1 h.1.1).trans haa.2⟩,h.1⟩
    rw [hset,jordan_sum _ hg]
  have expand {a b : ℕ} (ha : a∈S) (hb : b∈S) :
      (moebius a : ℝ)*(moebius b:ℝ)*((a.lcm b:ℕ):ℝ)^(-u) =
        ∑ d ∈ S, jordan u d * (if d∣a then v a else 0) * (if d∣b then v b else 0) := by
    rw [lcm_kernel (mem_Icc.mp ha).1 (mem_Icc.mp hb).1,extend ha hb]
    simp_rw [mul_sum]
    apply sum_congr rfl; intro d _
    dsimp [v,weight]
    by_cases h₁ : d ∣ a
    · by_cases h₂ : d ∣ b
      · simp [h₁,h₂]; ring
      · simp [h₂]
    · simp [h₁]
  have eq : (∑ a ∈ S, ∑ b ∈ S, (moebius a : ℝ)*(moebius b:ℝ)*((a.lcm b:ℕ):ℝ)^(-u)) =
      ∑ d ∈ S, jordan u d * (∑ a ∈ S, if d∣a then v a else 0)^2 := by
    calc
      _ = ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, jordan u d * (if d∣a then v a else 0) * (if d∣b then v b else 0) :=
        sum_congr rfl fun _ ha => sum_congr rfl fun _ hb => expand ha hb
      _ = _ := by
        simp_rw [sum_comm (s := S) (t := S) (f := fun b d => jordan u d * _ * (if d∣b then v b else 0))]
        rw [sum_comm]
        apply sum_congr rfl; intro d _
        simp_rw [← mul_sum, ← sum_mul,← mul_sum,pow_two,mul_assoc]
  rw [show Icc 1 K = S from rfl,eq]
  calc
    _ ≤ ∑ d ∈ S, 4*(d:ℝ)⁻¹ := by
      apply sum_le_sum
      intro d hd
      have dp := (mem_Icc.mp hd).1
      have dr : 0<(d:ℝ) := by exact_mod_cast dp
      have bd := multiple_inner hu K d dp
      change |∑ a ∈ S, if d∣a then v a else 0| ≤ _ at bd
      have jb := jordan_bounds (by linarith : 0≤u) dp
      have p := mul_le_mul jb.2 (sq_le_sq' (abs_le.mp bd).1 (abs_le.mp bd).2) (sq_nonneg _) (Real.rpow_nonneg dr.le _)
      apply p.trans
      have hmono : (d:ℝ)^(-u) ≤ (d:ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast dp) (by linarith)
      rw [Real.rpow_neg dr.le] at hmono ⊢
      field_simp at hmono ⊢
      nlinarith
    _ ≤ _ := by rw [← mul_sum]; apply mul_le_mul_of_nonneg_left _ (by norm_num); simpa only [S,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log K

#print axioms pw
#print axioms pw_value
#print axioms pw_mult
#print axioms jordan
#print axioms jordan_sum
#print axioms jordan_bounds
#print axioms weight
#print axioms multiple_inner
#print axioms lcm_kernel
end Ingham
