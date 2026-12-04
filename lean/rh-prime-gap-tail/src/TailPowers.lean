import TailArithmetic
import Mathlib.NumberTheory.Chebyshev
open Real Finset Chebyshev
noncomputable section
namespace PrimeTail

def primeTerm (n : ℕ) : ℝ := if n.Prime then log n else 0

theorem theta_diff {u v : ℝ} (huv : u≤v) :
    theta v-theta u = ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, primeTerm n := by
  simp only [Chebyshev.theta,Finset.sum_filter]
  have he := Finset.sum_Ioc_consecutive (fun n : ℕ => primeTerm n) (Nat.zero_le ⌊u⌋₊) (Nat.floor_le_floor huv)
  unfold primeTerm at *
  linarith only [he]

theorem theta_diff_bound {u v : ℝ} (hu : 1≤u) (huv : u≤v) :
    theta v-theta u ≤ (1+v-u)*log v := by
  rw [theta_diff huv]
  calc
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, log v := by
      apply Finset.sum_le_sum
      intro n hn
      unfold primeTerm
      split
      next hp =>
        exact Real.log_le_log (by exact_mod_cast hp.pos) ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith)))
      next => exact Real.log_nonneg (hu.trans huv)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub (Nat.floor_le_floor huv)]
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (hu.trans huv))
      linarith [Nat.lt_floor_add_one u,Nat.floor_le (show 0≤v by linarith)]

theorem theta_prime_free {u v : ℝ} (hu : 0≤u) (huv : u≤v)
    (h : ∀ p : ℕ, p.Prime → u < p → (p:ℝ) ≤ v → False) : theta v=theta u := by
  apply sub_eq_zero.mp
  rw [theta_diff huv]
  apply Finset.sum_eq_zero
  intro n hn
  have h' := Finset.mem_Ioc.mp hn
  have hp : ¬n.Prime := fun hp => h n hp ((Nat.floor_lt hu).mp h'.1)
    ((Nat.cast_le.mpr h'.2).trans (Nat.floor_le (hu.trans huv)))
  simp [primeTerm,hp]

theorem harmonic_affine (K : ℕ) :
    ∑ k ∈ Finset.Icc 2 K, (1/(k:ℝ)) ≤ 5/2+(K:ℝ)/48 := by
  let s : Finset ℕ := Finset.Icc 2 K
  have hb (k : ℕ) (hk : k∈s) : 1/(k:ℝ) ≤
      1/48 + (if k≤48 then 1/(k:ℝ)-1/48 else 0) := by
    split_ifs with H
    · linarith
    · have hh : (48:ℝ)≤k := by exact_mod_cast (show 48≤k by omega)
      simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<48) hh
  have hf : ∑ k ∈ s, (if k≤48 then 1/(k:ℝ)-1/48 else 0) ≤
      ∑ k ∈ Finset.Icc (2:ℕ) 48, (1/(k:ℝ)-1/48) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1,h2⟩
    · intro k hk _
      have h' := Finset.mem_Icc.mp hk
      apply sub_nonneg.mpr
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0<k by omega)) (by exact_mod_cast h'.2)
  have hg : ∑ k ∈ Finset.Icc (2:ℕ) 48, (1/(k:ℝ)-1/48) ≤ 5/2 := by
    have hr : ∑ k ∈ Finset.Icc (2:ℕ) 48, (1/(k:ℚ)-1/48) ≤ 5/2 := by decide +kernel
    have hh := (Rat.cast_le (K := ℝ)).mpr hr
    push_cast at hh
    exact hh
  have hh := Finset.sum_le_sum hb
  rw [Finset.sum_add_distrib] at hh
  have hcard : s.card ≤ K := by simp [s,Nat.card_Icc]
  have hc : (s.card:ℝ) ≤ K := by exact_mod_cast hcard
  simp only [Finset.sum_const,nsmul_eq_mul] at hh
  linarith

theorem powers_free {y δ Z : ℝ} (hy : 2≤y) (hd : 0≤δ) (hZ : (1+δ)*y≤Z)
    (free : ∀ p : ℕ, p.Prime → y<p → (p:ℝ)≤(1+δ)*y → False) :
    psi ((1+δ)*y)-psi y ≤
      (1+δ*sqrt y)*log Z*(5/2 + (log Z/log 2)/48) := by
  let v := (1+δ)*y
  let K := ⌊log Z/log 2⌋₊
  have hy1 : 1≤y := by linarith
  have hv : y ≤ v := by dsimp [v]; nlinarith [mul_nonneg hd (by linarith : 0≤y)]
  have hz : 1≤Z := hy1.trans (hv.trans hZ)
  have hK {t : ℝ} (ht : 1≤t) (hz' : t≤Z) : ⌊log t/log 2⌋₊ ≤ K :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (log_le_log (by linarith) hz') (by positivity))
  rw [psi_eq_theta_add_sum_theta' (hy.trans hv) (hK (hy1.trans hv) hZ),
    psi_eq_theta_add_sum_theta' hy (hK hy1 (hv.trans hZ)), theta_prime_free (by linarith) hv free]
  rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  have hn : 0≤(1+δ*sqrt y)*log Z := mul_nonneg (by positivity) (log_nonneg hz)
  calc
    _ ≤ ∑ k ∈ Finset.Icc 2 K, ((1+δ*sqrt y)*log Z)*(1/(k:ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk2 := (Finset.mem_Icc.mp hk).1
      have hk' : (2:ℝ)≤k := by exact_mod_cast hk2
      let q : ℝ := 1/k
      have hq : 0≤q := by dsimp [q]; positivity
      have hq2 : q≤1/2 := one_div_le_one_div_of_le (by norm_num) hk'
      have hu := Real.one_le_rpow hy1 hq
      have huv := Real.rpow_le_rpow (by linarith : 0≤y) hv hq
      apply (theta_diff_bound hu huv).trans
      have hlen : v^q-y^q ≤ δ*sqrt y := by
        have he : v^q = (1+δ)^q * y^q := Real.mul_rpow (by positivity) (by linarith)
        have hδ := Real.rpow_le_rpow_of_exponent_le (show 1≤1+δ by linarith) (show q≤1 by linarith)
        have hyt : y^q ≤ sqrt y := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le hy1 hq2
        rw [Real.rpow_one] at hδ
        rw [he]
        nlinarith [mul_nonneg (sub_nonneg.mpr hδ) (rpow_nonneg (by linarith : 0≤y) q),
          mul_nonneg hd (sub_nonneg.mpr hyt)]
      have hlog : log (v^q) ≤ log Z*q := by
        rw [Real.log_rpow (by linarith : 0<v)]
        rw [mul_comm q]
        exact mul_le_mul_of_nonneg_right (log_le_log (by linarith : 0<v) hZ) hq
      apply (mul_le_mul (by linarith : 1+v^q-y^q ≤ 1+δ*sqrt y) hlog
        (log_nonneg (hu.trans huv)) (by positivity)).trans_eq
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hn
      exact (harmonic_affine K).trans (by
        have hf : (K:ℝ) ≤ log Z/log 2 := Nat.floor_le (div_nonneg (log_nonneg hz) (by positivity))
        linarith)
end PrimeTail
