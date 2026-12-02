import FiniteMean
noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory ArithmeticFunction
namespace Ingham

def cut (K : ℕ) (s : ℂ) := ∑ n ∈ Finset.Icc 1 K, (moebius n:ℂ)*wave n s
def block (N : ℕ) (s : ℂ) := cut (2*N) s - cut N s

theorem cut_succ (X : ℕ) : cut (X+1) = mollifier X := funext fun s => (mollifier_sum X s).symm

private theorem one_block (C : ℝ) (hC : 0 < C)
    (mean : ∀ K : ℕ, 0 < K → ∀ (c : ℕ → ℂ) (H V : ℝ), H ≤ V →
      (∫ t in H..V, ‖polynomial K c t‖^2) ≤ (V-H+C*K)*∑ n ∈ Finset.Icc 1 K, ‖c n‖^2)
    {η : ℝ} (he : 0 < η) {K : ℕ} (hk : 0 < K) (j : ℕ) {H V : ℝ} (hv : H ≤ V) :
    (∫ t in H..V, ‖block (2^j*K) ((1+η:ℝ)+t*I)‖^2) ≤
      ((V-H)/K+2*C)*((2:ℝ)^(-η))^(2*j) := by
  let N := 2^j*K
  have hN : 0 < N := Nat.mul_pos (by positivity) hk
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hKr : 0 < (K:ℝ) := by exact_mod_cast hk
  let q := (2:ℝ)^(-η)
  let c := fun n : ℕ => if N < n then (moebius n:ℂ)*wave n (1+η) else 0
  have split (t : ℝ) : block N ((1+η:ℝ)+t*I) = polynomial (2*N) c t := by
    unfold block cut polynomial
    rw [sub_eq_iff_eq_add]
    have sub : Finset.Icc 1 N ⊆ Finset.Icc 1 (2*N) := Finset.Icc_subset_Icc_right (by omega)
    rw [← Finset.sum_sdiff sub (f := fun n => (moebius n:ℂ)*wave n ((1+η:ℝ)+t*I))]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2*N)) (fun n => N<n)
      (fun n => c n * wave n (t*I))]
    have hz : ∑ n ∈ (Finset.Icc 1 (2*N)).filter (fun n => ¬ N<n), c n*wave n (t*I) = 0 :=
      Finset.sum_eq_zero fun n hn => by simp [c,(Finset.mem_filter.mp hn).2]
    rw [hz,add_zero]
    apply Finset.sum_congr
    · ext n; simp; omega
    · intro n hn
      have hlt := (Finset.mem_filter.mp hn).2
      simp [c,hlt,wave,mul_add,Complex.exp_add,mul_assoc]
  have scaling : (N:ℝ)^(-η) ≤ q^j := by
    have h2 : (2:ℝ)^j ≤ N := by
      change _ ≤ ((2^j*K:ℕ):ℝ)
      exact_mod_cast Nat.le_mul_of_pos_right (2^j) hk
    apply (Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith : -η ≤ 0)).trans_eq
    rw [← Real.rpow_natCast_mul (by norm_num),← Real.rpow_mul_natCast (by norm_num)]
    congr 1; ring
  have cn (n : ℕ) : ‖c n‖ ≤ q^j/N := by
    by_cases h : N<n
    · rw [show c n = (moebius n:ℂ)*wave n (1+η) by simp [c,h],norm_mul]
      have hμ : ‖(moebius n:ℂ)‖ ≤ 1 := by rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
      apply (mul_le_of_le_one_left (norm_nonneg _) hμ).trans
      rw [wave_norm (by omega)]
      have hre : (1+(η:ℂ)).re = 1+η := by simp
      rw [hre]
      apply (Real.rpow_le_rpow_of_nonpos hNr (by exact_mod_cast h.le) (by linarith : -(1+η) ≤ 0)).trans
      rw [show -(1+η) = -η+(-1) by ring,Real.rpow_add hNr,Real.rpow_neg_one,← div_eq_mul_inv]
      gcongr
    · simp [c,h]; positivity
  have csum : (∑ n ∈ Finset.Icc 1 (2*N), ‖c n‖^2) ≤ (N:ℝ)*(q^j/N)^2 := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun n => N<n) (fun n => ‖c n‖^2)]
    have hz : ∑ n ∈ (Finset.Icc 1 (2*N)).filter (fun n => ¬ N<n), ‖c n‖^2 = 0 :=
      Finset.sum_eq_zero fun n hn => by simp [c,(Finset.mem_filter.mp hn).2]
    have hs : (Finset.Icc 1 (2*N)).filter (fun n => N<n) = Finset.Ioc N (2*N) := by ext n; simp; omega
    rw [hz,add_zero,hs]
    convert Finset.sum_le_sum (s := Finset.Ioc N (2*N)) (fun n _ => pow_le_pow_left₀ (norm_nonneg _) (cn n) 2) using 1
    simp [Nat.card_Ioc,show 2*N-N=N by omega]
  change (∫ t in H..V, ‖block N _‖^2) ≤ _
  simp_rw [split]
  apply (mean (2*N) (by omega) c H V hv).trans
  calc
    _ ≤ (V-H+C*(2*N:ℕ))*((N:ℝ)*(q^j/N)^2) := mul_le_mul_of_nonneg_left csum (by positivity [sub_nonneg.mpr hv])
    _ = ((V-H)/N+2*C)*q^(2*j) := by push_cast; rw [mul_comm 2 j,pow_mul]; field_simp
    _ ≤ _ := by
      have hNK : K ≤ N := Nat.le_mul_of_pos_left K (by positivity)
      exact mul_le_mul_of_nonneg_right (add_le_add_left (div_le_div_of_nonneg_left (sub_nonneg.mpr hv) hKr (by exact_mod_cast hNK)) _) (by dsimp [q]; positivity)

private theorem block_cont (N : ℕ) (σ : ℝ) : Continuous (fun t : ℝ => block N ((σ:ℂ)+t*I)) := by
  unfold block cut wave
  fun_prop

theorem finite_tail_mean : ∃ C : ℝ, 0 < C ∧ ∀ (K J : ℕ), 0 < K → ∀ (η H V : ℝ), 0 < η → H ≤ V →
    (∫ t in H..V, ‖cut (2^J*K) ((1+η:ℝ)+t*I) - cut K ((1+η:ℝ)+t*I)‖^2) ≤
      ((V-H)/K+C)/(1-(2:ℝ)^(-η))^2 := by
  obtain ⟨C,hC,mean⟩ := polynomial_mean
  refine ⟨2*C,by positivity,?_⟩
  intro K J hk η H V he hv
  let q := (2:ℝ)^(-η)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let S := Finset.range J
  let E := (V-H)/K + 2*C
  have hE : 0 ≤ E := by dsimp [E]; positivity [sub_nonneg.mpr hv]
  let B := fun j (t : ℝ) => block (2^j*K) ((1+η:ℝ)+t*I)
  have hB (j : ℕ) : Continuous (B j) := block_cont _ _
  have numer (t : ℝ) : cut (2^J*K) ((1+η:ℝ)+t*I) - cut K ((1+η:ℝ)+t*I) = ∑ j ∈ S, B j t := by
    dsimp [S,B,block]
    induction J with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ← ih, pow_succ,show 2^j*2*K=2*(2^j*K) by ring]
      abel
  have W : ∑ j ∈ S, q^j ≤ (1-q)⁻¹ := by
    exact ((hasSum_geometric_of_lt_one hq.le hq1).summable.sum_le_tsum S (by intros; positivity)).trans_eq
      (hasSum_geometric_of_lt_one hq.le hq1).tsum_eq
  have point (t : ℝ) : ‖∑ j ∈ S, B j t‖^2 ≤ (1-q)⁻¹*∑ j ∈ S, (q^j)⁻¹*‖B j t‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    apply (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (f := fun j => q^j)
      (g := fun j => (q^j)⁻¹ * ‖B j t‖^2) (by intros; positivity) (by intros; positivity) ?_).trans
    · gcongr
    · intro i _; field_simp; rfl
  have iB (j : ℕ) : IntervalIntegrable (fun t => ‖B j t‖ ^ 2) volume H V :=
    ((hB j).norm.pow 2).intervalIntegrable _ _
  simp_rw [numer]
  calc
    _ ≤ ∫ t in H..V, (1-q)⁻¹*∑ j ∈ S, (q^j)⁻¹*‖B j t‖^2 :=
      intervalIntegral.integral_mono_on hv (by apply Continuous.intervalIntegrable; fun_prop (disch := exact hB _))
        (by apply Continuous.intervalIntegrable; fun_prop (disch := exact hB _)) (fun t _ => point t)
    _ = (1-q)⁻¹*∑ j ∈ S, (q^j)⁻¹*(∫ t in H..V, ‖B j t‖^2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun j _ => (iB j).const_mul _)]
      simp_rw [intervalIntegral.integral_const_mul]
    _ ≤ (1-q)⁻¹*∑ j ∈ S, E*q^j := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))
      apply Finset.sum_le_sum
      intro j hj
      have hh := one_block C hC mean he hk j hv
      change (∫ t in H..V, ‖B j t‖^2) ≤ E*q^(2*j) at hh
      calc
        _ ≤ (q^j)⁻¹*(E*q^(2*j)) := by gcongr
        _ = _ := by rw [mul_comm 2 j,pow_mul]; field_simp
    _ ≤ (1-q)⁻¹*(E*(1-q)⁻¹) := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by change _ = E/(1-q)^2; rw [div_eq_mul_inv, ← inv_pow]; ring

#print axioms one_block
#print axioms block_cont
end Ingham
