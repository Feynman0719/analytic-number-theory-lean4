import MR4IntegerKernel
import MR4Spacing

noncomputable section
set_option autoImplicit false
open Finset Complex MeasureTheory
open scoped ComplexConjugate
namespace MR2016

private def integerBand (N : ℕ) := insert N (insert (2*N+1) (Finset.Ioc N (2*N)))

private lemma gram_band (N : ℕ) (N2 : 2≤N) (u : ℝ) :
    ‖∑ n ∈ integerBand N, phase u n‖≤2310*((N:ℝ)/(1+|u|)+(1+Real.sqrt |u|)) := by
  have n1 : N∉insert (2*N+1) (Finset.Ioc N (2*N)) := by simp; omega
  have n2 : 2*N+1∉Finset.Ioc N (2*N) := by simp
  rw [integerBand,Finset.sum_insert n1,Finset.sum_insert n2]
  apply (norm_add_le ..).trans; apply (add_le_add le_rfl (norm_add_le ..)).trans
  rw [norm_phase,norm_phase]
  change 1+(1+‖intGram N u‖)≤_
  linarith [integer_gram_kernel N N2 u,Real.sqrt_nonneg |u|,show 0≤(N:ℝ)/(1+|u|) by positivity]

private lemma integer_schur (S : Finset ℝ) (c : ℝ → ℂ) (K : ℝ → ℝ → ℝ) (R : ℝ)
    (pos : ∀ t v, 0 ≤ K t v) (sym : ∀ t v, K t v = K v t)
    (row : ∀ t ∈ S, ∑ v ∈ S, K t v ≤ R) :
    ∑ t ∈ S, ∑ v ∈ S, ‖c t‖*‖c v‖*K t v ≤ (∑ t ∈ S, ‖c t‖^2)*R := by
  let A := ∑ t ∈ S, ∑ v ∈ S, ‖c t‖^2*K t v
  have e : (∑ t ∈ S, ∑ v ∈ S, ‖c v‖^2*K t v) = A := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ =>
      congrArg (‖c v‖^2 * ·) (sym t v)
  have bound : A ≤ (∑ t ∈ S, ‖c t‖^2)*R := by
    simp only [A,←Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (row t ht) (sq_nonneg _)
  have h : (∑ t ∈ S, ∑ v ∈ S, (2:ℝ)*(‖c t‖*‖c v‖*K t v)) ≤
      ∑ t ∈ S, ∑ v ∈ S, (‖c t‖^2*K t v+‖c v‖^2*K t v) :=
    Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun v _ => by
      nlinarith [mul_nonneg (sq_nonneg (‖c t‖-‖c v‖)) (pos t v)]
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,e] at h
  have idA : (∑ t ∈ S, ‖c t‖^2 * ∑ v ∈ S, K t v) = A := by simp only [A,Finset.mul_sum]
  rw [idA] at h
  linarith


private lemma band_dual (N : ℕ) (N2 : 2≤N) (T : ℝ) (tp : 0≤T) (S : Finset ℝ)
    (diam : ∀ t ∈ S, ∀ v ∈ S, |t-v|≤T) (sep : ∀ t ∈ S, ∀ v ∈ S, t≠v → 1≤|t-v|) (c : ℝ → ℂ) :
    (∑ n ∈ integerBand N, ‖dual S c n‖^2) ≤ (∑ t ∈ S, ‖c t‖^2)*
      (2310*((N:ℝ)*(2*(1+Real.log (1+T)))+(S.card:ℝ)*(1+Real.sqrt T))) := by
  let B := integerBand N
  let K := fun t v : ℝ => 2310*((N:ℝ)/(1+|t-v|)+(1+Real.sqrt T))
  let R := 2310*((N:ℝ)*(2*(1+Real.log (1+T)))+(S.card:ℝ)*(1+Real.sqrt T))
  have row (t : ℝ) (ht : t∈S) : (∑ v ∈ S, K t v)≤R := by
    have s := separated_harmonic_row S t T tp (diam t ht) sep
    dsimp [K,R]
    simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,show ∀ v : ℝ, (N:ℝ)/(1+|t-v|)=(N:ℝ)*(1/(1+|t-v|)) by intro; ring,←Finset.mul_sum]
    gcongr; ring_nf; exact le_rfl
  have sch := integer_schur S c K R (fun t v => by dsimp [K]; positivity) (fun t v => by dsimp [K]; rw [abs_sub_comm]) row
  apply le_trans _ sch
  have expand (n : ℕ) : ((‖dual S c n‖^2:ℝ):ℂ) =
      ∑ t ∈ S, ∑ v ∈ S, (c t*conj (c v))*phase (t-v) n := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
    simp only [dual,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun v _ => by rw [←phase_mul_conj]; ring
  have eqn : ((∑ n ∈ B, ‖dual S c n‖^2 : ℝ):ℂ) =
      ∑ t ∈ S, ∑ v ∈ S, (c t*conj (c v))*(∑ n ∈ B, phase (t-v) n) := by
    rw [Complex.ofReal_sum]; simp_rw [expand]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t _
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
  have nn : 0≤∑ n ∈ B, ‖dual S c n‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [show (∑ n ∈ integerBand N, ‖dual S c n‖^2)=‖((∑ n ∈ B, ‖dual S c n‖^2:ℝ):ℂ)‖ by rw [Complex.norm_real,Real.norm_of_nonneg nn],eqn]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun t ht => (norm_sum_le ..).trans (Finset.sum_le_sum fun v hv => ?_)
  rw [norm_mul,norm_mul,Complex.norm_conj]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (gram_band N N2 _).trans
  dsimp [K]; gcongr; exact diam t ht v hv

/-- The well-spaced integer-polynomial estimate used in the small-value class of §8.3.
The bound is uniform for arbitrary bounded coefficients on the real dyadic interval. -/
theorem dyadic_spaced_mean (x T : ℝ) (x3 : 3≤x) (tp : 0≤T) (S : Finset ℝ)
    (diam : ∀ t ∈ S, ∀ v ∈ S, |t-v|≤T) (sep : ∀ t ∈ S, ∀ v ∈ S, t≠v → 1≤|t-v|)
    (a : ℕ → ℂ) (ha : ∀ n ∈ dyadicNaturals x, ‖a n‖≤1) :
    (∑ t ∈ S, ‖dirBlock (dyadicNaturals x) a t‖^2) ≤
      9240*((1+Real.log (1+T))+(S.card:ℝ)*(1+Real.sqrt T)/x) := by
  classical
  let N := ⌊x⌋₊
  let P := dyadicNaturals x
  let F := dirBlock P a
  let V := ∑ t ∈ S, ‖F t‖^2
  let c := fun t => F t
  have xp : 0<x := by linarith
  have NN : 2≤N := Nat.le_floor (by linarith : (2:ℝ)≤x)
  have sub : P ⊆ integerBand N := by
    intro n hn
    obtain ⟨l,u⟩ := (mem_dyadic x xp.le n).mp hn
    have nn := Nat.floor_le xp.le
    have lt := Nat.lt_floor_add_one x
    have n1 : N≤n := by exact_mod_cast (nn.trans l)
    have n2 : n≤2*N+1 := by
      have : (n:ℝ)<((2*N+2:ℕ):ℝ) := by dsimp [N]; push_cast; linarith
      exact Nat.le_of_lt_succ (by exact_mod_cast this)
    simp only [integerBand,Finset.mem_insert,Finset.mem_Ioc]; omega
  have zpos {n : ℕ} (hn : n∈P) := Nat.cast_pos.mp (xp.trans_le ((mem_dyadic x xp.le n).mp hn).1)
  let z := fun n : ℕ => a n/(n:ℂ)
  have mempoly (t : ℝ) : conj (F t)=∑ n ∈ P, conj (z n)*phase t n := by
    simp only [F,dirBlock,map_sum]; refine Finset.sum_congr rfl fun n hn => ?_
    have nz : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (zpos hn).ne'
    rw [Complex.cpow_add _ _ nz,Complex.cpow_one,Complex.cpow_def_of_ne_zero nz,←Complex.natCast_log]
    simp only [z,phase,div_eq_mul_inv,mul_inv_rev,map_mul,map_inv₀,←Complex.exp_conj,map_neg,Complex.conj_ofReal,Complex.conj_I,←Complex.exp_neg]
    ring_nf
  have eqn : (V:ℂ)=∑ n ∈ P, conj (z n)*dual S c n := by
    calc
      _ = ∑ t ∈ S, F t*conj (F t) := by simp only [V,Complex.ofReal_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq]
      _ = _ := by
        simp_rw [mempoly,Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro n _; unfold dual; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by dsimp [c]; ring
  have mass : ∑ n ∈ P, ‖z n‖^2≤2/x := by
    have tail := block_divisor_tail ∅ (by simp) P x xp (fun n h => ((mem_dyadic _ xp.le n).mp h).1)
    simp only [blockDivisors,Finset.filter_empty,Finset.card_empty,pow_zero,Finset.prod_empty,mul_one] at tail
    apply le_trans _ tail; refine Finset.sum_le_sum fun n hn => ?_
    rw [show ‖z n‖=‖a n‖/(n:ℝ) by simp [z],div_pow]; gcongr; simpa using pow_le_pow_left₀ (norm_nonneg _) (ha n hn) 2
  have nonneg : 0≤V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have CS := Finset.sum_mul_sq_le_sq_mul_sq P (fun n => ‖z n‖) (fun n => ‖dual S c n‖)
  have normed : V ≤ ∑ n ∈ P, ‖z n‖*‖dual S c n‖ := by
    simpa only [←eqn,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg nonneg] using norm_sum_le P (fun n => conj (z n)*dual S c n)
  let R := 2310*((N:ℝ)*(2*(1+Real.log (1+T)))+(S.card:ℝ)*(1+Real.sqrt T))
  have H := band_dual N NN T tp S diam sep c
  have lg := Real.log_nonneg (by linarith : 1≤1+T)
  have rp : 0≤R := by dsimp [R]; positivity
  have D : (∑ n ∈ P, ‖dual S c n‖^2) ≤ V*R :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans H
  have v2 := (pow_le_pow_left₀ nonneg normed 2).trans (CS.trans (mul_le_mul mass D (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
  have upper : V≤(2/x)*R := by
    by_cases zero : V=0
    · rw [zero]; positivity
    · by_contra! bad; nlinarith only [v2,mul_pos (lt_of_le_of_ne nonneg (Ne.symm zero)) (sub_pos.mpr bad)]
  apply upper.trans; dsimp [R]; field_simp; nlinarith only [mul_le_mul_of_nonneg_right (Nat.floor_le xp.le) (by linarith : 0≤1+Real.log (1+T)),mul_nonneg (Nat.cast_nonneg S.card (α := ℝ)) (by positivity : 0≤1+Real.sqrt T)]
end MR2016
