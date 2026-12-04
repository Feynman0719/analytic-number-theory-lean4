import MR4MixedMean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
set_option autoImplicit false
open Finset Set Complex MeasureTheory
namespace MR2016

private lemma phase_dist (a b : ℝ) : ‖Complex.exp (I*(a:ℂ))-Complex.exp (I*(b:ℂ))‖≤|a-b| := by
  have eq : Complex.exp (I*(a:ℂ))-Complex.exp (I*(b:ℂ)) =
      (Complex.exp (I*((a-b:ℝ):ℂ))-1)*Complex.exp (I*(b:ℂ)) := by
    rw [sub_mul,one_mul,←Complex.exp_add]; push_cast; congr 2; ring
  rw [eq,norm_mul,Complex.norm_exp]; simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Real.exp_zero,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma prime_dir_lipschitz (Y : ℝ) (hy : 1≤Y) (P : Finset ℕ) (c : ℕ → ℂ)
    (hp : ∀ p ∈ P, p.Prime ∧ Y≤(p:ℝ) ∧ (p:ℝ)≤2*Y) (hc : ∀ p ∈ P, ‖c p‖≤1) (t v : ℝ) :
    ‖dirBlock P c t-dirBlock P c v‖ ≤ 2*Real.log (2*Y)*|t-v| := by
  have yp : 0<Y := by linarith
  have sub : P ⊆ Finset.Ioc 0 ⌊2*Y⌋₊ := fun p h => Finset.mem_Ioc.mpr ⟨(hp p h).1.pos,Nat.le_floor (hp p h).2.2⟩
  have card : (P.card:ℝ) ≤ 2*Y :=
    (by exact_mod_cast ((Finset.card_le_card sub).trans_eq (by simp) : P.card≤⌊2*Y⌋₊) : (P.card:ℝ)≤(⌊2*Y⌋₊:ℝ)).trans (Nat.floor_le (by linarith))
  have lg := Real.log_nonneg (show 1≤2*Y by linarith)
  unfold dirBlock; rw [←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _p ∈ P, (1/Y)*(Real.log (2*Y)*|t-v|) := by
      refine Finset.sum_le_sum fun p h => ?_
      have pp : 0<(p:ℝ) := Nat.cast_pos.mpr (hp p h).1.pos
      have pn : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr (hp p h).1.ne_zero
      have ln := Real.log_nonneg (hy.trans (hp p h).2.1)
      have term (s : ℝ) : c p/(p:ℂ)^(1+(s:ℂ)*I)= c p/(p:ℂ)*Complex.exp (I*((-(s*Real.log p):ℝ):ℂ)) := by
        rw [Complex.cpow_add _ _ pn,Complex.cpow_one,Complex.cpow_def_of_ne_zero pn,←Complex.natCast_log]
        simp only [div_eq_mul_inv,mul_inv_rev,←Complex.exp_neg]; push_cast; ring_nf
      rw [term,term,←mul_sub,norm_mul,norm_div,Complex.norm_natCast]
      apply mul_le_mul (div_le_div₀ (by norm_num) (hc p h) yp (hp p h).2.1) _ (norm_nonneg _) (by positivity)
      apply (phase_dist ..).trans
      rw [show -(t*Real.log p)- -(v*Real.log p) = -Real.log p*(t-v) by ring,abs_mul,abs_neg,abs_of_nonneg ln]
      exact mul_le_mul_of_nonneg_right (Real.log_le_log pp (hp p h).2.2) (abs_nonneg _)
    _ = P.card*((1/Y)*(Real.log (2*Y)*|t-v|)) := by simp
    _ ≤ (2*Y)*((1/Y)*(Real.log (2*Y)*|t-v|)) := mul_le_mul_of_nonneg_right card (by positivity)
    _ = _ := by field_simp

theorem pure_prime_moment : ∃ C : ℝ, 0<C ∧ ∀ (Y T : ℝ) (k : ℕ), 1≤Y → 0≤T →
    ∀ (P : Finset ℕ) (c : ℕ → ℂ), (∀ p ∈ P, p.Prime ∧ Y≤(p:ℝ) ∧ (p:ℝ)≤2*Y) → (∀ p ∈ P, ‖c p‖≤1) →
    (∫ t in (-T)..T, ‖dirBlock P c t‖^(2*k)) ≤ C*(T/Y^k+(2:ℝ)^k)*(k.factorial:ℝ)^2 := by
  obtain ⟨C,cp,H⟩ := mixed_mean_exact
  refine ⟨C,cp,?_⟩
  intro Y T k y1 tp P c hp hc
  have yp : 0<Y := by linarith
  have kp := pow_pos yp k
  have h := H (Y^k) Y (Y^k) T k kp y1 kp tp le_rfl P {1} c (fun _ => 1)
    hp (fun m hm => by simp only [Finset.mem_singleton] at hm; subst m; simp [kp.ne'])
    hc (by simp)
  simpa only [dirBlock,Finset.sum_singleton,Nat.cast_one,Complex.one_cpow,div_one,mul_one,norm_pow,←pow_mul,Nat.mul_comm k 2,div_self kp.ne'] using h

/-- One unit of separation lets each large sample charge a disjoint interval.
The factor V/(4(1+log(2Y))) is its length. -/
theorem prime_large_count : ∃ C : ℝ, 0<C ∧ ∀ (Y T V : ℝ) (k : ℕ), 1≤Y → 0≤T → 0<V → V≤1 →
    ∀ (P : Finset ℕ) (c : ℕ → ℂ), (∀ p ∈ P, p.Prime ∧ Y≤(p:ℝ) ∧ (p:ℝ)≤2*Y) → (∀ p ∈ P, ‖c p‖≤1) →
    ∀ S : Finset ℝ, (∀ t ∈ S, |t|≤T ∧ V≤‖dirBlock P c t‖) →
    (∀ t ∈ S, ∀ v ∈ S, t≠v → 1≤|t-v|) →
    (S.card:ℝ)*(V/(4*(1+Real.log (2*Y))))*(V/2)^(2*k) ≤
      C*((T+1)/Y^k+(2:ℝ)^k)*(k.factorial:ℝ)^2 := by
  classical
  obtain ⟨C,cp,H⟩ := pure_prime_moment
  refine ⟨C,cp,?_⟩
  intro Y T V k y1 tp vp v1 P c hp hc S hs sep
  have lg := Real.log_nonneg (show 1≤2*Y by linarith)
  let δ := V/(4*(1+Real.log (2*Y)))
  have pos : 0<δ := by dsimp [δ]; positivity
  have d1 : δ≤1 := (div_le_one (by positivity)).mpr (by linarith)
  let I := fun t => Set.Ioc t (t+δ)
  let J := Set.Ioc (-(T+1)) (T+1)
  let g := fun t => ‖dirBlock P c t‖^(2*k)
  have gc : Continuous g := (dirBlock_continuous P c (fun p h => (hp p h).1.pos)).norm.pow _
  have gi : IntegrableOn g J := gc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have sub : ∀ t ∈ S, I t ⊆ J := by
    intro t ht u hu; obtain ⟨l,r⟩ := abs_le.mp (hs t ht).1
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have disj : Set.PairwiseDisjoint (↑S) I := by
    intro t ht v hv ne
    apply Set.disjoint_left.mpr
    intro u hu hvu
    obtain h|h := le_abs.mp (sep t ht v hv ne) <;> linarith [hu.1,hu.2,hvu.1,hvu.2]
  have each (t : ℝ) (ht : t∈S) : δ*(V/2)^(2*k) ≤ ∫ u in I t, g u := by
    have pt (u : ℝ) (hu : u∈I t) : (V/2)^(2*k)≤g u := by
      apply pow_le_pow_left₀ (by positivity)
      have lip := prime_dir_lipschitz Y y1 P c hp hc t u
      have dist : |t-u|≤δ := by rw [abs_of_nonpos (by linarith [hu.1])]; linarith [hu.2]
      have loss : 2*Real.log (2*Y)*δ ≤ V/2 := by
        dsimp [δ]; field_simp; nlinarith
      have up := mul_le_mul_of_nonneg_left dist (by positivity : 0≤2*Real.log (2*Y))
      linarith [norm_le_norm_sub_add (dirBlock P c t) (dirBlock P c u),(hs t ht).2]
    have val := setIntegral_mono_on (μ := volume) (integrableOn_const measure_Ioc_lt_top.ne) (gi.mono_set (sub t ht)) measurableSet_Ioc pt
    simpa only [I,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by linarith : t≤t+δ),add_sub_cancel_left] using val
  have bound := Finset.sum_le_sum each
  rw [Finset.sum_const,nsmul_eq_mul,←mul_assoc,←integral_biUnion_finset S (fun _ _ => measurableSet_Ioc) disj (fun t ht => gi.mono_set (sub t ht))] at bound
  apply bound.trans
  apply (setIntegral_mono_set gi (.of_forall fun _ => pow_nonneg (norm_nonneg _) _) (.of_forall (Set.iUnion₂_subset sub))).trans
  rw [←intervalIntegral.integral_of_le (by linarith : -(T+1)≤T+1)]
  exact H Y (T+1) k y1 (by linarith) P c hp hc
end MR2016
