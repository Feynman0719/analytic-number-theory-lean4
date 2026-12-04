import TailValues
import TailSegments
import TailLower
namespace PrimeTail
open Set Real
noncomputable section
set_option maxRecDepth 10000

theorem grid_cover {x h : ℝ} (hx : 0≤x) (n : ℕ) (hn : 0<n) (hu : x≤n*h) :
    ∃ j : ℕ, j<n ∧ j*h≤x ∧ x≤(j+1:ℕ)*h := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases H : (n:ℝ)*h ≤ x
    · exact ⟨n,by omega,H,hu⟩
    · have hn' : 0<n := by
        by_contra! hh
        have : n=0 := by omega
        subst n
        simp [hx] at H
      obtain ⟨k,hk,hl,hr⟩ := ih hn' (le_of_not_ge H)
      exact ⟨k,by omega,hl,hr⟩

theorem witness_barrier : ∀ x, (Icc (-halfWidth) halfWidth).indicator (fun _ => (1:ℝ)) x ≤ witness x := by
  let a := primalA
  let r := primalR
  let h := step a r
  have ha : 0<a := by norm_num [a,primalA]
  have hr : 0<r := by norm_num [r,primalR]
  have hr' : r<1 := by norm_num [r,primalR]
  have hh : 0<h := step_pos ha hr hr'
  have hn (j : ℕ) (hj : j≤108) : 0 ≤ witness (j*h) := by
    apply le_trans _ (witness_node j hj)
    split_ifs <;> positivity
  have interp (j : ℕ) (k : ℝ) (hk : 0≤k)
      (hl : k*(1+r^2)/(2*r) ≤ witness (j*h))
      (hu : k*(1+r^2)/(2*r) ≤ witness ((j+1:ℕ)*h))
      (x : ℝ) (hx : ↑j*h≤x ∧ x≤(j+1:ℕ)*h) : k ≤ witness x := by
    have eqn : ((j+1:ℕ):ℝ)*h = (j:ℝ)*h+h := by push_cast; ring
    have hs := segment_mul (raw_segment a h hh.le primalTrig 0 j) (1/(2*10000000000))
    rw [eqn] at hs hu hx
    exact segment_lower ha hr hr' rfl hk hs hl hu x hx
  have inner (x : ℝ) (hx : 0≤x) (hb : x≤halfWidth) : 1 ≤ witness x := by
    obtain ⟨j,hj,hl,hu⟩ := grid_cover hx 12 (by decide) (hb.trans grid_primal_width)
    apply interp j 1 (by norm_num) _ _ x ⟨hl,hu⟩
    · simpa [show j≤12 by omega,r,h,a] using witness_node j (by omega)
    · simpa [show j+1≤12 by omega,r,h,a] using witness_node (j+1) (by omega)
  have nonneg (x : ℝ) (hx : 0≤x) : 0 ≤ witness x := by
    by_cases H : x ≤ 108*h
    · obtain ⟨j,hj,hl,hu⟩ := grid_cover hx 108 (by decide) H
      apply interp j 0 le_rfl _ _ x ⟨hl,hu⟩
      · simpa using hn j (by omega)
      · simpa using hn (j+1) (by omega)
    · have he : primalTrig.length = 109 := by decide
      have ht := raw_tail a h hh.le primalTrig 0 x (108*h) (by positivity) (le_of_not_ge H)
        (fun k _ hh' => mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show k≤108 by omega)) hh.le)
      have hv := hn 108 (by decide)
      change 0 ≤ 1/(2*10000000000) * raw a h primalTrig 0 x
      rw [ht,← mul_assoc]
      exact mul_nonneg hv (exp_pos _).le
  intro x
  have ev : witness |x| = witness x := by
    rcases le_or_gt 0 x with h'|h'
    · rw [abs_of_nonneg h']
    · rw [abs_of_neg h']
      unfold witness
      rw [raw_even]
  rw [← ev]
  by_cases hi : x ∈ Icc (-halfWidth) halfWidth
  · rw [indicator_of_mem hi]
    exact inner _ (abs_nonneg _) (abs_le.mpr hi)
  · rw [indicator_of_notMem hi]
    exact nonneg _ (abs_nonneg _)

theorem witness_admissible : Admissible witness := by
  let f := raw primalA (step primalA primalR) primalTrig 0
  have hc : Continuous f := raw_continuous primalA (step primalA primalR) primalTrig 0
  have hi : MeasureTheory.Integrable f :=
    raw_integrable (by norm_num [primalA] : 0<primalA) (step primalA primalR) primalTrig 0
  refine ⟨(continuous_const (y := (1/(2*10000000000):ℝ))).mul hc,
    hi.const_mul (1/(2*10000000000)),
    witness_barrier,7.44969616587,?_⟩
  rintro _ ⟨t,rfl⟩
  exact witness_cost t

theorem M_exact : lowerWitness ≤ M ∧ M ≤ 7.44969616587 := by
  refine ⟨dual_bound ⟨_,witness_admissible⟩ full_lower,(primal_bound witness_admissible).trans ?_⟩
  exact csSup_le (Set.range_nonempty _) (fun _ ⟨t,e⟩ => e ▸ witness_cost t)

theorem M_two_sided : 7.402109216 < M ∧ M < 7.449696166 :=
  ⟨lowerWitness_strict.trans_le M_exact.1, M_exact.2.trans_lt (by norm_num)⟩
end
end PrimeTail
