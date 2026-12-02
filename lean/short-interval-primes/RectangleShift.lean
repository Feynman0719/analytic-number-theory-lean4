import Residues
import GoodHeight
noncomputable section
set_option autoImplicit false
open Set Complex Filter
open scoped Topology BigOperators Interval
namespace ShortPrimes

private theorem reflected_zero {p : ℂ} (lo : -(1/2:ℝ)≤p.re) (hi : p.re<0) :
    riemannZeta p≠0 := by
  intro hz
  have z : riemannZeta (1-p)=0 := by
    rw [riemannZeta_one_sub,hz,mul_zero]
    · intro n he
      have h := congrArg re he
      simp at h
      cases n with
      | zero => simp at h; linarith
      | succ n => push_cast at h; linarith [Nat.cast_nonneg (α := ℝ) n]
    · intro he; norm_num [he] at hi
  exact riemannZeta_ne_zero_of_one_le_re (by rw [sub_re,one_re]; linarith) z

private theorem zeta_mero (p : ℂ) : MeromorphicAt riemannZeta p := by
  by_cases h : p=1
  · subst p
    apply (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
      (differentiable_riemannZeta₁.analyticAt 1).meromorphicAt).congr
    exact eventually_nhdsWithin_of_forall fun z hz => (riemannZeta_eq_inv_sub_mul hz).symm
  exact (analyticOn_riemannZeta p h).meromorphicAt

private theorem zeta_order_finite (p : ℂ) : meromorphicOrderAt riemannZeta p≠⊤ := by
  apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (zeta_mero p)).2
  by_cases h : p=1
  · subst p
    exact riemannZeta_residue_one.eventually_ne one_ne_zero |>.mono fun z hz h => hz (by simp [h])
  · by_cases z : riemannZeta p=0
    · rw [← meromorphicOrderAt_ne_top_iff_eventually_ne_zero (zeta_mero p),
          (analyticOn_riemannZeta p h).meromorphicOrderAt_eq, ← (Ingham.multiplicity_spec z).2]; simp
    · exact (((analyticOn_riemannZeta p h).continuousAt.eventually_ne z).filter_mono nhdsWithin_le_nhds)

theorem contour_shift {x y c U : ℝ} (hx : 0<x) (hy : 0<y) (hc : 1<c) (hu : 0<U)
    (clear : ∀ p : ℂ, 0≤p.re → p.re≤1 → riemannZeta p=0 → |p.im|≠U) :
    RectangleIntegral' (fun s => -(weight x y s)*logDeriv riemannZeta s)
      ⟨-(1/2),-U⟩ ⟨c,U⟩ = (y:ℂ)-x-zeroTerm x y U := by
  classical
  let z : ℂ := ⟨-(1/2),-U⟩
  let w : ℂ := ⟨c,U⟩
  let R := Rectangle z w
  let F := fun s => -(weight x y s)*logDeriv riemannZeta s
  let A := insert (1:ℂ) (stripZeros U)
  have zr : z.re≤w.re := by change -(1/2:ℝ)≤c; linarith
  have zi : z.im≤w.im := by change -U≤U; linarith
  have rect (p : ℂ) : p∈R ↔ (-(1/2:ℝ)≤p.re ∧ p.re≤c) ∧ (-U≤p.im ∧ p.im≤U) := by
    change p ∈ Rectangle z w ↔ _
    rw [Rectangle,mem_reProdIm,uIcc_of_le zr,uIcc_of_le zi]
    rfl
  have num : Differentiable ℂ (fun s : ℂ => (y:ℂ)^s-(x:ℂ)^s) := fun s =>
    (differentiableAt_id.const_cpow (.inl (by exact_mod_cast hy.ne'))).sub
      (differentiableAt_id.const_cpow (.inl (by exact_mod_cast hx.ne')))
  have wm (p : ℂ) : MeromorphicAt (weight x y) p :=
    (num.analyticAt p).meromorphicAt.div analyticAt_id.meromorphicAt
  have wnon (p : ℂ) : 0 ≤ meromorphicOrderAt (weight x y) p := by
    by_cases h : p=0
    · subst p
      apply (tendsto_nhds_iff_meromorphicOrderAt_nonneg (wm 0)).1
      refine ⟨deriv (fun s : ℂ => (y:ℂ)^s-(x:ℂ)^s) 0,?_⟩
      apply (num 0).hasDerivAt.tendsto_slope.congr
      intro t; simp [slope,smul_eq_mul,weight,div_eq_inv_mul]
    exact ((num.analyticAt p).div analyticAt_id h).meromorphicOrderAt_nonneg
  have lm (p : ℂ) : MeromorphicAt (logDeriv riemannZeta) p := (zeta_mero p).deriv.div (zeta_mero p)
  have fm (p : ℂ) : MeromorphicAt F p := (wm p).neg.mul (lm p)
  have ord (p : ℂ) : meromorphicOrderAt (logDeriv riemannZeta) p ≤ meromorphicOrderAt F p := by
    change _ ≤ meromorphicOrderAt ((-(weight x y))*(logDeriv riemannZeta)) p
    rw [meromorphicOrderAt_mul (wm p).neg (lm p), ← meromorphicOrderAt_neg]
    exact le_add_of_nonneg_left (wnon p)
  let P := {p : ℂ | meromorphicOrderAt F p < 0}
  have sub : R ∩ P ⊆ A := by
    intro p hp
    by_contra miss
    have h1 : p≠1 := fun e => miss (Or.inl e)
    have hz : riemannZeta p≠0 := by
      intro hz
      have h := (rect p).mp hp.1
      have lo : 0≤p.re := by_contra fun hn => reflected_zero h.1.1 (lt_of_not_ge hn) hz
      have hi : p.re≤1 := le_of_lt (lt_of_not_ge fun hn => riemannZeta_ne_zero_of_one_le_re hn hz)
      exact miss (Or.inr ⟨lo,hi,abs_le.mpr h.2,hz⟩)
    have an := analyticOn_riemannZeta p h1
    exact (not_lt_of_ge ((an.deriv.div an hz).meromorphicOrderAt_nonneg.trans (ord p))) hp.2
  have inside {p : ℂ} (hp : p∈A) : z.re<p.re ∧ p.re<w.re ∧ z.im<p.im ∧ p.im<w.im := by
    rcases hp with h|h
    · subst p; change -(1/2:ℝ)<1 ∧ 1<c ∧ -U<0 ∧ 0<U; exact ⟨by norm_num,hc,by linarith,hu⟩
    obtain ⟨a,b,d,e⟩ := h
    have t := abs_lt.mp (lt_of_le_of_ne d (clear p a b e))
    change -(1/2:ℝ)<p.re ∧ p.re<c ∧ -U<p.im ∧ p.im<U
    exact ⟨by linarith,by linarith,t⟩
  have inc : A⊆R := by
    intro p hp
    obtain ⟨a,b,d,e⟩ := inside hp
    exact (rect p).2 ⟨⟨a.le,b.le⟩,d.le,e.le⟩
  have bd : Disjoint (RectangleBorder z w) P := by
    apply Set.disjoint_left.mpr
    intro p hp hh
    obtain ⟨a,b,d,e⟩ := inside (sub ⟨rectangleBorder_subset_rectangle z w hp,hh⟩)
    exact (Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ⟨a.ne',b.ne,d.ne',e.ne⟩) rfl) hp
  have fin : A.Finite := (stripZeros_finite U).insert _
  change RectangleIntegral' F z w = _
  rw [RectangleIntegral'_eq_sumResiduesIn zr zi (fun p _ => fm p) bd (fin.subset sub)
    (fun p hp => (logDeriv_hasSimplePolesOn_of_meromorphicOrderAt_ne_top
      (fun q (_ : q∈R) => zeta_mero q) (fun q _ => lm q) (fun q _ => zeta_order_finite q) p hp).trans (ord p))]
  rw [sumResiduesIn_inter_eq_of_set_eq (S2 := A) (Set.Subset.antisymm
    (fun p h => ⟨sub h,h.2⟩) (fun p h => ⟨inc h.1,h.2⟩))
    (fun p _ hn => residue_eq_zero_of_not_pole_of_meromorphicAt (fm p) (le_of_not_gt hn)),
    sumResiduesIn_eq_finset_of_finite fin]
  have seteq : fin.toFinset=insert 1 (stripZeros_finite U).toFinset := by ext; simp [A]
  rw [seteq,Finset.sum_insert]
  · exact residue_sum hx hy U
  · intro mem
    exact riemannZeta_one_ne_zero ((stripZeros_finite U).mem_toFinset.mp mem).2.2.2
end ShortPrimes
