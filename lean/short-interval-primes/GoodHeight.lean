import Perron
noncomputable section
set_option autoImplicit false
open Set Complex MeasureTheory Ingham
open scoped ComplexConjugate BigOperators
namespace ShortPrimes

theorem avoid_finite_ordinates (S : Finset ℂ) {T d : ℝ} (hd : 0<d) (h : 2*d*S.card<T) :
    ∃ U ∈ Ioo T (2*T), ∀ p ∈ S, d ≤ |U-p.im| := by
  classical
  let J := fun p : ℂ => Ioo (p.im-d) (p.im+d)
  by_contra! H
  have sub : Ioo T (2*T) ⊆ ⋃ p ∈ S, J p := by
    intro u hu
    obtain ⟨p,hp,hpu⟩ := H u hu
    obtain ⟨a,b⟩ := abs_lt.mp hpu
    exact mem_iUnion₂.mpr ⟨p,hp,by constructor <;> linarith⟩
  have finite : volume (⋃ p ∈ S, J p) < ⊤ :=
    (measure_biUnion_finset_le ..).trans_lt (ENNReal.sum_lt_top.mpr fun _ _ => by dsimp [J]; rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have M := (measureReal_mono sub finite.ne).trans (measureReal_biUnion_finset_le S J)
  have ht : 0≤T := (by positivity : 0≤2*d*(S.card:ℝ)).trans h.le
  rw [Real.volume_real_Ioo_of_le (by linarith)] at M
  have jvol (p : ℂ) : volume.real (J p) = p.im+d-(p.im-d) := Real.volume_real_Ioo_of_le (by linarith)
  simp only [jvol] at M
  simp only [show ∀ p : ℂ, p.im+d-(p.im-d)=2*d by intro; ring, Finset.sum_const, nsmul_eq_mul] at M
  nlinarith

/-- A positive ordinate of a zero is also attained in the right half-strip. -/
theorem right_representative {p : ℂ} (hz : riemannZeta p=0) (hn : p.im≠0) :
    ∃ q : ℂ, riemannZeta q=0 ∧ 1/2≤q.re ∧ q.im=|p.im| := by
  have up (z : ℂ) (h : riemannZeta z=0) :
      ∃ q : ℂ, riemannZeta q=0 ∧ q.re=z.re ∧ q.im=|z.im| := by
    by_cases hpos : 0≤z.im
    · exact ⟨z,h,rfl,(abs_of_nonneg hpos).symm⟩
    · exact ⟨conj z,by simp [riemannZeta_conj,h],rfl,by simp [abs_of_neg (lt_of_not_ge hpos)]⟩
  by_cases right : 1/2≤p.re
  · obtain ⟨q,h,a,b⟩ := up p hz
    exact ⟨q,h,a.symm ▸ right,b⟩
  have z : riemannZeta (1-p)=0 := by
    rw [riemannZeta_one_sub, hz, mul_zero]
    · intro n he
      apply hn
      simp [he]
    · intro he
      apply hn
      simp [he]
  obtain ⟨q,h,a,b⟩ := up (1-p) z
  refine ⟨q,h,?_,by simpa using b⟩
  rw [a,sub_re,one_re]; linarith

theorem separated_common_height : ∃ G : ℝ, 0<G ∧ ∀ T : ℝ, 2≤T →
    ∃ U ∈ Ioo T (2*T), ∀ p : ℂ, riemannZeta p=0 →
      1/(4*(1+3*G*Real.log (3*T))) ≤ abs (U - |p.im|) := by
  classical
  obtain ⟨G,hG,H⟩ := InghamFinish.critical_line_count
  refine ⟨G,hG,?_⟩
  intro T ht
  let S := (zeroRegion_finite (1/2) (3*T)).toFinset
  have card : S.card ≤ zeroCount (1/2) (3*T) := by
    unfold zeroCount
    calc S.card = ∑ _ ∈ S, 1 := by simp
         _ ≤ _ := Finset.sum_le_sum fun p hp =>
           (multiplicity_spec ((zeroRegion_finite _ _).mem_toFinset.mp hp).1).1
  have bound := (show (S.card:ℝ)≤(zeroCount (1/2) (3*T):ℝ) by exact_mod_cast card).trans
    (H (3*T) (by linarith))
  have L : 0≤Real.log (3*T) := Real.log_nonneg (by linarith)
  let D := 4*(1+3*G*Real.log (3*T))
  have D1 : 1≤D := by dsimp [D]; nlinarith [mul_nonneg hG.le L]
  have Dp : 0<D := by linarith
  have gap : 2*(1/D)*(S.card:ℝ)<T := by
    rw [show 2*(1/D)*(S.card:ℝ)=(2*S.card)/D by ring, div_lt_iff₀ Dp]
    dsimp [D]; nlinarith [mul_nonneg (by linarith : 0≤T) (mul_nonneg hG.le L)]
  obtain ⟨U,hU,hu⟩ := avoid_finite_ordinates S (one_div_pos.mpr Dp) gap
  refine ⟨U,hU,?_⟩
  intro p hz
  change 1/D ≤ _
  have small : 1/D≤1 := (div_le_iff₀ Dp).mpr (by linarith)
  by_cases zero : p.im=0
  · rw [zero,abs_zero,sub_zero,abs_of_pos (lt_trans (by linarith) hU.1)]
    linarith [hU.1]
  by_cases cap : |p.im|≤3*T
  · obtain ⟨q,z,a,b⟩ := right_representative hz zero
    have mem : q∈S := (zeroRegion_finite _ _).mem_toFinset.mpr
      ⟨z,a,b.symm ▸ abs_pos.mpr zero,b.symm ▸ cap⟩
    simpa [b] using hu q mem
  · rw [abs_of_neg (by linarith [hU.2] : U - |p.im| < 0)]
    linarith [hU.2]
end ShortPrimes
