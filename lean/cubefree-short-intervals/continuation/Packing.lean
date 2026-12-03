import Mathlib
namespace Cubefree

theorem separated_count (S : Finset ℕ) {lo hi step : ℝ} (hp : 0<step) (hlh : lo≤hi)
    (bounds : ∀ u ∈ S, lo≤(u:ℝ) ∧ (u:ℝ)≤hi)
    (sep : ∀ u ∈ S, ∀ v ∈ S, u<v → step≤(v:ℝ)-u) :
    (S.card:ℝ) ≤ 1+(hi-lo)/step := by
  induction S using Finset.induction_on_max generalizing hi with
  | empty =>
    simp only [Finset.card_empty,Nat.cast_zero]
    linarith [div_nonneg (sub_nonneg.mpr hlh) hp.le]
  | insert v S hv ih =>
    have hv' := bounds v (Finset.mem_insert_self _ _)
    have hvS : v ∉ S := fun h => (lt_irrefl v) (hv v h)
    rw [Finset.card_insert_of_notMem hvS,Nat.cast_add_one]
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp only [Finset.card_empty,Nat.cast_zero]
      linarith [div_nonneg (sub_nonneg.mpr hlh) hp.le]
    have hs (u : ℕ) (h : u∈S) := sep u (Finset.mem_insert_of_mem h) v (Finset.mem_insert_self _ _) (hv u h)
    have hb (u : ℕ) (h : u∈S) : lo≤(u:ℝ) ∧ (u:ℝ)≤hi-step :=
      ⟨(bounds _ (Finset.mem_insert_of_mem h)).1,by linarith only [hs u h,hv'.2]⟩
    obtain ⟨z,hz⟩ := hn
    have hi' := ih ((hb z hz).1.trans (hb z hz).2) hb
      (fun u hu v hv => sep u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv))
    have he : (hi-step-lo)/step=(hi-lo)/step-1 := by field_simp; ring
    rw [he] at hi'
    linarith

theorem dichotomy_count (S : Finset ℕ) {lo hi step short band : ℝ}
    (hp : 0<step) (hs : 0≤ short) (hb : 0<band) (hlh : lo≤hi)
    (bounds : ∀ u ∈ S, lo≤(u:ℝ) ∧ (u:ℝ)≤hi)
    (sep : ∀ u ∈ S, ∀ v ∈ S, u<v → step≤(v:ℝ)-u)
    (dich : ∀ u ∈ S, ∀ v ∈ S, u<v → (v:ℝ)-u≤ short ∨ band≤(v:ℝ)-u) :
    (S.card:ℝ) ≤ (1+(hi-lo)/band)*(1+short/step) := by
  classical
  let idx (u : ℕ) := ⌊((u:ℝ)-lo)/band⌋₊
  let N := ⌊(hi-lo)/band⌋₊+1
  have idx_mem (u : ℕ) (hu : u∈S) : idx u∈Finset.range N := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (by linarith [(bounds u hu).2]) hb.le
  have bound_idx (u : ℕ) (hu : u∈S) : (idx u:ℝ)*band≤(u:ℝ)-lo ∧ (u:ℝ)-lo<((idx u:ℝ)+1)*band := by
    exact ⟨(le_div_iff₀ hb).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (bounds u hu).1) hb.le)),
      (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one _)⟩
  let fiber (i : ℕ) := S.filter fun u => idx u=i
  have one (i : ℕ) : ((fiber i).card:ℝ)≤1+short/step := by
    rcases (fiber i).eq_empty_or_nonempty with he|hn
    · rw [he]; simp only [Finset.card_empty,Nat.cast_zero]; linarith [div_nonneg hs hp.le]
    let z := (fiber i).min' hn
    have hz : z∈fiber i := Finset.min'_mem _ _
    have hz' := Finset.mem_filter.mp hz
    have zs := bound_idx z hz'.1
    rw [hz'.2] at zs
    have H := separated_count (fiber i) (lo:=(z:ℝ)) (hi:=(z:ℝ)+short) hp (by linarith)
    have G := H (by
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      have hzle : z≤u := Finset.min'_le _ _ hu
      refine ⟨by exact_mod_cast hzle,?_⟩
      rcases hzle.eq_or_lt with rfl|hlt
      · linarith
      have us := bound_idx u hu'.1
      rw [hu'.2] at us
      rcases dich z hz'.1 u hu'.1 hlt with h|h
      · linarith
      · nlinarith only [us.2,zs.1,h])
      (fun _ ha _ hb => sep _ (Finset.mem_filter.mp ha).1 _ (Finset.mem_filter.mp hb).1)
    simpa using G
  have he : S.card=∑ i ∈ Finset.range N, (fiber i).card := Finset.card_eq_sum_card_fiberwise idx_mem
  rw [he,Nat.cast_sum]
  apply le_trans (Finset.sum_le_sum fun i _ => one i)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by linarith [div_nonneg hs hp.le])
  dsimp [N]
  push_cast
  linarith [Nat.floor_le (div_nonneg (sub_nonneg.mpr hlh) hb.le)]
end Cubefree
