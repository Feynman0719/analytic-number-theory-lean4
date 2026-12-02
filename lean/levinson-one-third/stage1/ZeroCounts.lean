import ZeroCount
import Reflection
import JensenCount
import GoodHeight
import StripLog
import Mathlib.Tactic

noncomputable section
open Complex Set Filter
namespace Levinson

def zerosBelow (T : ℝ) : Finset ℂ :=
  ((Ingham.zeroRegion_finite 0 T).subset
    (t := {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im < T})
    (fun _ h ↦ ⟨h.1, h.2.1.le, h.2.2.2.1, h.2.2.2.2.le⟩)).toFinset

@[simp] theorem mem_zerosBelow {T : ℝ} {z : ℂ} : z ∈ zerosBelow T ↔
    riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im < T :=
  Set.Finite.mem_toFinset _

def N (T : ℝ) : ℕ := ∑ z ∈ zerosBelow T, analyticOrderNatAt riemannZeta z
def N₀ (T : ℝ) : ℕ := ∑ z ∈ (zerosBelow T).filter (fun z ↦ z.re = 1/2),
  analyticOrderNatAt riemannZeta z

theorem multiplicity_pos {T : ℝ} {z : ℂ} (hz : z ∈ zerosBelow T) :
    0 < analyticOrderNatAt riemannZeta z ∧
    (analyticOrderNatAt riemannZeta z : ℕ∞) = analyticOrderAt riemannZeta z :=
  Ingham.multiplicity_spec (mem_zerosBelow.mp hz).1

theorem zerosBelow_mono : Monotone zerosBelow := by
  intro T U h z hz
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := mem_zerosBelow.mp hz
  exact mem_zerosBelow.mpr ⟨h₁,h₂,h₃,h₄,h₅.trans_le h⟩

theorem N_mono : Monotone N := fun _ _ h ↦ Finset.sum_le_sum_of_subset (zerosBelow_mono h)
theorem N₀_le (T : ℝ) : N₀ T ≤ N T :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

theorem N_block {X Y : ℝ} (h : X ≤ Y) :
    N Y - N X = ∑ z ∈ (zerosBelow Y \ zerosBelow X), analyticOrderNatAt riemannZeta z := by
  classical
  have H := Finset.sum_sdiff (f := analyticOrderNatAt riemannZeta) (zerosBelow_mono h)
  unfold N
  omega

open scoped ComplexConjugate

private def reflect (z : ℂ) := conj (1-z)

theorem reflect_zero {z : ℂ} (hz : riemannZeta z = 0) (hi : z.im ≠ 0) :
    riemannZeta (1-z) = 0 := by
  rw [riemannZeta_one_sub, hz, mul_zero]
  · intro n h; simp [h] at hi
  · intro h; simp [h] at hi

theorem reflected_order {z : ℂ} (hz : riemannZeta z = 0) (hi : z.im ≠ 0) :
    analyticOrderNatAt riemannZeta (conj (1-z)) = analyticOrderNatAt riemannZeta z := by
  rw [ShortPrimes.zeta_multiplicity_conj (reflect_zero hz hi),ShortPrimes.zeta_multiplicity_reflect hi]

/-- Both halves of the strip, including zeros whose ordinates hit the lower endpoint. -/
theorem unit_count {n : ℕ} (hn : 2 ≤ (n:ℝ)) :
    ((N ((n:ℝ)+1) - N n : ℕ) : ℝ) ≤ 2 * Real.log (400*(n:ℝ)^2)/Real.log (14/13) := by
  classical
  let S := zerosBelow ((n:ℝ)+1) \ zerosBelow n
  have mem {z : ℂ} (hz : z ∈ S) : riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧
      0 < z.im ∧ n ≤ z.im ∧ z.im < (n:ℝ)+1 := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨v,a,b,c,d⟩ := mem_zerosBelow.mp h₁
    exact ⟨v,a,b,c,le_of_not_gt (fun h ↦ h₂ (mem_zerosBelow.mpr ⟨v,a,b,c,h⟩)),d⟩
  let A := S.filter (fun z ↦ 1/2 ≤ z.re)
  let B := S.filter (fun z ↦ ¬ 1/2 ≤ z.re)
  have right := InghamFinish.disk_estimate hn n le_rfl A (by
    intro z hz
    obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hz
    obtain ⟨_,_,hx,hi,lo,up⟩ := mem hs
    exact ⟨InghamFinish.disk_cover hr hx.le lo up.le, fun e ↦ by simp [e] at hi⟩)
  have left := InghamFinish.disk_estimate hn n le_rfl (B.image reflect) (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hx,_,hi,lo,up⟩ := mem hs
    have re : (reflect p).re = 1-p.re := by simp [reflect]
    have im : (reflect p).im = p.im := by simp [reflect]
    exact ⟨InghamFinish.disk_cover (by rw [re]; linarith) (by rw [re]; linarith)
      (im ▸ lo) (im ▸ up.le),fun h ↦ by rw [← im,h] at hi; simp at hi⟩)
  have inj : Function.Injective reflect := fun _ _ e ↦ sub_right_inj.mp ((starRingEnd ℂ).injective e)
  rw [Finset.sum_image inj.injOn] at left
  have changeSum : (∑ z ∈ B, (analyticOrderNatAt riemannZeta (reflect z):ℝ)) =
      ∑ z ∈ B, (analyticOrderNatAt riemannZeta z:ℝ) := by
    apply Finset.sum_congr rfl
    intro z hz
    have H := mem (Finset.mem_filter.mp hz).1
    rw [reflect,reflected_order H.1 H.2.2.2.1.ne']
  rw [changeSum] at left
  rw [N_block (by linarith : (n:ℝ) ≤ n+1), Nat.cast_sum]
  have eqn := S.sum_filter_add_sum_filter_not (fun z ↦ 1/2 ≤ z.re)
    (fun z ↦ (analyticOrderNatAt riemannZeta z:ℝ))
  change (∑ z ∈ S, (analyticOrderNatAt riemannZeta z:ℝ)) ≤ _
  rw [← eqn]
  exact (add_le_add right left).trans_eq (by ring)
theorem N₀_mono : Monotone N₀ := fun _ _ h ↦ Finset.sum_le_sum_of_subset
  (Finset.filter_subset_filter _ (zerosBelow_mono h))

/-- Reflection in the critical line pairs off-line zeros with their multiplicities. -/
theorem N_block_symmetry {u v : ℝ} (huv : u ≤ v) :
    N v - N u = N₀ v - N₀ u +
      2 * ∑ z ∈ ((zerosBelow v \ zerosBelow u).filter (fun z ↦ 1/2 < z.re)),
        analyticOrderNatAt riemannZeta z := by
  classical
  let S := zerosBelow v \ zerosBelow u
  let m := analyticOrderNatAt riemannZeta
  let A := S.filter (fun z ↦ z.re < 1/2)
  let B := S.filter (fun z ↦ 1/2 < z.re)
  let E := S.filter (fun z ↦ z.re = 1/2)
  have mem {z : ℂ} : z ∈ S ↔ riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧
      0 < z.im ∧ u ≤ z.im ∧ z.im < v := by
    simp only [S,Finset.mem_sdiff,mem_zerosBelow]
    grind
  have refl {z : ℂ} (hz : z ∈ S) : reflect z ∈ S := by
    obtain ⟨hz,hr,hr',hi,hu,hv⟩ := mem.mp hz
    have he := reflect_zero hz hi.ne'
    have hc := riemannZeta_conj (1-z)
    apply mem.mpr
    simp only [reflect,Complex.conj_re,Complex.sub_re,Complex.one_re,
      Complex.conj_im,Complex.sub_im,Complex.one_im,zero_sub,neg_neg]
    exact ⟨by simpa [he] using hc, by linarith, by linarith, hi,hu,hv⟩
  have inv (z : ℂ) : reflect (reflect z) = z := by
    simp [reflect]
  have image_eq : A.image reflect = B := by
    ext z
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr
      exact ⟨refl hs, by simp only [reflect,Complex.conj_re,Complex.sub_re,Complex.one_re]; linarith⟩
    · intro h
      obtain ⟨hs,hr⟩ := Finset.mem_filter.mp h
      refine Finset.mem_image.mpr ⟨reflect z,Finset.mem_filter.mpr ⟨refl hs,?_⟩, inv _⟩
      simp only [reflect,Complex.conj_re,Complex.sub_re,Complex.one_re]
      linarith
  have eqAB : ∑ z ∈ B, m z = ∑ z ∈ A, m z := by
    rw [← image_eq,Finset.sum_image (Function.LeftInverse.injective inv).injOn]
    apply Finset.sum_congr rfl
    intro z hz
    have hh := mem.mp (Finset.mem_filter.mp hz).1
    exact reflected_order hh.1 hh.2.2.2.1.ne'
  have eqE : ∑ z ∈ E, m z = N₀ v - N₀ u := by
    have eqset : E = (zerosBelow v).filter (fun z ↦ z.re = 1/2) \
        (zerosBelow u).filter (fun z ↦ z.re = 1/2) := by
      ext; simp only [E,S,Finset.mem_sdiff,Finset.mem_filter]; tauto
    rw [eqset]
    exact Nat.eq_sub_of_add_eq (Finset.sum_sdiff (Finset.filter_subset_filter _ (zerosBelow_mono huv)))
  have split₁ := S.sum_filter_add_sum_filter_not (fun z ↦ z.re = 1/2) m
  let W := S.filter (fun z ↦ ¬ z.re = 1/2)
  have split₂ := W.sum_filter_add_sum_filter_not (fun z ↦ z.re < 1/2) m
  have wa : W.filter (fun z ↦ z.re < 1/2) = A := by ext; simp [W,A]; grind
  have wb : W.filter (fun z ↦ ¬ z.re < 1/2) = B := by ext; simp [W,B]; grind
  rw [wa,wb] at split₂
  change (∑ z ∈ E, m z) + (∑ z ∈ W, m z) = ∑ z ∈ S, m z at split₁
  rw [N_block huv]
  change (∑ z ∈ S, m z) = N₀ v - N₀ u + 2*(∑ z ∈ B, m z)
  omega
/-- Total multiplicity on a zero-free horizontal cut pair is the winding of the
actual zeta function around the entire critical strip. -/
theorem full_count_integral {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hcut : ∀ p : ℂ, riemannZeta p = 0 → p.im ≠ u ∧ p.im ≠ v) :
    (RectangleIntegral (logDeriv riemannZeta) ⟨-(1/2),u⟩ ⟨3/2,v⟩).im =
      2*Real.pi*((N v:ℝ)-N u) := by
  classical
  let z : ℂ := ⟨-(1/2),u⟩
  let w : ℂ := ⟨3/2,v⟩
  let K := Rectangle z w
  have mem {p : ℂ} : p ∈ K ↔ (-(1/2) ≤ p.re ∧ p.re ≤ 3/2) ∧ (u ≤ p.im ∧ p.im ≤ v) := by
    simp only [K,z,w,Rectangle,Complex.mem_reProdIm,Set.uIcc_of_le (by norm_num : -(1/2:ℝ) ≤ 3/2),
      Set.uIcc_of_le huv,Set.mem_Icc]
  have reg {p : ℂ} (hp : p ∈ K) : p ≠ 1 := fun e ↦ by
    have h := (mem.mp hp).2.1; simp [e] at h; linarith
  have strip {p : ℂ} (H : riemannZeta p = 0) (hi : 0 < p.im) : 0 < p.re ∧ p.re < 1 := by
    have rr := reflect_zero H hi.ne'
    refine ⟨?_,lt_of_not_ge (fun h ↦ riemannZeta_ne_zero_of_one_le_re h H)⟩
    by_contra! neg
    exact riemannZeta_ne_zero_of_one_le_re (s := 1-p) (by simp; linarith) rr
  have ha : AnalyticOnNhd ℂ riemannZeta K := fun _ hp ↦ analyticOn_riemannZeta _ (reg hp)
  have finiteOrder {p : ℂ} (hp : p ∈ K) : analyticOrderAt riemannZeta p ≠ ⊤ := by
    by_cases H : riemannZeta p = 0
    · rw [← (Ingham.multiplicity_spec H).2]; simp
    · rw [(ha p hp).analyticOrderAt_eq_zero.mpr H]; simp
  have divisor {p : ℂ} (hp : p ∈ K) : MeromorphicOn.divisor riemannZeta K p =
      (analyticOrderNatAt riemannZeta p:ℤ) := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha hp,← Nat.cast_analyticOrderNatAt (finiteOrder hp)]; simp
  have hf {p : ℂ} (hp : p ∈ K) : meromorphicOrderAt riemannZeta p ≠ ⊤ := by
    rw [(ha _ hp).meromorphicOrderAt_eq,← Nat.cast_analyticOrderNatAt (finiteOrder hp)]; simp
  let D := (divisor_support_rectangle_finite riemannZeta z w).toFinset
  have dm {p : ℂ} : p ∈ D ↔ p ∈ K ∧ riemannZeta p = 0 := by
    constructor
    · intro h
      have hd := (divisor_support_rectangle_finite riemannZeta z w).mem_toFinset.mp h
      have hp := (MeromorphicOn.divisor riemannZeta K).supportWithinDomain hd
      exact ⟨hp,apply_eq_zero_of_analyticOrderNatAt_ne_zero (fun hh ↦ hd (by rw [divisor hp,hh]; simp))⟩
    · rintro ⟨hp,hh⟩
      apply (divisor_support_rectangle_finite riemannZeta z w).mem_toFinset.mpr
      change MeromorphicOn.divisor riemannZeta K p ≠ 0
      rw [divisor hp]
      exact_mod_cast (Ingham.multiplicity_spec hh).1.ne'
  have seteq : D = zerosBelow v \ zerosBelow u := by
    ext p
    rw [dm,Finset.mem_sdiff,mem_zerosBelow,mem_zerosBelow,mem]
    constructor
    · rintro ⟨⟨_,lo,up⟩,hh⟩
      have pos := hu.trans_le lo
      obtain ⟨a,b⟩ := strip hh pos
      exact ⟨⟨hh,a,b,pos,lt_of_le_of_ne up (hcut p hh).2⟩,fun h ↦ lo.not_gt h.2.2.2.2⟩
    · rintro ⟨⟨h,a,b,pos,hi⟩,lo⟩
      refine ⟨⟨⟨by linarith,by linarith⟩,?_,hi.le⟩,h⟩
      exact le_of_not_gt (fun e ↦ lo ⟨h,a,b,pos,e⟩)
  have noBd : Disjoint (RectangleBorder z w) (MeromorphicOn.divisor riemannZeta K).support := by
    rw [Set.disjoint_left]
    intro p hp hd
    obtain ⟨hr,hz⟩ := dm.mp ((divisor_support_rectangle_finite riemannZeta z w).mem_toFinset.mpr hd)
    have hh := strip hz (hu.trans_le (mem.mp hr).2.1)
    have hH := hcut p hz
    simp only [RectangleBorder,z,w,mem_union,Complex.mem_reProdIm,mem_singleton_iff] at hp
    rcases hp with (((h|h)|h)|h)
    · exact hH.1 h.2
    · linarith [h.1,hh.1]
    · exact hH.2 h.2
    · linarith [h.1,hh.2]
  have rect := rectangleIntegral_logDeriv_eq_sum_meromorphicOrderAt (z := z) (w := w)
    (by norm_num [z,w]) huv ha.meromorphicOn (fun p hp ↦ (ha p hp).meromorphicAt.deriv.div (ha p hp).meromorphicAt)
    (fun _ hp ↦ hf hp) noBd
  change (1/(2*Real.pi*I):ℂ) * RectangleIntegral (logDeriv riemannZeta) z w =
    ∑ p ∈ D, ((MeromorphicOn.divisor riemannZeta K p : ℤ):ℂ) at rect
  rw [one_div,inv_mul_eq_iff_eq_mul₀ (by simp [Real.pi_ne_zero])] at rect
  have he : (∑ p ∈ D, ((MeromorphicOn.divisor riemannZeta K p : ℤ):ℂ)) = ((N v-N u:ℕ):ℂ) := by
    rw [N_block huv,← seteq,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [divisor (dm.mp hp).1]; simp
  rw [he] at rect
  change (RectangleIntegral (logDeriv riemannZeta) z w).im = _
  rw [rect,Nat.cast_sub (N_mono huv)]
  simp [Complex.mul_im,Complex.mul_re]
/-- A good height in a unit interval. Only three neighboring unit counts enter
the separation, which is uniform over every zero ordinate of zeta. -/
theorem near_height {n : ℕ} (hn : 2 ≤ (n:ℝ)) :
    ∃ t : ℝ, (n:ℝ)+1 < t ∧ t < (n:ℝ)+2 ∧ ∀ p : ℂ, riemannZeta p = 0 →
      1/(4*(1+6*Real.log (400*((n:ℝ)+2)^2)/Real.log (14/13))) ≤ abs (t - |p.im|) := by
  classical
  let S := zerosBelow ((n:ℝ)+3) \ zerosBelow n
  have inc : zerosBelow n ⊆ zerosBelow ((n:ℝ)+3) := zerosBelow_mono (by linarith)
  have cs : (S.card:ℝ) ≤ (N ((n:ℝ)+3):ℝ)-N n := by
    have hsum := Finset.sum_le_sum (f := fun _ : ℂ ↦ 1) (g := analyticOrderNatAt riemannZeta)
      (s := S) (fun z hz ↦ (multiplicity_pos (Finset.mem_sdiff.mp hz).1).1)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    have eq := Finset.sum_sdiff (f := analyticOrderNatAt riemannZeta) inc
    change (∑ z ∈ S, analyticOrderNatAt riemannZeta z) + N n = N ((n:ℝ)+3) at eq
    have hcard : S.card ≤ ∑ z ∈ S, analyticOrderNatAt riemannZeta z := by simpa using hsum
    have HH : S.card + N n ≤ N ((n:ℝ)+3) := by omega
    have hh : (S.card:ℝ) + N n ≤ N ((n:ℝ)+3) := by exact_mod_cast HH
    linarith
  let K := 2*Real.log (400*((n:ℝ)+2)^2)/Real.log (14/13)
  have single (j : ℕ) (hj : j ≤ 2) :
      (N (((n+j:ℕ):ℝ)+1):ℝ) - N ((n+j:ℕ):ℝ) ≤ K := by
    have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast hj
    have e := unit_count (n := n+j) (by push_cast; linarith)
    rw [Nat.cast_sub (N_mono (by linarith))] at e
    apply e.trans
    dsimp only [K]
    push_cast
    gcongr
  have cc : (S.card:ℝ) ≤ 3*K := by
    have h₀ := single 0 (by decide)
    have h₁ := single 1 (by decide)
    have h₂ := single 2 le_rfl
    push_cast at h₀ h₁ h₂
    simp only [add_zero] at h₀
    rw [show (n:ℝ)+1+1=n+2 by ring] at h₁
    rw [show (n:ℝ)+2+1=n+3 by ring] at h₂
    linarith
  let d := 1/(4*(1+3*K))
  have hK : 0 ≤ K := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have dp : 0 < d := by dsimp only [d]; positivity
  have d1 : d ≤ 1 := by dsimp only [d]; rw [div_le_iff₀ (by positivity)]; linarith
  let S' := S.image (fun p : ℂ ↦ p - (n:ℂ)*I)
  have cap : (S'.card:ℝ) ≤ 3*K := by
    exact (show (S'.card:ℝ) ≤ S.card by exact_mod_cast Finset.card_image_le).trans cc
  obtain ⟨y,hy,gap⟩ := ShortPrimes.avoid_finite_ordinates S' (T := 1) dp (by
    dsimp only [d]; rw [mul_one_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]; linarith)
  have hy₂ := hy.2
  norm_num at hy₂
  have scale : 1/(4*(1+6*Real.log (400*((n:ℝ)+2)^2)/Real.log (14/13))) = d := by dsimp only [d,K]; ring
  rw [scale]
  refine ⟨(n:ℝ)+y,by linarith [hy.1],by linarith,?_⟩
  intro p hp
  by_cases low : |p.im| < n
  · exact d1.trans (by rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.1])
  by_cases high : (n:ℝ)+3 ≤ |p.im|
  · exact d1.trans (by rw [abs_of_nonpos (by linarith)]; linarith)
  have nz : p.im ≠ 0 := fun e ↦ by rw [e,abs_zero] at low; linarith
  obtain ⟨q,hq,hr,hi⟩ := ShortPrimes.right_representative hp nz
  have hs : q ∈ S := Finset.mem_sdiff.mpr ⟨mem_zerosBelow.mpr
    ⟨hq,by linarith,lt_of_not_ge (fun h ↦ riemannZeta_ne_zero_of_one_le_re h hq),
      hi ▸ abs_pos.mpr nz,hi ▸ lt_of_not_ge high⟩,fun h ↦ low (hi ▸ (mem_zerosBelow.mp h).2.2.2.2)⟩
  have hit := gap _ (Finset.mem_image_of_mem (fun z : ℂ ↦ z-(n:ℂ)*I) hs)
  simpa only [Complex.sub_im,Complex.mul_I_im,Complex.natCast_re,hi,sub_sub_eq_add_sub,add_comm y] using hit
/-- Unit-scale displacement; the relaxed O(T) horizontal bound suffices for
the leading Riemann--von Mangoldt asymptotic. -/
theorem near_good_cut : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
    T ≤ v ∧ v ≤ T+2 ∧ (∀ p : ℂ, riemannZeta p = 0 → p.im ≠ v) ∧
    ∀ s : ℂ, -(1/2) ≤ s.re → s.re ≤ 3/2 → s.im = v → ‖logDeriv riemannZeta s‖ ≤ C*T := by
  obtain ⟨B,hB,bnd⟩ := ShortPrimes.whole_strip_log
  let p := Real.log (14/13)
  have hp : 0 < p := Real.log_pos (by norm_num)
  refine ⟨12*B*(1+30/p),by positivity,?_⟩
  have lg := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (c := 1) zero_lt_one
  filter_upwards [eventually_ge_atTop (400:ℝ),lg,Real.tendsto_log_atTop.eventually_ge_atTop 1] with T ht hl hl₁
  let n := ⌊T⌋₊
  have hn : (n:ℝ) ≤ T := Nat.floor_le (by linarith)
  have hn' : T < (n:ℝ)+1 := Nat.lt_floor_add_one T
  obtain ⟨v,hv,hv',gap⟩ := near_height (n := n) (by linarith)
  let q := Real.log (400*((n:ℝ)+2)^2)
  let d := 1/(4*(1+6*q/p))
  have hq : 0 ≤ q := Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) n,sq_nonneg (n:ℝ)])
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd₁ : d ≤ 1 := by dsimp only [d]; rw [div_le_iff₀ (by positivity)]; nlinarith [div_nonneg (by positivity : (0:ℝ) ≤ 6*q) hp.le]
  have qt : q ≤ 5*Real.log T := by
    rw [show 5*Real.log T = Real.log (T^5) by simp [Real.log_pow]]
    apply Real.log_le_log (by positivity)
    have hh : (n:ℝ)+2 ≤ T^2 := by nlinarith [sq_nonneg (T-2)]
    calc
      _ ≤ T*(T^2)^2 := mul_le_mul ht (pow_le_pow_left₀ (by positivity) hh 2) (by positivity) (by linarith)
      _ = _ := by ring
  have lv : Real.log (v+2) ≤ 2*Real.log T := by
    rw [show 2*Real.log T = Real.log (T^2) by simp [Real.log_pow]]
    exact Real.log_le_log (by linarith) (by nlinarith [sq_nonneg (T-2)])
  refine ⟨v,by linarith,by linarith,?_,?_⟩
  · intro z hz eq
    have h := gap z hz
    rw [eq,abs_of_nonneg (by linarith : 0 ≤ v),sub_self,abs_zero] at h
    exact hd.not_ge h
  · intro z hr hr' hi
    have hab : |z.im|=v := hi ▸ abs_of_nonneg (by linarith)
    have h := bnd z d hr (by linarith) (by rw [hab]; linarith) hd hd₁ (by simpa only [hab] using gap)
    rw [hab] at h
    apply h.trans
    have qcap : 1+6*q/p ≤ (1+30/p)*Real.log T := by
      field_simp [hp]
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hl₁)]
    have lcap : 1+Real.log (v+2) ≤ 3*Real.log T := by linarith
    have hl' : Real.log T ^ 2 ≤ T := by
      simpa [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ T),abs_of_nonneg (sq_nonneg (Real.log T))] using hl
    dsimp only [d]
    rw [div_div_eq_mul_div,div_one]
    calc
      _ ≤ (B*(3*Real.log T))*(4*((1+30/p)*Real.log T)) := by gcongr
      _ = (12*B*(1+30/p))*Real.log T ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl' (by positivity)
end Levinson
