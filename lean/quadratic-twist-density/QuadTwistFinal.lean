import QuadTwistCells
import QuadTwistL2Tail
import QuadTwistThreeLines
import QuadTwistPV
import QuadTwistThetaMean
import QuadTwistBridge
import QuadTwistZeroDetect

open Finset Filter DirichletCharacter QuadTwist
namespace QuadTwistFinal
noncomputable section
open scoped Classical

/-- A zero of the actual product character, at level N*d. -/
def HasTwistZero {N : ℕ} [NeZero N] (H h : ℝ) (d : ℕ) : Prop :=
  ∃ hd : d ≠ 0, letI : NeZero d := ⟨hd⟩
    ∃ (ξ : DirichletCharacter ℂ N) (ρ : ℂ), 1/2+h ≤ ρ.re ∧ |ρ.im| ≤ H ∧
      (quadTwist ξ d).LFunction ρ = 0

def badDiscriminants {N : ℕ} [NeZero N] (a : ZMod N) (H h : ℝ) (X : ℕ) : Finset ℕ :=
  (Finset.Ioc 1 X).filter fun d ↦ Odd d ∧ Squarefree d ∧ (d:ZMod N)=a ∧ HasTwistZero (N:=N) H h d

private abbrev Label (N : ℕ) := Fin (N+1) × DirichletCharacter ℂ N × Fin 8 × Fin 2

private def familyCell {N : ℕ} [NeZero N] (i : Label N) (H h : ℝ) (X : ℕ) :=
  cell i.2.1 i.2.2.1 i.2.2.2 H h X

private theorem reduction {N r v : ℕ} [NeZero N] [NeZero r] [NeZero v] (hr : r ∣ N)
    (hc : v.Coprime N) (ho : Odd v) (hs : Squarefree v) (hv : 1 < v)
    {H h : ℝ} (hh : 0 < h) (hz : HasTwistZero (N:=N) H h (r*v)) {X : ℕ} (hx : v ≤ X) :
    ∃ (A : DirichletCharacter ℂ N) (k : Fin 8) (j : Fin 2), v ∈ cell A k j H h X := by
  obtain ⟨_,ξ,ρ,hρ,hi,hzero⟩ := hz
  let A := baseChar hr ξ
  let M := A.conductor
  let : NeZero M := ⟨A.conductor_ne_zero⟩
  let P := productChar A.primitiveCharacter (jacobiChar v)
  have hc' : M.Coprime v := (hc.coprime_dvd_right A.conductor_dvd_level).symm
  have hp : P.IsPrimitive := productChar_primitive A.primitiveCharacter_isPrimitive
    (jacobiChar_primitive ho hs) hc'
  have hM : 0 < M := NeZero.pos _
  have hn : P ≠ 1 := by
    intro he
    have e := (P.eq_one_iff_conductor_eq_one.mp he)
    rw [show P.conductor = M*v from hp] at e
    have := Nat.le_mul_of_pos_left v hM
    omega
  rw [split_lift hr ξ] at hzero
  have hP : P.LFunction ρ = 0 := zero_of_lift _ hn (by linarith) hzero
  have hRe : ρ.re ≤ 2 := by
    have := fun (he : 1 ≤ ρ.re) ↦ P.LFunction_ne_zero_of_one_le_re (.inl hn) he hP
    exact (lt_of_not_ge this).le.trans (by norm_num)
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, P (-1) = (-1:ℂ)^j.val := by
    rcases P.even_or_odd with he|he
    · exact ⟨0,by simpa [DirichletCharacter.Even] using he⟩
    · exact ⟨1,by simpa [DirichletCharacter.Odd] using he⟩
  have eu : denom v = v := max_eq_right (by omega)
  refine ⟨A,⟨v%8,Nat.mod_lt _ (by decide)⟩,j,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hv,hx⟩,ho,rfl,?_⟩⟩
  unfold cellChar
  generalize_proofs p₁ p₂
  revert p₁ p₂
  rw [eu]
  intro _ _
  exact ⟨hp,hn,hj,ρ,hρ,hRe,hi,hP⟩

private theorem cover {N : ℕ} [NeZero N] (a : ZMod N) (H : ℝ) {h : ℝ} (hh : 0 < h) (X : ℕ) :
    badDiscriminants a H h X ⊆ Finset.Ioc 0 N ∪
      Finset.univ.biUnion (fun i : Label N ↦ (familyCell i H h X).image (i.1.val * ·)) := by
  intro d hd
  obtain ⟨hi,ho,hs,_,hz⟩ := Finset.mem_filter.mp hd
  have hx := Finset.mem_Ioc.mp hi
  let r := d.gcd N
  let v := d/r
  have hr : r ∣ N := Nat.gcd_dvd_right .. 
  have hrd : r ∣ d := Nat.gcd_dvd_left ..
  have hrv : r*v = d := Nat.mul_div_cancel' hrd
  have hr₀ : 0 < r := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have hv₀ : 0 < v := Nat.div_pos (Nat.le_of_dvd ho.pos hrd) hr₀
  have hRN := Nat.le_of_dvd (NeZero.pos N) hr
  rcases eq_or_ne v 1 with he | he
  · apply Finset.mem_union_left
    rw [he,mul_one] at hrv
    exact Finset.mem_Ioc.mpr ⟨ho.pos,by omega⟩
  · let : NeZero r := ⟨hr₀.ne'⟩
    let : NeZero v := ⟨hv₀.ne'⟩
    have ho' : Odd v := (Nat.odd_mul.mp (hrv.symm ▸ ho)).2
    have hs' := hs.squarefree_of_dvd (show v ∣ d from hrv ▸ dvd_mul_left v r)
    obtain ⟨A,k,j,hmem⟩ := reduction (r:=r) (v:=v) hr (Nat.coprime_div_gcd_of_squarefree hs) ho' hs'
      (show 1 < v by omega) hh (hrv.symm ▸ hz) (Nat.le_trans (Nat.div_le_self d r) hx.2)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(⟨r,by omega⟩,A,k,j),Finset.mem_univ _,Finset.mem_image.mpr ⟨v,hmem,hrv⟩⟩)

/-- Uniform in every residue class, including nonunits. The threshold is uniform in a. -/
theorem card_bad_quadTwist_le (N : ℕ) [NeZero N] (H : ℝ) (_hH : 0 ≤ H)
    {h η : ℝ} (hh : 0 < h) (hh' : h < 1/2) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ a : ZMod N,
      ((badDiscriminants a H h X).card:ℝ) ≤ C*(X:ℝ)^(1-h/(3-2*h)+η) := by
  let e := 1-h/(3-2*h)+η
  have he : 0 ≤ e := by
    have : h/(3-2*h) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    dsimp [e]; linarith
  have HB (i : Label N) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop,
      ((familyCell i H h X).card:ℝ) ≤ K*(X:ℝ)^e := cell_bound _ _ _ H hh hh' hη
  choose K hK hbound using HB
  refine ⟨(N:ℝ)+(∑ i, K i),add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ hK i),?_⟩
  filter_upwards [Filter.eventually_all.mpr hbound,eventually_ge_atTop (1:ℕ)] with X hX hx
  intro a
  have hcard : (badDiscriminants a H h X).card ≤ N + ∑ i : Label N, (familyCell i H h X).card := by
    apply (Finset.card_le_card (cover a H hh X)).trans
    apply (Finset.card_union_le _ _).trans
    rw [Nat.card_Ioc,Nat.sub_zero]
    apply Nat.add_le_add_left
    exact (Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun i _ ↦ Finset.card_image_le))
  have hpow : 1 ≤ (X:ℝ)^e := Real.one_le_rpow (by exact_mod_cast hx) he
  calc
    _ ≤ (N:ℝ) + ∑ i : Label N, ((familyCell i H h X).card:ℝ) := by exact_mod_cast hcard
    _ ≤ (N:ℝ)*(X:ℝ)^e + ∑ i, K i*(X:ℝ)^e :=
      add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) hpow) (Finset.sum_le_sum (fun i _ ↦ hX i))
    _ = _ := by rw [← Finset.sum_mul,← add_mul]

end
end QuadTwistFinal

#print axioms QuadTwistFinal.productChar_primitive
#print axioms QuadTwistFinal.split_lift
#print axioms QuadTwistFinal.zero_of_lift
#print axioms QuadTwistFinal.reciprocal
#print axioms QuadTwistFinal.tail_eq_signed
#print axioms QuadTwistFinal.cell_bound
#print axioms QuadTwistFinal.card_bad_quadTwist_le
