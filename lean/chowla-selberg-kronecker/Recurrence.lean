import LocalIdeals

open NumberField Module Ideal
namespace KroneckerClass
variable {K : Type*} [Field K] [NumberField K]
local notation "a[" n "]" => Nat.card (NormFiber K n)

private instance finiteFiber (n : ℕ) : Finite (NormFiber K n) :=
  (Ring.HasFiniteQuotients.finite_absNorm_eq n (S := 𝓞 K)).to_subtype

private theorem all_dvd_card {n : ℕ} (A : Ideal (𝓞 K)) (h : ∀ I : NormFiber K n, A ∣ I.val) :
    Nat.card {I : NormFiber K n // A ∣ I.val} = a[n] :=
  Nat.card_congr (Equiv.subtypeUnivEquiv h)

private theorem above_p {p : ℕ} (A : NormFiber K p) : A.val ∣ span {(p:𝓞 K)} :=
  Ideal.dvd_span_singleton.mpr (by simpa only [A.property] using A.val.absNorm_mem)

private theorem has_prime_divisor (hK : finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    (A : NormFiber K p) (n : ℕ) (I : NormFiber K (p*n)) :
    ∃ B : NormFiber K p, B.val ∣ I.val := by
  rcases prime_norm_divisor_or_scalar hK p hp I.val (by rw [I.property]; exact dvd_mul_right p n) with H|H
  · exact H
  · exact ⟨A,(above_p A).trans H⟩

theorem inert_step (hK : finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) (hz : a[p] = 0) (n : ℕ) :
    a[p^2*n] = a[n] := by
  let P := span {(p:𝓞 K)}
  have hP : absNorm P = p^2 := by dsimp [P]; rw [absNorm_span_natCast,RingOfIntegers.rank,hK]
  have hall (I : NormFiber K (p^2*n)) : P ∣ I.val := by
    have h : p ∣ absNorm I.val := by rw [I.property,pow_two,mul_assoc]; exact dvd_mul_right _ _
    rcases prime_norm_divisor_or_scalar hK p hp I.val h with ⟨A,_⟩|H
    · exact False.elim ((Nat.card_pos_iff.mpr ⟨⟨A⟩,inferInstance⟩).ne' hz)
    · exact H
  exact (all_dvd_card P hall).symm.trans (card_multiples P hP (pow_ne_zero _ hp.ne_zero) rfl)

theorem ramified_step (hK : finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) (hz : a[p] = 1) (n : ℕ) :
    a[p*n] = a[n] := by
  obtain ⟨A,hA⟩ := Nat.card_eq_one_iff_exists.mp hz
  have hall (I : NormFiber K (p*n)) : A.val ∣ I.val := by
    obtain ⟨B,hB⟩ := has_prime_divisor hK hp A n I
    exact hA B ▸ hB
  exact (all_dvd_card _ hall).symm.trans (card_multiples _ A.property hp.ne_zero rfl)

theorem split_step (hK : finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) (hz : a[p] = 2) (n : ℕ) :
    a[p^2*n] + a[n] = 2*a[p*n] := by
  classical
  obtain ⟨A,B,hne,hAB⟩ := Nat.card_eq_two_iff.mp hz
  let X := NormFiber K (p^2*n)
  let := Fintype.ofFinite X
  let SA := Finset.univ.filter (fun I : X ↦ A.val ∣ I.val)
  let SB : Finset X := Finset.univ.filter (fun I : X ↦ B.val ∣ I.val)
  have hU : SA ∪ SB = Finset.univ := by
    ext I
    have eqn : p^2*n = p*(p*n) := by ring
    obtain ⟨C,hC⟩ := has_prime_divisor hK hp A (p*n) ⟨I.val,I.property.trans eqn⟩
    have hm : C ∈ ({A,B} : Set (NormFiber K p)) := hAB ▸ Set.mem_univ C
    rcases hm with h|h
    · subst C; simp [SA,SB,hC]
    · change C = B at h; subst C; simp [SA,SB,hC]
  have hprime : Prime A.val := (irreducible_of_irreducible_absNorm
    (show Irreducible (absNorm A.val) by rw [A.property]; exact hp)).prime
  have ndvd : ¬ A.val ∣ B.val := by
    intro h
    obtain ⟨C,hC⟩ := h
    have h' := B.property
    rw [hC,map_mul,A.property] at h'
    have hc := absNorm_eq_one_iff.mp (Nat.eq_of_mul_eq_mul_left hp.pos
      (show p*absNorm C = p*1 by simpa using h'))
    exact hne (Subtype.ext (by rw [hC,hc,← Ideal.one_eq_top,mul_one]))
  have hI : SA ∩ SB = Finset.univ.filter (fun I : X ↦ A.val*B.val ∣ I.val) := by
    ext I
    simp only [SA,SB,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨ha,⟨c,hc⟩⟩
      rw [hc] at ha ⊢
      obtain ⟨e,he⟩ := (hprime.dvd_mul.mp ha).resolve_left ndvd
      exact ⟨e,by rw [he]; ring⟩
    · intro h
      exact ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩
  have hc (P : Ideal (𝓞 K)) {b k : ℕ} (hb : absNorm P = b) (hb0 : b ≠ 0) (hk : p^2*n = b*k) :
      (Finset.univ.filter (fun I : X ↦ P ∣ I.val)).card = a[k] := by
    rw [← card_multiples P hb hb0 hk, Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype _).symm
  have h := Finset.card_union_add_card_inter SA SB
  rw [hU,Finset.card_univ,← Nat.card_eq_fintype_card,hI,hc _ (by rw [map_mul,A.property,B.property,pow_two]) (pow_ne_zero 2 hp.ne_zero) rfl,
    show SA.card = a[p*n] from hc _ A.property hp.ne_zero (by ring),
    show SB.card = a[p*n] from hc _ B.property hp.ne_zero (by ring)] at h
  simpa only [two_mul] using h
end KroneckerClass
