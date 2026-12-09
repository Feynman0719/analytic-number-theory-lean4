import NormProduct

open NumberField Module Ideal
namespace KroneckerClass
variable {K : Type*} [Field K] [NumberField K]

private theorem eq_of_dvd_norm {A B : Ideal (𝓞 K)} (hd : A ∣ B) (he : absNorm A = absNorm B)
    (hn : absNorm A ≠ 0) : A = B := by
  obtain ⟨C,rfl⟩ := hd
  rw [map_mul] at he
  have hc := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
    (show absNorm A*1 = absNorm A*absNorm C by simpa using he)
  rw [absNorm_eq_one_iff.mp hc.symm, ← Ideal.one_eq_top,mul_one]

theorem prime_norm_divisor_or_scalar (hK : finrank ℚ K = 2) (p : ℕ) (hp : p.Prime)
    (I : Ideal (𝓞 K)) (hn : p ∣ absNorm I) :
    (∃ A : NormFiber K p, A.val ∣ I) ∨ span {(p:𝓞 K)} ∣ I := by
  obtain ⟨P,hP,hu,hPI⟩ := exists_isMaximal_dvd_of_dvd_absNorm' hp I hn
  have hmem : (p:𝓞 K) ∈ P := by
    have h : (p:ℤ) ∈ P.under ℤ := by
      rw [hu]; exact subset_span (Set.mem_singleton _)
    change algebraMap ℤ (𝓞 K) (p:ℤ) ∈ P at h
    simpa using h
  have hPS : P ∣ span {(p:𝓞 K)} := Ideal.dvd_span_singleton.mpr hmem
  have hN : absNorm (span {(p:𝓞 K)}) = p^2 := by rw [absNorm_span_natCast,RingOfIntegers.rank,hK]
  obtain ⟨j,hj,hj'⟩ := (Nat.dvd_prime_pow hp).mp (hN ▸ map_dvd absNorm hPS)
  interval_cases j
  · exact False.elim (hP.ne_top (absNorm_eq_one_iff.mp (by simpa using hj')))
  · exact Or.inl ⟨⟨P,by simpa using hj'⟩,hPI⟩
  · exact Or.inr ((eq_of_dvd_norm hPS (hj'.trans hN.symm) (hj' ▸ pow_ne_zero _ hp.ne_zero)) ▸ hPI)

theorem card_multiples (A : Ideal (𝓞 K)) {a n k : ℕ} (hA : absNorm A = a)
    (ha : a ≠ 0) (hn : n = a*k) :
    Nat.card {I : NormFiber K n // A ∣ I.val} = Nat.card (NormFiber K k) := by
  let f (J : NormFiber K k) : {I : NormFiber K n // A ∣ I.val} :=
    ⟨⟨A*J.val,by rw [map_mul,hA,J.property,hn]⟩,dvd_mul_right _ _⟩
  have hA0 : A ≠ 0 := by intro h; subst A; simp at hA; omega
  apply (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · intro x y h
    apply Subtype.ext
    exact mul_left_cancel₀ hA0 (congrArg (fun t : {I : NormFiber K n // A ∣ I.val} ↦ t.val.val) h)
  · rintro ⟨I,hI⟩
    obtain ⟨J,hJ⟩ := hI
    have h := I.property
    rw [hJ,map_mul,hA,hn] at h
    exact ⟨⟨J,Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) h⟩,Subtype.ext (Subtype.ext hJ.symm)⟩

end KroneckerClass
