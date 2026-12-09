import ClassFormula

open NumberField Ideal Module
noncomputable section
namespace KroneckerClass
variable {K : Type*} [Field K] [NumberField K]

abbrev NormFiber (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  {I : Ideal (𝓞 K) // absNorm I = n}

private def principalNat (n : ℕ) : Ideal (𝓞 K) := span {(n:𝓞 K)}

omit [NumberField K] in
private theorem principal_coprime {m n : ℕ} (h : m.Coprime n) :
    principalNat (K := K) m ⊔ principalNat n = ⊤ := by
  obtain ⟨a,b,hab⟩ := h.cast (R := 𝓞 K)
  apply (Ideal.eq_top_iff_one _).mpr
  rw [← hab]
  exact add_mem (le_sup_left (α := Ideal (𝓞 K)) (Ideal.mul_mem_left _ _ (subset_span (Set.mem_singleton _))))
    (le_sup_right (α := Ideal (𝓞 K)) (Ideal.mul_mem_left _ _ (subset_span (Set.mem_singleton _))))

private theorem split_norm {m n : ℕ} (h : m.Coprime n) (I : NormFiber K (m*n)) :
    let A := I.val ⊔ principalNat m
    let B := I.val ⊔ principalNat n
    A*B = I.val ∧ absNorm A = m ∧ absNorm B = n := by
  let P := principalNat (K := K) m
  let Q := principalNat (K := K) n
  let A := I.val ⊔ P
  let B := I.val ⊔ Q
  have hpq : P ⊔ Q = ⊤ := principal_coprime h
  have hpq' : P*Q ≤ I.val := by
    change span _ * span _ ≤ _
    rw [span_singleton_mul_span_singleton, ← Nat.cast_mul]
    exact (span_singleton_le_iff_mem _).mpr (by simpa only [I.property] using I.val.absNorm_mem)
  have hab : A*B = I.val := by
    dsimp [A,B]
    rw [Ideal.sup_mul,Ideal.mul_sup,Ideal.mul_sup]
    apply le_antisymm
    · exact sup_le (sup_le mul_le_left mul_le_left) (sup_le mul_le_right hpq')
    · have he : I.val*Q ⊔ P*I.val = I.val := by
        rw [mul_comm P, ← Ideal.mul_sup, sup_comm Q, hpq, ← Ideal.one_eq_top,mul_one]
      nth_rw 1 [← he]
      exact sup_le (le_trans le_sup_right le_sup_left) (le_trans le_sup_left le_sup_right)
  have hn : absNorm A * absNorm B = m*n := by rw [← map_mul,hab,I.property]
  have divP : absNorm A ∣ m^finrank ℤ (𝓞 K) :=
    (absNorm_span_natCast (S := 𝓞 K) m) ▸ absNorm_dvd_absNorm_of_le (show P ≤ A from le_sup_right)
  have divQ : absNorm B ∣ n^finrank ℤ (𝓞 K) :=
    (absNorm_span_natCast (S := 𝓞 K) n) ▸ absNorm_dvd_absNorm_of_le (show Q ≤ B from le_sup_right)
  have hdA : absNorm A ∣ m := ((h.pow_left _).of_dvd_left divP).dvd_mul_right.mp
    (hn ▸ dvd_mul_right _ _)
  have hdB : absNorm B ∣ n := ((h.symm.pow_left _).of_dvd_left divQ).dvd_mul_left.mp
    (hn ▸ dvd_mul_left _ _)
  have hm : m ∣ absNorm A := ((h.pow_right _).of_dvd_right divQ).dvd_mul_right.mp (hn.symm ▸ dvd_mul_right _ _)
  have hnn : n ∣ absNorm B := ((h.symm.pow_right _).of_dvd_right divP).dvd_mul_left.mp (hn.symm ▸ dvd_mul_left _ _)
  exact ⟨hab,Nat.dvd_antisymm hdA hm,Nat.dvd_antisymm hdB hnn⟩

private theorem recover_left {m n : ℕ} (h : m.Coprime n) (I : NormFiber K m) (J : NormFiber K n) :
    I.val * J.val ⊔ principalNat m = I.val := by
  have hI : principalNat m ≤ I.val := (span_singleton_le_iff_mem _).mpr (by simpa only [I.property] using I.val.absNorm_mem)
  have hJ : principalNat n ≤ J.val := (span_singleton_le_iff_mem _).mpr (by simpa only [J.property] using J.val.absNorm_mem)
  have ht : J.val ⊔ principalNat m = ⊤ :=
    top_unique ((principal_coprime (K := K) h.symm).symm.le.trans (sup_le_sup_right hJ _))
  rw [Ideal.mul_sup_eq_of_coprime_right ht,sup_eq_left.mpr hI]

theorem ideal_count_mul {m n : ℕ} (h : m.Coprime n) :
    Nat.card (NormFiber K (m*n)) = Nat.card (NormFiber K m) * Nat.card (NormFiber K n) := by
  let e : NormFiber K m × NormFiber K n ≃ NormFiber K (m*n) :=
    { toFun := fun x ↦ ⟨x.1.val * x.2.val, by rw [map_mul,x.1.property,x.2.property]⟩
      invFun := fun I ↦ (⟨_,(split_norm h I).2.1⟩, ⟨_,(split_norm h I).2.2⟩)
      left_inv := fun x ↦ Prod.ext (Subtype.ext (recover_left h x.1 x.2))
        (Subtype.ext (by simpa [mul_comm x.1.val] using recover_left h.symm x.2 x.1))
      right_inv := fun I ↦ Subtype.ext (split_norm h I).1 }
  rw [← Nat.card_congr e, Nat.card_prod]
end KroneckerClass
