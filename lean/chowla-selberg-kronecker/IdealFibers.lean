import Mathlib.NumberTheory.NumberField.DedekindZeta

open NumberField Ideal Submodule
open scoped nonZeroDivisors
namespace KroneckerClass
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

abbrev ClassIdeals (c : ClassGroup (𝓞 K)) := {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = c}

abbrev IdealPoints (J : (Ideal (𝓞 K))⁰) := {x : 𝓞 K // x ∈ J.val ∧ x ≠ 0}

private theorem principal_product {c : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}
    (hJ : ClassGroup.mk0 J = c⁻¹) (I : ClassIdeals c) :
    IsPrincipal (J.val * I.val.val) := by
  apply (ClassGroup.mk0_eq_one_iff (J*I.val).property).mp
  rw [map_mul,hJ,I.property,inv_mul_cancel]

private def gen {c : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}
    (hJ : ClassGroup.mk0 J = c⁻¹) (I : ClassIdeals c) : 𝓞 K :=
  (principal_product hJ I).generator

private theorem span_gen {c : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}
    (hJ : ClassGroup.mk0 J = c⁻¹) (I : ClassIdeals c) :
    Ideal.span {gen hJ I} = J.val*I.val.val :=
  @Ideal.span_singleton_generator _ _ _ (principal_product hJ I)

private theorem gen_ne_zero {c : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}
    (hJ : ClassGroup.mk0 J = c⁻¹) (I : ClassIdeals c) : gen hJ I ≠ 0 := by
  intro hz
  have h := span_gen hJ I
  rw [hz, Ideal.span_singleton_zero] at h
  exact nonZeroDivisors.coe_ne_zero (J*I.val) h.symm

private def parametrization {c : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}
    (hJ : ClassGroup.mk0 J = c⁻¹) (p : ClassIdeals c × (𝓞 K)ˣ) : IdealPoints J := by
  refine ⟨gen hJ p.1 * p.2, J.val.mul_mem_right _ ?_, mul_ne_zero (gen_ne_zero hJ _) p.2.ne_zero⟩
  apply Ideal.mul_le_left (I := J.val) (J := p.1.val.val)
  rw [← span_gen hJ]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem span_param {c : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}
    (hJ : ClassGroup.mk0 J = c⁻¹) (p : ClassIdeals c × (𝓞 K)ˣ) :
    Ideal.span {(parametrization hJ p).val} = J.val * p.1.val.val := by
  rw [← span_gen hJ p.1, Ideal.span_singleton_eq_span_singleton]
  exact (show Associated (gen hJ p.1) (gen hJ p.1 * ↑p.2) from ⟨p.2,rfl⟩).symm

theorem exists_ideal_point_equiv {c : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}
    (hJ : ClassGroup.mk0 J = c⁻¹) :
    ∃ e : (ClassIdeals c × (𝓞 K)ˣ) ≃ IdealPoints J,
      ∀ p, Ideal.span {(e p).val} = J.val*p.1.val.val := by
  classical
  refine ⟨Equiv.ofBijective (parametrization hJ) ⟨?_,?_⟩, span_param hJ⟩
  · rintro ⟨I,u⟩ ⟨I',v⟩ he
    have hs := congrArg (fun x : IdealPoints J ↦ Ideal.span {x.val}) he
    rw [span_param,span_param] at hs
    have hI : I = I' := by
      apply Subtype.ext
      apply mul_left_cancel (a := J)
      exact Subtype.ext hs
    subst I'
    have h := congrArg Subtype.val he
    have huv := mul_left_cancel₀ (gen_ne_zero hJ I) h
    exact Prod.ext rfl (Units.ext huv)
  · intro x
    obtain ⟨I,hI⟩ := (Ideal.dvd_span_singleton.mpr x.property.1)
    have hs : Ideal.span {x.val} ≠ 0 := by simpa using x.property.2
    have hi : I ≠ 0 := by rintro rfl; simp [hI] at hs
    let I' : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩
    have hP : IsPrincipal ((J*I').val) := by
      exact ⟨x.val,hI.symm⟩
    have hclass := (ClassGroup.mk0_eq_one_iff (J*I').property).mpr hP
    rw [map_mul,hJ, inv_mul_eq_one] at hclass
    let a : ClassIdeals c := ⟨I',hclass.symm⟩
    have hg : Ideal.span {gen hJ a} = Ideal.span {x.val} := (span_gen hJ a).trans hI.symm
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hg
    exact ⟨⟨a,u⟩, Subtype.ext hu⟩
end
end KroneckerClass
