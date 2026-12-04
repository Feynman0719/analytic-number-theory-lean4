import Mellin
import Gram

noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory
open scoped ComplexConjugate
namespace MR2016

def vkError (a C U b : ℝ) : ℝ :=
  let d := a/vkDen U
  let M := d⁻¹+stripBound C U
  ((Real.exp ((1-d)^2+b*(1-d))*M)*Real.sqrt Real.pi +
    2*(Real.exp (4+b*2-U^2/4)*M)*(1+d) +
    (Real.exp (4+b*2-U^2/8)*mass)*Real.sqrt (Real.pi/(1/2))) / ‖gaussConst‖
def residue (b u : ℝ) : ℂ := 2*(Real.pi:ℂ)*kernel b u 1 / gaussConst
def poleSize (b : ℝ) := 2*Real.pi*Real.exp (1+b)/‖gaussConst‖
lemma residue_norm (b u : ℝ) : ‖residue b u‖ = poleSize b*Real.exp (-u^2) := by
  have h := kernel_norm 1 0 b u
  change ‖kernel b u 1‖ = _ at h
  simp only [zero_add,one_pow,mul_one] at h
  simp [residue,poleSize,h,abs_of_pos Real.pi_pos]
  ring
lemma residue_error : ∃ a C : ℝ, 0<a ∧ a≤1/8 ∧ 0<C ∧
    ∀ U b u : ℝ, 1≤U → 0≤b → |u|≤U/2 → ‖smoothSum b u-residue b u‖ ≤ vkError a C U b := by
  obtain ⟨a,C,ha,h8,hC,e⟩ := smooth_vk
  refine ⟨a,C,ha,h8,hC,fun U b u hU hb hu => ?_⟩
  have hz : 0<‖gaussConst‖ := norm_pos_iff.mpr gauss_ne
  rw [vkError,le_div_iff₀ hz,← norm_mul]
  convert e U b u hU hb hu using 2
  dsimp [residue]; field_simp [gauss_ne]

private def heat (t x : ℝ) := Real.exp 1*Real.exp (-(1/2:ℝ)*(x+(-t))^2)
private lemma heat_int (t : ℝ) : Integrable (heat t) :=
  ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).comp_add_right (-t)).const_mul _
def rowConst := Real.exp 1*Real.sqrt (Real.pi/(1/2))
theorem gaussian_row (S : Finset ℝ) (sep : ∀ v ∈ S, ∀ w ∈ S, v≠w → 1≤|v-w|) (t : ℝ) :
    ∑ v ∈ S, Real.exp (-(t-v)^2) ≤ rowConst := by
  let J := fun v : ℝ => Ioc v (v+1)
  have dis : (S : Set ℝ).PairwiseDisjoint J := by
    intro v hv w hw hn
    apply Set.disjoint_left.mpr
    intro x hx hy
    change v < x ∧ x ≤ v+1 at hx
    change w < x ∧ x ≤ w+1 at hy
    rcases le_abs.mp (sep v hv w hw hn) with h|h <;> linarith
  have h (v : ℝ) : Real.exp (-(t-v)^2) ≤ ∫ x in J v, heat t x := by
    have hv : v ≤ v+1 := by linarith
    rw [show J v = Ioc v (v+1) from rfl,← intervalIntegral.integral_of_le hv]
    calc
      _ = ∫ _ in v..v+1, Real.exp (-(t-v)^2) := by simp
      _ ≤ _ := intervalIntegral.integral_mono_on hv intervalIntegrable_const
        (heat_int t).intervalIntegrable (fun x hx => by
          unfold heat; rw [←Real.exp_add,Real.exp_le_exp]
          have h1 : (x-v)^2 ≤ 1^2 := sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2])
          nlinarith [sq_nonneg ((x-v)+(t-v))])
  calc
    _ ≤ _ := Finset.sum_le_sum fun v (_ : v ∈ S) => h v
    _ = ∫ x in ⋃ v ∈ S, J v, heat t x := (integral_biUnion_finset S
      (fun _ _ => measurableSet_Ioc) dis (fun _ _ => (heat_int t).integrableOn)).symm
    _ ≤ ∫ x, heat t x := setIntegral_le_integral (heat_int t) (ae_of_all _ fun _ => by unfold heat; positivity)
    _ = _ := by
      unfold heat rowConst
      rw [integral_const_mul,integral_add_right_eq_self (fun x : ℝ => Real.exp (-(1/2:ℝ)*x^2)) (-t),integral_gaussian]

/-- Real symmetric nonnegative kernels on a finite set satisfy the Schur row estimate. -/
private lemma schur (S : Finset ℝ) (c : ℝ → ℂ) (K : ℝ → ℝ → ℝ) (R : ℝ)
    (pos : ∀ t v, 0 ≤ K t v) (sym : ∀ t v, K t v = K v t)
    (row : ∀ t ∈ S, ∑ v ∈ S, K t v ≤ R) :
    ∑ t ∈ S, ∑ v ∈ S, ‖c t‖*‖c v‖*K t v ≤ (∑ t ∈ S, ‖c t‖^2)*R := by
  let A := ∑ t ∈ S, ∑ v ∈ S, ‖c t‖^2*K t v
  have e : (∑ t ∈ S, ∑ v ∈ S, ‖c v‖^2*K t v) = A := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ =>
      congrArg (‖c v‖^2 * ·) (sym t v)
  have bound : A ≤ (∑ t ∈ S, ‖c t‖^2)*R := by
    simp only [A,←Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (row t ht) (sq_nonneg _)
  have h : (∑ t ∈ S, ∑ v ∈ S, (2:ℝ)*(‖c t‖*‖c v‖*K t v)) ≤
      ∑ t ∈ S, ∑ v ∈ S, (‖c t‖^2*K t v+‖c v‖^2*K t v) :=
    Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun v _ => by
      nlinarith [mul_nonneg (sq_nonneg (‖c t‖-‖c v‖)) (pos t v)]
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,e] at h
  have idA : (∑ t ∈ S, ‖c t‖^2 * ∑ v ∈ S, K t v) = A := by simp only [A,Finset.mul_sum]
  rw [idA] at h
  linarith

/-- Prime-supported dual Halász inequality with the actual VK error retained. -/
theorem prime_halasz_dual : ∃ a C : ℝ, 0<a ∧ a≤1/8 ∧ 0<C ∧
    ∀ (U b : ℝ), 1≤U → 0≤b → ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
    ∀ (S : Finset ℝ), (∀ t ∈ S, ∀ v ∈ S, |t-v|≤U/2) →
    (∀ t ∈ S, ∀ v ∈ S, t≠v → 1≤|t-v|) → ∀ c : ℝ → ℂ,
    ∑ p ∈ P, (Real.log p*Real.exp (-(b-Real.log p)^2/4))*‖dual S c p‖^2 ≤
      (∑ t ∈ S, ‖c t‖^2)*(poleSize b*rowConst+S.card*vkError a C U b) := by
  obtain ⟨a,C,ha,h8,hC,est⟩ := residue_error
  refine ⟨a,C,ha,h8,hC,?_⟩
  intro U b hU hb P hp S diam sep c
  let E := vkError a C U b
  let K := fun t v : ℝ => poleSize b*Real.exp (-(t-v)^2)+E
  have hE : 0≤E := (norm_nonneg _).trans (est U b 0 hU hb (by rw [abs_zero]; linarith))
  have hB : 0≤poleSize b := by unfold poleSize; positivity
  have pos (t v : ℝ) : 0≤K t v := add_nonneg (mul_nonneg hB (Real.exp_pos _).le) hE
  have sym (t v : ℝ) : K t v=K v t := by dsimp [K]; rw [show (t-v)^2=(v-t)^2 by ring]
  have row (t : ℝ) (_ : t ∈ S) : ∑ v ∈ S, K t v ≤ poleSize b*rowConst+S.card*E := by
    simp only [K,Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_const,nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (gaussian_row S sep t) hB) le_rfl
  apply (prime_gram b P hp S c).trans
  apply le_trans _ (schur S c K _ pos sym row)
  apply Finset.sum_le_sum
  intro t ht
  apply Finset.sum_le_sum
  intro v hv
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have tri := norm_add_le (smoothSum b (t-v)-residue b (t-v)) (residue b (t-v))
  rw [sub_add_cancel] at tri
  exact tri.trans (by dsimp [K,E]; rw [residue_norm]; linarith [est U b (t-v) hU hb (diam t ht v hv)])

end MR2016
