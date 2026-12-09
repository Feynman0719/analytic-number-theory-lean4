import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import QuadTwistPV

namespace QuadTwist
noncomputable section
open Real Nat Set
private abbrev Pair := ℕ+ × ℕ+
def diagonal (z : ℕ+ × ℕ+) := IsSquare (ordCompl[2] ((z.1:ℕ)*(z.2:ℕ)))

private theorem decompose (n : ℕ+) : ∃ d a : ℕ+,
    (a:ℕ)^2*(d:ℕ) = ordCompl[2] (n:ℕ) ∧ Squarefree (d:ℕ) := by
  obtain ⟨d,a,hd,ha,H,hs⟩ := Nat.sq_mul_squarefree_of_pos (Nat.ordCompl_pos 2 n.ne_zero)
  exact ⟨⟨d,hd⟩,⟨a,ha⟩,H,hs⟩
private def d (n : ℕ+) := (decompose n).choose
private def a (n : ℕ+) := (decompose n).choose_spec.choose
private theorem parts (n : ℕ+) :
    (a n : ℕ)^2*(d n : ℕ) = ordCompl[2] (n:ℕ) ∧ Squarefree (d n : ℕ) :=
  (decompose n).choose_spec.choose_spec
private def e (n : ℕ+) := (n:ℕ).factorization 2
private theorem reconstruct (n : ℕ+) : (n:ℕ) = 2^(e n)*(a n : ℕ)^2*(d n : ℕ) := by
  rw [mul_assoc, (parts n).1]; exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm

private theorem common (n m : ℕ+) (h : diagonal (n,m)) : d n = d m := by
  change IsSquare (ordCompl[2] ((n:ℕ)*(m:ℕ))) at h
  rw [Nat.ordCompl_mul, ← (parts n).1, ← (parts m).1] at h
  have H := Nat.isSquare_iff_even_factorization.mp h
  have hprod : IsSquare ((d n:ℕ)*(d m:ℕ)) := by
    apply Nat.isSquare_iff_even_factorization.mpr
    intro p hp
    specialize H p hp
    simp (disch := first | positivity | exact PNat.ne_zero _) only [Nat.factorization_mul, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at H ⊢
    rw [Nat.even_iff] at H ⊢
    omega
  exact Subtype.ext (associated_iff_eq.mp ((parts n).2.associated_of_isSquare_mul (parts m).2 hprod))

private abbrev Code := (ℕ × ℕ) × (ℕ+ × Pair)
private def encode (z : {z : Pair // diagonal z}) : Code :=
  ((e z.val.1,e z.val.2),d z.val.1,a z.val.1,a z.val.2)
private theorem encode_inj : Function.Injective encode := by
  intro x y h
  have he₁ := congrArg (fun z : Code ↦ z.1.1) h
  have he₂ := congrArg (fun z : Code ↦ z.1.2) h
  have hd := congrArg (fun z : Code ↦ z.2.1) h
  have ha₁ := congrArg (fun z : Code ↦ z.2.2.1) h
  have ha₂ := congrArg (fun z : Code ↦ z.2.2.2) h
  dsimp [encode] at he₁ he₂ hd ha₁ ha₂
  apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
  · change (x.val.1:ℕ) = (y.val.1:ℕ)
    rw [reconstruct x.val.1,reconstruct y.val.1,he₁,ha₁,hd]
  · change (x.val.2:ℕ) = (y.val.2:ℕ)
    rw [reconstruct x.val.2,reconstruct y.val.2,he₂,ha₂, ← common _ _ x.property,
      ← common _ _ y.property, hd]

/-- The common squarefree part leaves three convergent p-series and two geometric series. -/
theorem summable_square_pairs {b : ℝ} (hb : 1/2 < b) :
    Summable ({z : Pair | diagonal z}.indicator (fun z ↦ ((z.1:ℝ)*(z.2:ℝ))^(-b))) := by
  let g (k : ℕ) := ((2:ℝ)^(-b))^k
  let w (k : ℕ+) := (k:ℝ)^(-2*b)
  have hg : Summable g := summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hw : Summable w := summable_pnat_iff_summable_nat.mpr
    (Real.summable_nat_rpow.mpr (by linarith))
  have hg₀ : 0 ≤ g := fun k ↦ by dsimp [g]; positivity
  have hw₀ : 0 ≤ w := fun k ↦ by dsimp [w]; positivity
  have hgg := hg.mul_of_nonneg hg hg₀ hg₀
  have hww := hw.mul_of_nonneg hw hw₀ hw₀
  have hwww := hw.mul_of_nonneg hww hw₀ (fun z ↦ mul_nonneg (hw₀ _) (hw₀ _))
  have Hall := hgg.mul_of_nonneg hwww (fun z ↦ mul_nonneg (hg₀ _) (hg₀ _))
    (fun z ↦ mul_nonneg (hw₀ _) (mul_nonneg (hw₀ _) (hw₀ _)))
  apply summable_subtype_iff_indicator.mp
  apply (Hall.comp_injective encode_inj).congr
  intro z
  dsimp [Function.comp,encode,g,w]
  have cast_recon (n : ℕ+) : (n:ℝ) = 2^(e n)*(a n:ℝ)^2*(d n:ℝ) := by
    exact_mod_cast reconstruct n
  conv_rhs => rw [cast_recon z.val.1, cast_recon z.val.2, ← common _ _ z.property]
  simp (disch := positivity) only [Real.mul_rpow,
    ← Real.rpow_natCast_mul, ← Real.rpow_mul_natCast,
    Nat.cast_ofNat]
  have hd (n : ℕ+) : (n:ℝ)^(-2*b) = (n:ℝ)^(-b)*(n:ℝ)^(-b) := by
    rw [← Real.rpow_add (by exact_mod_cast n.pos)]; congr 1; ring
  rw [hd (d z.val.1)]
  ring_nf

end
end QuadTwist

open MeasureTheory Set Real Finset
open scoped NumberTheorySymbols

namespace QuadTwist
noncomputable section

def gaussianMonomial (j : Fin 2) (x : ℝ) := x ^ j.val * exp (-π*x^2)

def thetaSeries (j : Fin 2) (c : ℕ → ℂ) (u : ℝ) : ℂ :=
  (√u : ℝ) * ∑' n : ℕ+, c n * (gaussianMonomial j ((n : ℝ)*u) : ℝ)

private theorem gaussian_bound (j : Fin 2) {x : ℝ} (hx : 0 < x) :
    |gaussianMonomial j x| ≤ 1 / x^2 := by
  have ht : 0 ≤ π*x^2/2 := by positivity
  have h₁ : x^2 ≤ exp (π*x^2/2) := by
    have := Real.add_one_le_exp (π*x^2/2)
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.two_le_pi) (sq_nonneg x)]
  have hj : x ^ j.val ≤ exp (π*x^2/2) := by
    fin_cases j <;> simp
    · exact ht
    · nlinarith [sq_nonneg (x-1), Real.one_le_exp ht]
  rw [gaussianMonomial, abs_of_nonneg (by positivity), neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hx)).2
  rw [one_mul, show π*x^2 = π*x^2/2 + π*x^2/2 by ring, Real.exp_add]
  exact mul_le_mul hj h₁ (sq_nonneg _) (Real.exp_pos _).le

private def weight (n : ℕ+) := 1 / (n : ℝ)^2

private theorem weight_sum : Summable weight :=
  summable_pnat_iff_summable_nat.mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

private theorem term_bound (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    (n : ℕ+) {u : ℝ} (hu : 0 < u) :
    ‖c n * (gaussianMonomial j ((n : ℝ)*u) : ℝ)‖ ≤ weight n * (1/u^2) := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ 1 * (1 / ((n : ℝ)*u)^2) := mul_le_mul (hc _) (gaussian_bound j (mul_pos hn hu))
      (abs_nonneg _) zero_le_one
    _ = _ := by simp [weight, mul_pow, mul_comm]

theorem integrableOn_norm_thetaSeries_div (j : Fin 2) {c : ℕ → ℂ}
    (hc : ∀ n, ‖c n‖ ≤ 1) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u ↦ ‖thetaSeries j c u‖ / u) (Ioi a) := by
  let f (n : ℕ+) (u : ℝ) : ℂ := c n * (gaussianMonomial j ((n : ℝ)*u) : ℝ)
  have hcont : ContinuousOn (fun u ↦ ∑' n, f n u) (Ioi a) := by
    apply continuousOn_tsum (fun n ↦ ?_) (weight_sum.mul_right (1/a^2))
    · intro n u hu
      exact (term_bound j hc n (ha.trans hu)).trans (by
        dsimp [weight]; gcongr; exact le_of_lt hu)
    · unfold f gaussianMonomial
      fun_prop
  have hmeas : ContinuousOn (fun u ↦ ‖thetaSeries j c u‖ / u) (Ioi a) := by
    apply ContinuousOn.div _ continuousOn_id (fun u hu ↦ (ha.trans hu).ne')
    exact ((Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn.mul hcont).norm
  apply Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) ha).const_mul
    ((∑' n, weight n) / √a)) (hmeas.aestronglyMeasurable measurableSet_Ioi)
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro u hu
  have h := ha.trans hu
  have hs := weight_sum.mul_right (1/u^2)
  have hn := hs.of_nonneg_of_le (fun n ↦ norm_nonneg (f n u)) (fun n ↦ term_bound j hc n h)
  have hb := (norm_tsum_le_tsum_norm hn).trans (hn.tsum_mono hs (fun n ↦ term_bound j hc n h))
  rw [tsum_mul_right] at hb
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) h.le), thetaSeries,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
  change √u * ‖∑' n, f n u‖ / u ≤ _
  rw [show (-2:ℝ) = -(2:ℕ) by norm_num, Real.rpow_neg h.le, Real.rpow_natCast]
  calc
    _ ≤ √u * ((∑' n, weight n) * (1/u^2)) / u := by gcongr
    _ = ((∑' n, weight n) / √u) * (u^2)⁻¹ := by
      field_simp [h.ne', (sqrt_pos.2 h).ne']; rw [Real.sq_sqrt h.le]; ring
    _ ≤ _ := by gcongr <;> first | exact tsum_nonneg (fun n ↦ by dsimp [weight]; positivity) | exact le_of_lt hu

/-- Gaussian decay with any prescribed positive power. -/
theorem gaussian_power_bound (j : Fin 2) {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : 0 < x) :
    |gaussianMonomial j x| ≤ exp ((b+j.val)^2) * x^(-b) := by
  have hlog := Real.log_le_sub_one_of_pos hx
  have hd : 0 ≤ b+(j.val:ℝ) := by positivity
  have hpi := mul_nonneg (sub_nonneg.mpr Real.two_le_pi) (sq_nonneg x)
  have H : (j.val:ℝ)*log x - π*x^2 ≤ (b+j.val)^2 + log x*(-b) := by
    nlinarith [mul_nonneg hd (by linarith : 0 ≤ x-log x), sq_nonneg (x-(b+j.val))]
  rw [gaussianMonomial, abs_of_nonneg (by positivity), ← Real.rpow_natCast,
    Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [H, mul_comm (log x) (j.val:ℝ)]

theorem summable_theta_terms (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    {u : ℝ} (hu : 0 < u) :
    Summable (fun n : ℕ+ ↦ c n * (gaussianMonomial j ((n:ℝ)*u) : ℝ)) :=
  Summable.of_norm ((weight_sum.mul_right (1/u^2)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun n ↦ term_bound j hc n hu))

end
end QuadTwist

open MeasureTheory Set Finset
namespace QuadTwist

noncomputable def signedTheta (j : Fin 2) (s : ℤ) (α : ℕ → ℂ) (v : ℕ) (u : ℝ) : ℂ :=
  thetaSeries j (fun n ↦ α n * (jacobiSym (s*v) (ordCompl[2] n) : ℂ)) u

private theorem norm_sym_le (s : ℤ) (n : ℕ) : ‖(jacobiSym s n : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy s n with h|h|h <;> simp [h]

theorem integrableOn_signedTheta (j : Fin 2) (s : ℤ) (α : ℕ → ℂ)
    (hα : ∀ n, ‖α n‖ ≤ 1) (v : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u ↦ ‖signedTheta j s α v u‖ / u) (Set.Ioi a) := by
  apply integrableOn_norm_thetaSeries_div _ _ ha
  intro n
  rw [norm_mul]
  simpa using mul_le_mul (hα n) (norm_sym_le _ _) (norm_nonneg _) zero_le_one

end QuadTwist

open Finset Real Filter Complex
open scoped Topology BigOperators ComplexConjugate
namespace QuadTwist
noncomputable section
private abbrev P := ℕ+ × ℕ+
private def number (nm : P) : ℝ := (nm.1:ℝ)*(nm.2:ℝ)
private def symbol (v : ℤ) (n : ℕ+) : ℂ := jacobiSym v (ordCompl[2] (n:ℕ))
private def denom (z : P) := ordCompl[2] ((z.1:ℕ)*(z.2:ℕ))
private def kernel (s : ℤ) (V : Finset ℕ) (nm : P) : ℂ :=
  ∑ v ∈ V, (jacobiSym (s*v) (denom nm) : ℂ)
private theorem symbol_pair (v : ℤ) (n m : ℕ+) :
    symbol v n * conj (symbol v m) = (jacobiSym v (denom (n,m)) : ℂ) := by
  dsimp [symbol,denom]
  rw [Nat.ordCompl_mul, jacobiSym.mul_right' _ (Nat.ordCompl_pos 2 n.ne_zero).ne'
    (Nat.ordCompl_pos 2 m.ne_zero).ne', Int.cast_mul]; simp

private theorem finite_moment (s : ℤ) (V : Finset ℕ) (U : Finset ℕ+) (c : ℕ+ → ℂ) :
    ∑ v ∈ V, ‖∑ n ∈ U, c n * symbol (s*v) n‖^2 ≤
    ∑ nm ∈ U ×ˢ U, ‖c nm.1‖ * ‖c nm.2‖ * ‖kernel s V nm‖ := by
  let A (v : ℕ) := ∑ n ∈ U, c n * symbol (s*v) n
  have E (v : ℕ) : ((‖A v‖^2 : ℝ) : ℂ) = ∑ nm ∈ U ×ˢ U,
      (c nm.1 * conj (c nm.2)) * (jacobiSym (s*v) (denom nm) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_product]
    dsimp [A]; rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _
    rw [map_mul, ← symbol_pair]; ring
  have eq : ((∑ v ∈ V, ‖A v‖^2 : ℝ):ℂ) =
      ∑ nm ∈ U ×ˢ U, (c nm.1*conj (c nm.2))*kernel s V nm := by
    rw [Complex.ofReal_sum]; simp_rw [E]; rw [Finset.sum_comm]; simp [kernel, Finset.mul_sum]
  calc
    _ = ‖((∑ v ∈ V, ‖A v‖^2 : ℝ):ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    _ ≤ _ := by rw [eq]; apply norm_sum_le_of_le; intro nm _; simp

private def D (b : ℝ) (j : Fin 2) := Real.exp ((b+j.val)^2)
private theorem weight_pair {b u : ℝ} (hb : 0<b) (hu : 0<u) (j : Fin 2)
    (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1) (nm : P) :
    let c (n : ℕ+) := α n * (gaussianMonomial j ((n:ℝ)*u) : ℝ)
    ‖c nm.1‖ * ‖c nm.2‖ ≤ D b j ^ 2 * number nm ^ (-b) * u ^ (-2*b) := by
  have H (n : ℕ+) :
      ‖α n * (gaussianMonomial j ((n:ℝ)*u) : ℝ)‖ ≤ D b j * ((n:ℝ)^(-b)*u^(-b)) := by
    have hn : (0:ℝ)<n := by exact_mod_cast n.pos
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Real.mul_rpow hn.le hu.le]
    exact (mul_le_mul_of_nonneg_right (hα _) (abs_nonneg _)).trans
      (by simpa [D] using gaussian_power_bound j hb (mul_pos hn hu))
  apply (mul_le_mul (H nm.1) (H nm.2) (norm_nonneg _) (by dsimp [D]; positivity)).trans_eq
  dsimp [number]
  rw [Real.mul_rpow (by positivity) (by positivity), show -2*b = -b + -b by ring, Real.rpow_add hu]
  ring

private def major (j : Fin 2) (η : ℝ) (z : P) :=
    D (1/2+η) j ^ 2 * ({nm | diagonal nm} : Set P).indicator
      (fun nm ↦ number nm ^ (-(1/2+η))) z +
    (1+(η/2)⁻¹)*D (3/2+η) j ^ 2 * number z ^ (-1-η/2)

private theorem major_nonneg (j : Fin 2) {η : ℝ} (hη : 0<η) (z : P) : 0 ≤ major j η z := by
  unfold major
  apply add_nonneg
  · apply mul_nonneg (sq_nonneg _); apply Set.indicator_nonneg; intro nm _
    exact Real.rpow_nonneg (by dsimp [number]; positivity) _
  · dsimp [number]; positivity

private theorem major_summable (j : Fin 2) {η : ℝ} (hη : 0<η) : Summable (major j η) := by
  have hs : Summable (fun n : ℕ+ ↦ (n:ℝ)^(-1-η/2)) :=
    summable_pnat_iff_summable_nat.mpr (Real.summable_nat_rpow.mpr (by linarith))
  have HP := hs.mul_of_nonneg hs (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have H' : Summable (fun z : P ↦ number z ^ (-1-η/2)) := HP.congr fun z ↦
    (Real.mul_rpow (x := (z.1:ℝ)) (y := (z.2:ℝ)) (by positivity) (by positivity)).symm
  exact ((summable_square_pairs (b := 1/2+η) (by linarith)).mul_left _).add (H'.mul_left _)

private theorem pair_estimate (j : Fin 2) {η T u : ℝ} (hη : 0<η) (hT : 0<T) (hu : T⁻¹ ≤ u)
    (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1) (s : ℤ) (z : P) :
    let c (n : ℕ+) := α n * (gaussianMonomial j ((n:ℝ)*u) : ℝ)
    ‖c z.1‖ * ‖c z.2‖ * ‖kernel s (Finset.Ioc 0 ⌊T^2⌋₊) z‖ ≤ major j η z * (T^2*u^(-1-2*η)) := by
  let V := Finset.Ioc 0 ⌊T^2⌋₊
  let b := 1/2+η
  let l := 3/2+η
  have hu₀ := (inv_pos.mpr hT).trans_le hu
  have hnum : 0 < number z := by dsimp [number]; positivity
  have hd := weight_pair (b := b) (by dsimp [b]; positivity) hu₀ j α hα z
  have hl := weight_pair (b := l) (by dsimp [l]; positivity) hu₀ j α hα z
  dsimp only at hd hl ⊢
  by_cases hz : diagonal z
  · have H : ‖kernel s V z‖ ≤ T^2 := calc
      _ ≤ ∑ _v ∈ V, (1:ℝ) := norm_sum_le_of_le _ fun v _ ↦ by
        rcases jacobiSym.trichotomy (s*v) (denom z) with H|H|H <;> rw [H] <;> norm_num
      _ ≤ _ := by simpa [V] using Nat.floor_le (sq_nonneg T)
    have hterm : D b j^2 * number z^(-b) ≤ major j η z := by
      simp [major, hz, b]; positivity
    apply (mul_le_mul hd H (norm_nonneg _) (by positivity)).trans
    rw [show -2*b = -1-2*η by dsimp [b]; ring]
    calc
      _ = (D b j^2*number z^(-b))*(T^2*u^(-1-2*η)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hterm (by positivity)
  · have odd : Odd (denom z) := Nat.coprime_two_left.mp
      (Nat.coprime_ordCompl Nat.prime_two (Nat.mul_ne_zero z.1.ne_zero z.2.ne_zero))
    have H := norm_sum_jacobiSym_le (half_pos hη) odd hz s ⌊T^2⌋₊
    have hn : (denom z : ℝ) ≤ number z := by
      dsimp [denom,number]; exact_mod_cast Nat.ordCompl_le ((z.1:ℕ)*(z.2:ℕ)) 2
    have H' : ‖kernel s V z‖ ≤ (1+(η/2)⁻¹)*number z^(1/2+η/2) := by
      apply H.trans; gcongr
    have hm : major j η z = (1+(η/2)⁻¹)*D l j^2*number z^(-1-η/2) := by simp [major,hz,l]
    have hcut : u^(-2:ℝ) ≤ T^2 := by
      rw [show (-2:ℝ) = -(2:ℕ) by norm_num, Real.rpow_neg hu₀.le, Real.rpow_natCast,
        ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hu₀.le) ((inv_le_comm₀ hu₀ hT).mpr hu) 2
    apply (mul_le_mul hl H' (norm_nonneg _) (by positivity)).trans
    rw [hm, show -2*l = -2+(-1-2*η) by dsimp [l]; ring, Real.rpow_add hu₀]
    have hex : number z^(-l)*number z^(1/2+η/2) = number z^(-1-η/2) := by
      rw [← Real.rpow_add hnum]; congr 1; dsimp [l]; ring
    calc
      _ = (1+(η/2)⁻¹)*D l j^2*(number z^(-l)*number z^(1/2+η/2))*
          (u^(-2:ℝ)*u^(-1-2*η)) := by ring
      _ ≤ _ := by rw [hex]; gcongr

/-- Quadratic second moment over all positive integers up to the square of the scale. -/
theorem sum_sq_thetaSeries_jacobiSym_le (j : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ (0:ℝ), ∀ (s : ℤ) (T u : ℝ), 0 < T → T⁻¹ ≤ u → ∀ α : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) →
      ∑ v ∈ Finset.Ioc 0 ⌊T^2⌋₊, ‖signedTheta j s α v u‖^2 ≤ C*T^2*u^(-2*η) := by
  let M := major j η
  have hM := major_summable j hη
  let C := ∑' z, M z
  refine ⟨C,tsum_nonneg (major_nonneg j hη), fun s T u hT hu α hα ↦ ?_⟩
  have h := (inv_pos.mpr hT).trans_le hu
  let V := Finset.Ioc 0 ⌊T^2⌋₊
  let c (n : ℕ+) := α n * (gaussianMonomial j ((n:ℝ)*u) : ℝ)
  let f (v : ℕ) (n : ℕ+) := c n * symbol (s*v) n
  have hsum (v : ℕ) : Summable (f v) := by
    have H (n : ℕ) : ‖α n * (jacobiSym (s*v) (ordCompl[2] n) : ℂ)‖ ≤ 1 := by
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (hα _) (norm_nonneg _)).trans
      rcases jacobiSym.trichotomy (s*v) (ordCompl[2] n) with H|H|H <;> rw [H] <;> norm_num
    exact (summable_theta_terms j H h).congr fun n ↦ by dsimp [f,c,symbol]; ring
  have hlim (v : ℕ) : Filter.Tendsto (fun U : Finset ℕ+ ↦ ‖∑ n ∈ U, f v n‖^2)
      Filter.atTop (𝓝 (‖∑' n, f v n‖^2)) := (hsum v).hasSum.norm.pow 2
  have he : ∑ v ∈ V, ‖∑' n, f v n‖^2 ≤ C*(T^2*u^(-1-2*η)) := by
    apply le_of_tendsto (tendsto_finsetSum V (fun v _ ↦ hlim v))
    apply Filter.Eventually.of_forall; intro U
    apply (finite_moment s V U c).trans
    calc
      _ ≤ ∑ z ∈ U ×ˢ U, M z*(T^2*u^(-1-2*η)) := Finset.sum_le_sum fun z _ ↦
        pair_estimate j hη hT hu α hα s z
      _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact hM.sum_le_tsum _ fun z _ ↦ major_nonneg j hη z
  have id (v : ℕ) : ‖signedTheta j s α v u‖^2 = u * ‖∑' n, f v n‖^2 := by
    dsimp [signedTheta,thetaSeries]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt h.le]
    congr 3
    apply tsum_congr; intro n; dsimp [f,c,symbol]; ring
  simp_rw [id, ← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left he h.le).trans_eq
  rw [show -1-2*η = -2*η-1 by ring, Real.rpow_sub_one h.ne']
  field_simp

end
end QuadTwist
