import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Bounds

open Finset
namespace QuadTwist
private theorem jacobi_congr {a b n : ℕ} (h : a ≡ b [MOD n]) :
    jacobiSym a n = jacobiSym b n := by
  apply jacobiSym.mod_left'
  exact_mod_cast h

/-- A nonsquare odd denominator admits a unit on which the Jacobi symbol is negative. -/
theorem exists_negative_jacobi {m : ℕ} (ho : Odd m) (hs : ¬IsSquare m) :
    ∃ k : ℕ, jacobiSym k m = -1 := by
  obtain ⟨p,hp,he⟩ : ∃ p : ℕ, p.Prime ∧ ¬Even (m.factorization p) := by
    by_contra! H
    exact hs (Nat.isSquare_iff_even_factorization.mpr H)
  have hpos : m.factorization p ≠ 0 := by intro h; simp [h] at he
  have hpm := Nat.dvd_of_factorization_pos hpos
  have hp2 : p ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat hpm
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ringChar.eq (ZMod p) p])
  have hx' : jacobiSym (x.val : ℤ) p = -1 :=
    ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr (by simpa using hx)
  let d := ordCompl[p] m
  have hd : d ≠ 0 := (Nat.ordCompl_pos p ho.pos.ne').ne'
  obtain ⟨k,hkp,hkd⟩ := Nat.chineseRemainder (Nat.coprime_ordCompl hp ho.pos.ne') x.val 1
  refine ⟨k, ?_⟩
  have h₁ := (jacobi_congr hkp).trans hx'
  have h₂ : jacobiSym k d = 1 := (jacobi_congr hkd).trans (by simp)
  have E : m = p^(m.factorization p)*d := (Nat.ordProj_mul_ordCompl_eq_self m p).symm
  conv_lhs => arg 2; rw [E]
  rw [jacobiSym.mul_right' _ (pow_ne_zero _ hp.ne_zero) hd, jacobiSym.pow_right,
    h₁, h₂, mul_one, (Nat.not_even_iff_odd.mp he).neg_one_pow]

private def J {m : ℕ} (x : ZMod m) : ℂ := jacobiSym x.val m

private theorem J_nat {m : ℕ} (v : ℕ) : J (v : ZMod m) = (jacobiSym v m : ℂ) := by
  unfold J
  rw [ZMod.val_natCast, Int.natCast_mod, ← jacobiSym.mod_left]

private theorem J_mul {m : ℕ} (a b : ZMod m) : J (a*b) = J a * J b := by
  cases m with
  | zero => simp [J]
  | succ m =>
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_mul, J_nat]
    simp [J, Nat.cast_mul, jacobiSym.mul_left]

private def intervalSum (q X : ℕ) : ℂ := ∑ n ∈ Ioc 0 X, (jacobiSym n q : ℂ)

/-- Removing a square from the denominator costs at most two shorter sums. -/
private theorem remove_square (p q X : ℕ) (hp : p.Prime) (hq : q ≠ 0) :
    intervalSum (p^2*q) X = intervalSum q X -
      (jacobiSym p q : ℂ) * intervalSum q (X/p) := by
  have local_factor (n : ℕ) : (jacobiSym n (p^2*q) : ℂ) =
      (jacobiSym n q : ℂ) - (if p ∣ n then (jacobiSym n q : ℂ) else 0) := by
    rw [jacobiSym.mul_right' _ (pow_ne_zero _ hp.ne_zero) hq, jacobiSym.pow_right]
    let : NeZero p := ⟨hp.ne_zero⟩
    by_cases H : p ∣ n
    · have hz : jacobiSym n p = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr (by
        simpa [Nat.coprime_comm] using (mt hp.coprime_iff_not_dvd.mp (not_not_intro H)))
      simp [H,hz]
    · have hu : (n:ℤ).gcd p = 1 := by simpa using (hp.coprime_iff_not_dvd.mpr H).symm
      rcases jacobiSym.eq_one_or_neg_one hu with h|h <;> simp [H,h]
  unfold intervalSum
  simp_rw [local_factor]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_bij (fun n _ ↦ n / p)
  · intro n hn
    simp only [mem_filter, mem_Ioc] at hn
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hp.pos,
      Nat.div_le_div_right hn.1.2⟩
  · intro n hn k hk he
    have h₁ := (mem_filter.mp hn).2
    have h₂ := (mem_filter.mp hk).2
    simpa [Nat.div_mul_cancel h₁, Nat.div_mul_cancel h₂] using congrArg (· * p) he
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    refine ⟨n*p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos h₁ hp.pos,
      (Nat.le_div_iff_mul_le hp.pos).mp h₂⟩, dvd_mul_left p n⟩, Nat.mul_div_cancel _ hp.pos⟩
  · intro n hn
    have h := (mem_filter.mp hn).2
    conv_lhs => rw [← Nat.mul_div_cancel' h]
    simp only [Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]

/-- It suffices to prove the uniform PV estimate for squarefree odd denominators. -/
theorem pv_of_squarefree {η C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C)
    (base : ∀ q : ℕ, Odd q → ¬IsSquare q → Squarefree q → ∀ X : ℕ,
      ‖∑ n ∈ Ioc 0 X, (jacobiSym n q : ℂ)‖ ≤ C*(q:ℝ)^(1/2+η)) :
    ∀ m : ℕ, Odd m → ¬IsSquare m → ∀ X : ℕ,
      ‖∑ n ∈ Ioc 0 X, (jacobiSym n m : ℂ)‖ ≤ C*(m:ℝ)^(1/2+η) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hs X
    by_cases H : Squarefree m
    · exact base m hm hs H X
    obtain ⟨p,hp,k,e⟩ : ∃ p : ℕ, ∃ _ : p.Prime, ∃ k, m = (p*p)*k := by
      simpa only [Nat.squarefree_iff_prime_squarefree, not_forall, Classical.not_imp,
        not_not, dvd_iff_exists_eq_mul_right] using H
    have hk : 0 < k := by by_contra! h; have := hm.pos; simp_all
    have hklt : k < m := by rw [e]; nlinarith [hp.two_le, Nat.mul_le_mul hp.two_le hp.two_le]
    have hko : Odd k := (Nat.odd_mul.mp (e ▸ hm)).2
    have hks : ¬IsSquare k := fun ⟨d,hd⟩ ↦ hs ⟨p*d, by rw [e,hd]; ring⟩
    have U := ih k hklt hko hks
    change ‖intervalSum m X‖ ≤ _
    have hf : (2:ℝ) ≤ ((p:ℝ)^2)^(1/2+η) := calc
      _ ≤ (p:ℝ) := by exact_mod_cast hp.two_le
      _ = ((p:ℝ)^2)^(1/2:ℝ) := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_pow 2 p hp.pos)
        (by linarith)
    rw [← pow_two] at e
    rw [e, remove_square p k X hp hk.ne']
    have hz : ‖(jacobiSym p k : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy p k with z|z|z <;> simp [z]
    calc
      _ ≤ ‖intervalSum k X‖ + ‖(jacobiSym p k : ℂ)‖ * ‖intervalSum k (X/p)‖ := by
        simpa only [norm_mul] using norm_sub_le (intervalSum k X) ((jacobiSym p k : ℂ)*_)
      _ ≤ C*(k:ℝ)^(1/2+η) + 1*(C*(k:ℝ)^(1/2+η)) := by
        apply add_le_add (U X)
        exact mul_le_mul hz (U _) (norm_nonneg _) zero_le_one
      _ ≤ _ := by
        push_cast
        rw [Real.mul_rpow (by positivity) (by positivity)]
        calc
          _ = 2*(C*(k:ℝ)^(1/2+η)) := by ring
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hf
                                   (show 0 ≤ C*(k:ℝ)^(1/2+η) by positivity)]

noncomputable def jacobiChar (m : ℕ) [NeZero m] : DirichletCharacter ℂ m where
  toFun := J
  map_one' := by simpa only [Nat.cast_one, jacobiSym.one_left, Int.cast_one] using J_nat (m := m) 1
  map_mul' := J_mul
  map_nonunit' x hx := by
    have hg : ¬x.val.Coprime m := by simpa only [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val] using hx
    simp only [J, (jacobiSym.eq_zero_iff_not_coprime (a := (x.val:ℤ)) (b := m)).mpr (by simpa only [Int.gcd_natCast_natCast] using hg), Int.cast_zero]

theorem jacobiChar_primitive {m : ℕ} [NeZero m] (ho : Odd m) (hs : Squarefree m) :
    (jacobiChar m).IsPrimitive := by
  let χ := jacobiChar m
  let d := χ.conductor
  obtain ⟨e, he⟩ := χ.conductor_dvd_level
  change m = d*e at he
  by_contra hn
  change d ≠ m at hn
  have he₁ : e ≠ 1 := by rintro rfl; simp_all
  have hs' : Squarefree (d*e) := he ▸ hs
  have hcop := Nat.coprime_of_squarefree_mul hs'
  have hns : ¬IsSquare e := fun h ↦ he₁ (Nat.dvd_one.mp
    ((hs'.squarefree_of_dvd (dvd_mul_left e d)).dvd_of_isSquare_mul (by simpa using h : IsSquare (e*1))))
  obtain ⟨k,hk⟩ := exists_negative_jacobi (Nat.odd_mul.mp (he ▸ ho)).2 hns
  obtain ⟨v, h₁, h₂⟩ := Nat.chineseRemainder hcop 1 k
  have hj : jacobiSym v m = -1 := by
    rw [he, jacobiSym.mul_right' _ χ.conductor_ne_zero (by intro H; simp_all),
      jacobi_congr h₁, jacobi_congr h₂, hk]; simp
  have hv : v.Coprime m := by
    by_contra h
    have hz := (jacobiSym.eq_zero_iff_not_coprime (a := (v:ℤ)) (b := m)).mpr (by simpa using h)
    omega
  have hc := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hv)
  have heq : (v : ZMod d) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h₁
  simp only [Int.cast_natCast] at hc
  change χ.primitiveCharacter (v : ZMod d) = J (v : ZMod m) at hc
  rw [heq, map_one, J_nat, hj] at hc
  norm_num at hc

end QuadTwist

open Finset Complex
namespace QuadTwist
noncomputable section

private theorem chord {q : ℕ} [NeZero q] {k : ZMod q} (hk : 2*k.val ≤ q) :
    4*(k.val:ℝ)/q ≤ ‖ZMod.stdAddChar k - 1‖ := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  let y := Real.pi*(k.val:ℝ)/q
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hy' : y ≤ Real.pi/2 := by
    dsimp [y]; apply (div_le_iff₀ hq).2
    have H : 2*(k.val:ℝ) ≤ q := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_left H Real.pi_pos.le]
  have H := Real.mul_le_sin hy hy'
  have E : ‖ZMod.stdAddChar k - 1‖ = |2*Real.sin y| := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    have A := Complex.norm_exp_I_mul_ofReal_sub_one (2*y)
    convert A using 2 <;> dsimp [y] <;> push_cast <;> ring
  rw [E, abs_of_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith [Real.pi_pos])))]
  calc
    _ = 2*(2/Real.pi*y) := by dsimp [y]; field_simp; ring
    _ ≤ _ := by linarith

private def geom {q : ℕ} [NeZero q] (k : ZMod q) (L : ℕ) : ℂ :=
  ∑ n ∈ range L, (ZMod.stdAddChar k)^n

private theorem geom_neg {q : ℕ} [NeZero q] (k : ZMod q) (L : ℕ) :
    ‖geom (-k) L‖ = ‖geom k L‖ := by
  have e : ZMod.stdAddChar (-k) = star (ZMod.stdAddChar k) := by
    change ((ZMod.toCircle (-k) : Circle) : ℂ) = _
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv]
    exact (Circle.coe_inv_eq_conj _ )
  simp only [geom, e, ← star_pow, ← star_sum, norm_star]

private theorem geom_low {q : ℕ} [NeZero q] (k : ZMod q) (L : ℕ)
    (hk : k ≠ 0) (hl : 2*k.val ≤ q) : ‖geom k L‖ ≤ (q:ℝ)/(2*k.val) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hv : 0 < k.val := by exact Nat.pos_of_ne_zero (fun H ↦ hk (ZMod.val_injective q (by simpa only [ZMod.val_zero] using H)))
  have hc := chord hl
  have he := congrArg norm (geom_sum_mul (ZMod.stdAddChar k) L)
  rw [norm_mul] at he
  have hnorm : ‖ZMod.stdAddChar k‖ = 1 := by simp [ZMod.stdAddChar_apply]
  have h := norm_sub_le ((ZMod.stdAddChar k)^L) 1
  rw [norm_pow, hnorm, one_pow, norm_one] at h
  apply (le_div_iff₀ (by positivity)).mpr
  have H := mul_le_mul_of_nonneg_left hc (norm_nonneg (geom k L))
  change ‖geom k L‖ * _ = _ at he
  have Hb : ‖geom k L‖ * (4*k.val/q) ≤ 2 := H.trans (he.le.trans (by linarith))
  field_simp at Hb
  linarith

private theorem geom_bound {q : ℕ} [NeZero q] {k : ZMod q} (hk : k ≠ 0) (L : ℕ) :
    ‖geom k L‖ ≤ q / 2 * ((k.val:ℝ)⁻¹ + ((-k).val:ℝ)⁻¹) := by
  have hq : (0:ℝ) ≤ q := by positivity
  by_cases h : 2*k.val ≤ q
  · apply (geom_low k L hk h).trans
    have H : (0:ℝ) ≤ ((-k).val:ℝ)⁻¹ := by positivity
    calc
      _ = q/2*(k.val:ℝ)⁻¹ := by ring
      _ ≤ _ := by gcongr; linarith
  · have hv := k.val_lt
    have H : 2*(-k).val ≤ q := by simp only [ZMod.neg_val, hk, ↓reduceIte]; omega
    rw [← geom_neg k]
    apply (geom_low (-k) L (neg_ne_zero.mpr hk) H).trans
    calc
      _ = q/2*((-k).val:ℝ)⁻¹ := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

private theorem harmonic_mass {q : ℕ} [NeZero q] :
    ∑ k : ZMod q, (k.val:ℝ)⁻¹ ≤ 1+Real.log q := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d =>
    change ∑ k : Fin (d+1), (k.val:ℝ)⁻¹ ≤ _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, inv_zero, zero_add, Fin.val_succ] 
    have H := harmonic_le_one_add_log d
    have eq : (harmonic d : ℝ) = ∑ k : Fin d, ((k.val+1:ℕ):ℝ)⁻¹ := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((k+1:ℕ):ℝ)⁻¹)]
      simp [harmonic]
    rw [← eq]
    apply H.trans
    by_cases hd : d = 0
    · simp [hd]
    · exact add_le_add_right (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hd) (by exact_mod_cast Nat.le_succ d)) 1

private theorem gauss_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hc : χ.IsPrimitive) (hi : χ⁻¹ = χ) : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
  let G := gaussSum χ ZMod.stdAddChar
  have E : ZMod.dft χ = fun k ↦ χ (-k) * G := funext fun k ↦ by
    simpa [hi,G] using hc.fourierTransform_eq_inv_mul_gaussSum k
  have H := congrFun (ZMod.dft_dft χ) (1 : ZMod q)
  conv_lhs at H => rw [E, ZMod.dft_mul_const, ZMod.dft_comp_neg, E]
  have H' := congrArg norm H
  simp [G, smul_eq_mul, χ.norm_neg_one] at H'
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg q), Real.sqrt_nonneg (q:ℝ),
    norm_nonneg (gaussSum χ ZMod.stdAddChar)]

private theorem pv_primitive {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hc : χ.IsPrimitive) (hi : χ⁻¹ = χ) (L : ℕ) :
    ‖∑ n ∈ range L, χ (n : ZMod q)‖ ≤ Real.sqrt q * (1 + Real.log q) := by
  let G := gaussSum χ ZMod.stdAddChar
  let A (k : ZMod q) := χ⁻¹ (-k) * G
  have expansion (n : ℕ) : χ (n : ZMod q) = (q:ℂ)⁻¹ *
      ∑ k : ZMod q, (ZMod.stdAddChar k)^n * A k := by
    have H := congrFun (ZMod.dft.symm_apply_apply χ) (n:ZMod q)
    rw [ZMod.invDFT_apply] at H
    rw [← H, smul_eq_mul]
    congr 1; apply Finset.sum_congr rfl; intro k _
    rw [hc.fourierTransform_eq_inv_mul_gaussSum, ← AddChar.map_nsmul_eq_pow]
    simp [A,G,nsmul_eq_mul,mul_comm]
  have sumEq : (∑ n ∈ range L, χ (n : ZMod q)) =
      (q:ℂ)⁻¹ * ∑ k : ZMod q, geom k L * A k := by
    simp_rw [expansion, ← Finset.mul_sum]
    rw [Finset.sum_comm]; simp [geom, Finset.sum_mul]
  let R (k : ZMod q) := (k.val:ℝ)⁻¹
  have hq' : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have bd (k : ZMod q) : ‖geom k L * A k‖ ≤
      (q/2*Real.sqrt q)* (R k + R (-k)) := by
    by_cases H : k = 0
    · subst k; simp [A,R, DirichletCharacter.map_zero' _ hq.ne']
    · rw [norm_mul]
      have HA : ‖A k‖ ≤ Real.sqrt q := by
        dsimp [A,G]; rw [norm_mul, gauss_norm χ hc hi]
        exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (χ⁻¹.norm_le_one _)
      exact (mul_le_mul (geom_bound H L) HA (norm_nonneg _) (by positivity)).trans_eq
        (by dsimp [R]; ring)
  have hn : ∑ k : ZMod q, R (-k) = ∑ k : ZMod q, R k := Equiv.sum_comp (Equiv.neg _) R
  rw [sumEq, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (q:ℝ)⁻¹ * ∑ k : ZMod q, (q/2*Real.sqrt q)*(R k+R (-k)) := by
      gcongr; exact norm_sum_le_of_le _ fun k _ ↦ bd k
    _ = Real.sqrt q * ∑ k : ZMod q, R k := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hn]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left harmonic_mass (Real.sqrt_nonneg _)

/-- Signed Jacobi interval bound, uniform in the nonsquare odd modulus and the interval length. -/
theorem norm_sum_jacobiSym_le {η : ℝ} (hη : 0 < η) {m : ℕ}
    (ho : Odd m) (hs : ¬IsSquare m) (s : ℤ) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, (jacobiSym (s*v) m : ℂ)‖ ≤ (1+η⁻¹)*(m:ℝ)^(1/2+η) := by
  have sign : ‖∑ v ∈ Ioc 0 X, (jacobiSym (s*v) m : ℂ)‖ ≤
      ‖∑ v ∈ Ioc 0 X, (jacobiSym v m : ℂ)‖ := by
    simp only [jacobiSym.mul_left, Int.cast_mul, ← Finset.mul_sum, norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rcases jacobiSym.trichotomy s m with H|H|H <;> rw [H] <;> norm_num
  apply sign.trans
  apply pv_of_squarefree hη.le (by positivity) _ m ho hs X
  intro q hqo hqs hsf L
  let : NeZero q := ⟨hqo.pos.ne'⟩
  let χ := jacobiChar q
  have hi : χ⁻¹ = χ := by
    ext x
    rw [MulChar.inv_apply_eq_inv]
    rw [Ring.inverse_eq_inv]
    change (jacobiSym (x : ZMod q).val q : ℂ)⁻¹ = _
    rcases jacobiSym.trichotomy (x : ZMod q).val q with H|H|H <;>
      change _ = (jacobiSym (x : ZMod q).val q : ℂ) <;> rw [H] <;> norm_num
  have hq : 1 < q := by
    by_contra! H
    have : q = 1 := by have := hqo.pos; omega
    subst q; exact hqs (by simp)
  have hj (n : ℕ) : χ (n : ZMod q) = (jacobiSym n q : ℂ) := by
    change (jacobiSym (n : ZMod q).val q : ℂ) = _
    rw [ZMod.val_natCast, Int.natCast_mod, ← jacobiSym.mod_left]
  have H := pv_primitive hq χ (jacobiChar_primitive hqo hsf) hi (L+1)
  simp_rw [hj] at H
  have hset : Ioc 0 L = (range (L+1)).erase 0 := by ext n; simp; omega
  rw [hset, Finset.sum_erase (s := range (L+1)) (a := 0) (f := fun n : ℕ ↦ (jacobiSym n q : ℂ)) (by simp [jacobiSym.zero_left hq])]
  apply H.trans
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  have hpow := Real.one_le_rpow h₁ hη.le
  have hlog := Real.log_le_rpow_div (x := (q:ℝ)) (by positivity) hη
  rw [Real.rpow_add (by positivity), ← Real.sqrt_eq_rpow]
  rw [div_eq_mul_inv] at hlog
  nlinarith [mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg (q:ℝ)),
    mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg (q:ℝ))]

end
end QuadTwist
