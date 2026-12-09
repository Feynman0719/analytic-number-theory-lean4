import ClassSymmetry

open Complex Real KroneckerClass DirichletCharacter
namespace ChowlaSelberg
noncomputable section
variable (d : ImaginaryDiscriminant)

theorem nonzero_on_axis {s : ℂ} (hs : s.re = 0) : d.character.LFunction s ≠ 0 := by
  intro hz
  have eq := normalized_symmetry d s
  rw [normalized,normalized,completed_eq d (z := s) (by simp [hs]),hz,zero_mul,mul_zero] at eq
  exact (mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast (root_pos d).ne')))
    (d.character.completedLFunction_ne_zero_of_one_le_re (.inl d.character_nonprincipal)
      (by simp [hs]))) eq

theorem character_primitive : d.character.IsPrimitive := by
  classical
  let χ := d.character
  let φ := χ.primitiveCharacter
  let M := χ.conductor
  have hM : M ≠ 0 := χ.conductor_ne_zero
  let : NeZero M := ⟨hM⟩
  have hd := χ.conductor_dvd_level
  have hl : changeLevel hd φ = χ := χ.changeLevel_primitiveCharacter
  have hn : φ ≠ 1 := fun e ↦ d.character_nonprincipal (by change χ = 1; rw [← hl,e,map_one])
  have ho : φ.Odd := by
    have H := χ.primitiveCharacter_apply_of_isCoprime (a := -1) ⟨-1,0,by ring⟩
    simp only [Int.cast_neg,Int.cast_one] at H
    exact H.trans (character_odd d)
  have hi : χ⁻¹ = χ := by
    ext1 u
    rw [← MulChar.star_apply',← character_real d (u : ZMod d.val.natAbs)]
    simp
  have hφ : φ⁻¹ = φ := changeLevel_injective hd (by rw [map_inv,hl,hi])
  have Euler (s : ℂ) := LFunction_changeLevel hd φ (s := s) (.inl hn)
  simp only [hl] at Euler
  have zero_at (p : ℕ) (hp : p ∈ d.val.natAbs.primeFactors) : φ p = 0 := by
    by_contra hv
    have hunit : IsUnit (p : ZMod M) := by by_contra h; exact hv (φ.map_nonunit h)
    have habs : ‖φ p‖ = 1 := by simpa using φ.unit_norm_eq_one hunit.unit
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hlog := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast hprime.one_lt)
    let s : ℂ := Complex.log (φ p) / (Real.log (p:ℝ):ℝ)
    have hs : s.re = 0 := by simp only [s,Complex.div_ofReal_re,Complex.log_re,habs,Real.log_one,zero_div]
    have he : (p:ℂ)^(-s) = (φ p)⁻¹ := by
      rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hprime.ne_zero),← Complex.exp_log hv,← Complex.exp_neg]
      congr 1
      have H : Complex.log (p:ℂ) = (Real.log (p:ℝ):ℂ) := by rw [← Complex.ofReal_natCast,← ofReal_log (Nat.cast_nonneg _)]
      dsimp [s]; rw [H]
      rw [mul_neg,mul_div_cancel₀ _ (show ((Real.log (p:ℝ):ℝ):ℂ) ≠ 0 by exact_mod_cast hlog.ne')]
    apply nonzero_on_axis d hs
    rw [Euler,Finset.prod_eq_zero hp (show 1 - φ p * (p:ℂ)^(-s) = 0 by rw [he,mul_inv_cancel₀ hv,sub_self]),mul_zero]
  have same (s : ℂ) : χ.LFunction s = φ.LFunction s := by
    rw [Euler, Finset.prod_eq_one (fun p hp ↦ by rw [zero_at p hp,zero_mul,sub_zero]),mul_one]
  have comp (x : ℂ) (hx : 0 < (x+1).re) : χ.completedLFunction x = φ.completedLFunction x := by
    have e := φ.LFunction_eq_completed_div_gammaFactor x (by
      right; intro e
      have ss : Subsingleton (DirichletCharacter ℂ χ.conductor) := by rw [e]; infer_instance
      exact hn (Subsingleton.elim _ _))
    rw [ho.gammaFactor_def] at e
    rw [completed_eq d hx,← (eq_div_iff (Gammaℝ_ne_zero_of_re_pos hx)).mp e,same]
  have H := χ.primitiveCharacter_isPrimitive.completedLFunction_one_sub (1:ℂ)
  change φ.completedLFunction (1-1) = (M:ℂ)^(1-1/2:ℂ)*rootNumber φ*φ⁻¹.completedLFunction 1 at H
  rw [hφ,sub_self,← comp 0 (by norm_num),← comp 1 (by norm_num)] at H
  have F := normalized_symmetry d 0
  simp only [normalized,sub_zero,cpow_one,cpow_zero,one_mul] at F
  change (rootLevel d:ℂ)*χ.completedLFunction 1 = χ.completedLFunction 0 at F
  have eq := mul_right_cancel₀ (χ.completedLFunction_ne_zero_of_one_le_re (.inl d.character_nonprincipal) (s := 1) (by simp)) (F.trans H)
  have e := congrArg norm eq
  rw [norm_mul,norm_rootNumber χ.primitiveCharacter_isPrimitive,mul_one,
    norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hM),Complex.norm_real,Real.norm_eq_abs,abs_of_pos (root_pos d)] at e
  norm_num at e
  rw [← Real.sqrt_eq_rpow,rootLevel,← Int.cast_abs,← Nat.cast_natAbs] at e
  exact_mod_cast (Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp e.symm
end
end ChowlaSelberg
