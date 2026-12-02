import ZetaDisc
noncomputable section
set_option autoImplicit false
open Complex Set
namespace ShortPrimes
private theorem tan_large_im {z : ℂ} (h : 1≤|z.im|) : ‖tan z‖≤3 := by
  let A := exp (z*I)
  let B := exp (-z*I)
  have a : ‖A‖=Real.exp (-z.im) := by simp [A,norm_exp]
  have b : ‖B‖=Real.exp z.im := by simp [B,norm_exp]
  have one : 2≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have sep : 2*‖A‖≤‖B‖ ∨ 2*‖B‖≤‖A‖ := by
    rw [a,b]; rcases le_abs.mp h with l|r
    · left; have := Real.exp_le_exp.mpr (by linarith : -z.im≤0); rw [Real.exp_zero] at this
      linarith [Real.exp_le_exp.mpr l]
    · right; have := Real.exp_le_exp.mpr (by linarith : z.im≤0); rw [Real.exp_zero] at this
      linarith [Real.exp_le_exp.mpr r]
  have key : ‖B-A‖ ≤ 3*‖A+B‖ := by
    have rA := norm_sub_le (A+B) A
    have rB := norm_sub_le (A+B) B
    rw [add_sub_cancel_left] at rA
    rw [add_sub_cancel_right] at rB
    rcases sep with h|h <;> linarith [norm_sub_le B A]
  rw [Complex.tan,norm_div]
  by_cases cz : ‖cos z‖=0
  · simp [cz]
  rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm cz))]
  simp only [Complex.sin,Complex.cos,norm_div,norm_mul,norm_I,mul_one,Complex.norm_ofNat]
  change ‖B-A‖/2≤3*(‖A+B‖/2)
  linarith

theorem upper_strip_log : ∃ C : ℝ, 0<C ∧ ∀ (s : ℂ) (d : ℝ),
    1/2≤ s.re → s.re≤3 → 2≤|s.im| → 0<d → d≤1 →
    (∀ p : ℂ, riemannZeta p=0 → d≤|s.im-p.im|) →
    ‖logDeriv riemannZeta s‖ ≤ C*(1+Real.log (|s.im|+2))/d := by
  obtain ⟨B,hB,b⟩ := completed_disc_bound (27/20) (by norm_num) (by norm_num)
  obtain ⟨D,hD,e⟩ := completed_disc_bound (9/4) (by norm_num) (by norm_num)
  refine ⟨B+D+1,by positivity,?_⟩
  intro s d lo hi ht hd ud gap
  let L := 1+Real.log (|s.im|+2)
  have lp : 1≤L := by have := Real.log_nonneg (by linarith : 1≤|s.im|+2); dsimp [L]; linarith
  have scale : 1≤L/d := (le_div_iff₀ hd).mpr (by linarith)
  have Bnd : ‖logDeriv riemannZeta₁ s‖≤(B+D)*(L/d) := by
    by_cases cut : s.re≤2
    · apply (b s.im d s ht hd ud rfl (abs_le.mpr ⟨by linarith,by linarith⟩) gap).trans
      change B*L/d ≤ _; rw [mul_div_assoc]; gcongr; linarith
    · apply (e s.im d s ht hd ud rfl (abs_le.mpr ⟨by linarith,by linarith⟩) gap).trans
      change D*L/d ≤ _; rw [mul_div_assoc]; gcongr; linarith
  have z : riemannZeta s≠0 := by intro hz; have H := gap s hz; simp at H; linarith
  have n : s≠1 := by intro hs; simp [hs] at ht; linarith
  have p : riemannZeta₁ s≠0 := by intro hs; apply z; rw [riemannZeta_eq_inv_sub_mul n,hs,mul_zero]
  have eq : logDeriv riemannZeta s=logDeriv riemannZeta₁ s-(s-1)⁻¹ := by
    rw [logDeriv_apply,logDeriv_apply,deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add n,riemannZeta_eq_inv_sub_mul n]
    field_simp [sub_ne_zero.mpr n,p]
    ring
  have den := abs_im_le_norm (s-1)
  simp only [sub_im,one_im,sub_zero] at den
  have small : ‖(s-1)⁻¹‖≤1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (by linarith)
  rw [eq]
  apply (norm_sub_le ..).trans
  change _≤(B+D+1)*L/d
  rw [mul_div_assoc]; nlinarith

theorem whole_strip_log : ∃ C : ℝ, 0<C ∧ ∀ (s : ℂ) (d : ℝ),
    -(1/2)≤ s.re → s.re≤3 → 2≤|s.im| → 0<d → d≤1 →
    (∀ p : ℂ, riemannZeta p=0 → d≤abs (|s.im|-|p.im|)) →
    ‖logDeriv riemannZeta s‖ ≤ C*(1+Real.log (|s.im|+2))/d := by
  obtain ⟨B,hB,b⟩ := upper_strip_log
  obtain ⟨D,hD,dig⟩ := Complex.exists_norm_digamma_le_log (a:=1/2) (b:=3/2) (by norm_num)
  let A := ‖Complex.log (2*(Real.pi:ℂ))‖
  let P := ‖(Real.pi:ℂ)/2‖
  refine ⟨B+D+A+3*P+1,by dsimp [A,P]; positivity,?_⟩
  intro s d lo hi ht hd ud gap
  let L := 1+Real.log (|s.im|+2)
  have lp : 1≤L := by dsimp [L]; linarith [Real.log_nonneg (by linarith : 1≤|s.im|+2)]
  have sc : 1≤L/d := (le_div_iff₀ hd).mpr (by linarith)
  have scale : L≤L/d := (le_div_iff₀ hd).mpr (by nlinarith [mul_nonneg (by linarith : 0≤L) (sub_nonneg.mpr ud)])
  have pos (v : ℂ) (h : |v.im|=|s.im|) (a : 1/2≤v.re) (c : v.re≤3) :
      ‖logDeriv riemannZeta v‖ ≤ B*(L/d) := by
    have G (p : ℂ) (z : riemannZeta p=0) := (gap p z)
    have H := b v d a c (h ▸ ht) hd ud (fun p z => by
      apply (G p z).trans; rw [← h]; exact abs_abs_sub_abs_le_abs_sub ..)
    simpa [h,L,mul_div_assoc] using H
  change _≤(B+D+A+3*P+1)*L/d
  rw [mul_div_assoc]
  by_cases r : 1/2≤ s.re
  · exact (pos s rfl r hi).trans (by gcongr; dsimp [A,P]; linarith [norm_nonneg (Complex.log (2*(Real.pi:ℂ))),norm_nonneg ((Real.pi:ℂ)/2)])
  let z := 1-s
  have re : z.re=1-s.re := by simp [z]
  have im : z.im= -s.im := by simp [z]
  have az : |z.im|=|s.im| := by rw [im,abs_neg]
  have ni (n : ℤ) : z≠n := by intro e; have h := congrArg Complex.im e; rw [Complex.intCast_im,im] at h; simp [neg_eq_zero.mp h] at ht; linarith
  have nz : riemannZeta z≠0 := by intro hz; have H := gap z hz; simp [az] at H; linarith
  have H := logDeriv_riemannZeta_one_sub ni nz
  rw [show 1-z=s by dsimp [z]; ring] at H
  have tanb := tan_large_im (z := (Real.pi:ℂ)*z/2) (by
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_im,Complex.im_ofReal_mul,abs_div,abs_mul,abs_of_pos Real.pi_pos,az]
    norm_num; nlinarith [Real.pi_gt_three,mul_nonneg (by linarith [Real.pi_gt_three] : 0≤Real.pi-1) (abs_nonneg s.im)])
  have dg := dig z (by linarith) (by linarith)
  rw [az] at dg
  have expr : logDeriv riemannZeta s = Complex.log (2*(Real.pi:ℂ)) - digamma z +
    ((Real.pi:ℂ)/2)*tan ((Real.pi:ℂ)*z/2) - logDeriv riemannZeta z := by linear_combination H
  have pz := pos z az (by linarith) (by linarith)
  rw [expr]
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  apply (add_le_add (add_le_add (norm_sub_le ..) le_rfl) le_rfl).trans
  rw [norm_mul]
  change A+‖digamma z‖+P*_+_≤_
  have dt : ‖digamma z‖≤D*(L/d) := dg.trans (mul_le_mul_of_nonneg_left ((show Real.log (|s.im|+2)≤L by dsimp [L]; linarith).trans scale) hD.le)
  nlinarith [mul_le_mul_of_nonneg_left tanb (show 0≤P from norm_nonneg _),
    mul_le_mul_of_nonneg_left sc (show 0≤A from norm_nonneg _),mul_le_mul_of_nonneg_left sc (show 0≤P from norm_nonneg _)]
end ShortPrimes
