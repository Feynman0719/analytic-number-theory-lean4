import DiscBound
noncomputable section
set_option autoImplicit false
open Complex Metric Set
namespace ShortPrimes

/-- A local logarithmic derivative estimate on a translated disc. The horizontal
distance to its center is independent of the ordinate t. -/
theorem completed_disc_bound (b : ℝ) (hb : 27/20≤b) (ub : b≤3) :
    ∃ C : ℝ, 0<C ∧ ∀ (t d : ℝ) (s : ℂ), 2≤|t| → 0<d → d≤1 →
    s.im=t → |s.re-b|≤(3/4)*(23/20) →
    (∀ p : ℂ, riemannZeta p=0 → d≤|t-p.im|) →
    ‖logDeriv riemannZeta₁ s‖ ≤ C*(1+Real.log (|t|+2))/d := by
  obtain ⟨B,hB,base⟩ := inverse_series_lower b (by linarith)
  let A := 42*(B+1)
  let L := Real.log (4*A*9)
  let Q := 120+1/Real.log (7/6)
  have ap : 1≤A := by dsimp [A]; linarith
  have lp : 0≤L := Real.log_nonneg (by dsimp [A]; nlinarith)
  have qp : 0<Q := by dsimp [Q]; positivity
  refine ⟨2*Q*(L+2),by positivity,?_⟩
  intro t d s ht hd ud si sr gap
  let c : ℂ := (b:ℂ)+(t:ℂ)*I
  let k : ℂ := 3/4
  let g := fun z : ℂ => c+k*z
  let F := fun z : ℂ => ((B+1:ℝ):ℂ)*riemannZeta₁ (g z)
  let w := (s-c)/k
  have kn : ‖k‖=3/4 := by norm_num [k,norm_div]
  have kp : k≠0 := by norm_num [k]
  have cr : c.re=b := by simp [c]
  have ci : c.im=t := by simp [c]
  have cn : c≠1 := by intro e; have h := congrArg Complex.re e; rw [cr,one_re] at h; linarith
  have ab : 0≤b := by linarith
  have cb : ‖c‖≤3+|t| := by
    apply (norm_add_le ..).trans; simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ab,ub]
  have gw : g w=s := by dsimp [w,g]; field_simp; ring
  have wc : ‖w-(0:ℂ)‖≤23/20 := by
    have eq : s-c=((s.re-b:ℝ):ℂ) := by apply Complex.ext <;> simp [cr,ci,si]
    rw [sub_zero,show w=(s-c)/k from rfl,norm_div,kn,eq,Complex.norm_real,Real.norm_eq_abs]
    rw [div_le_iff₀ (by norm_num)]; linarith
  have gc : riemannZeta₁ c=(c-1)*riemannZeta c := by
    rw [riemannZeta_eq_inv_sub_mul cn,mul_inv_cancel_left₀ (sub_ne_zero.mpr cn)]
  have low : (1:ℝ)/4≤‖F 0‖ := by
    have X := base c cr
    have z := abs_im_le_norm (c-1)
    simp [ci] at z
    simp only [F,g,mul_zero,add_zero,gc,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0≤B+1)]
    nlinarith [norm_nonneg (riemannZeta c),mul_le_mul_of_nonneg_left
      (show ‖riemannZeta c‖ ≤ ‖c-1‖*‖riemannZeta c‖ by
        nlinarith [mul_nonneg (by linarith : 0≤‖c-1‖-1) (norm_nonneg (riemannZeta c))])
      (by linarith : 0≤B+1)]
  let M := A*(6+|t|)^2
  have mp : 1≤M := by
    dsimp [M]
    exact one_le_mul_of_one_le_of_one_le ap (by nlinarith [abs_nonneg t,sq_nonneg |t|])
  have sphereB (r : ℝ) (hr : r∈({7/4,3/2}:Finset ℝ)) (z : ℂ) (hz : z∈sphere 0 r) : ‖F z‖≤M := by
    have rad : ‖z‖≤7/4 := by
      rw [mem_sphere,dist_zero_right] at hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl|rfl <;> linarith
    have e : ‖k*z‖≤(3/4)*(7/4) := by rw [norm_mul,kn]; gcongr
    have re : 1/40≤(g z).re := by
      have R := neg_le_of_abs_le (abs_re_le_norm (k*z))
      change _≤(c+k*z).re; rw [add_re,cr]; linarith
    have gn : 1+‖g z‖≤6+|t| := by have := norm_add_le c (k*z); dsimp [g]; linarith
    rw [show ‖F z‖=(B+1)*‖riemannZeta₁ (g z)‖ by simp only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤B+1)]]
    apply (mul_le_mul_of_nonneg_left (disc_zeta_growth re) (by linarith : 0≤B+1)).trans
    change _≤(42*(B+1))*(6+|t|)^2
    rw [← mul_assoc,mul_comm (B+1) 42]; gcongr
  have away (p : ℂ) (_ : p∈ball 0 (3/2)) (hz : F p=0) : d≤‖w-p‖ := by
    have zero : riemannZeta₁ (g p)=0 := (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast (by linarith : B+1≠0))
    have ne : g p≠1 := by intro e; simp [e,riemannZeta₁_one] at zero
    have zh : riemannZeta (g p)=0 := by rw [riemannZeta_eq_inv_sub_mul ne,zero,mul_zero]
    have a := (gap _ zh).trans (by simpa [si] using abs_im_le_norm (s-g p))
    have eq : s-g p=k*(w-p) := by rw [← gw]; dsimp [g]; ring
    rw [eq,norm_mul,kn] at a; linarith [norm_nonneg (w-p)]
  have diff : Differentiable ℂ F := by dsimp [F,g]; fun_prop
  have actual := disc_log_bound diff mp low sphereB wc hd away
  have deriv : HasDerivAt g k w := by simpa [g] using ((hasDerivAt_id w).const_mul k).const_add c
  have ident : logDeriv F w=logDeriv riemannZeta₁ s*k := by
    rw [show logDeriv F w = logDeriv (fun z => riemannZeta₁ (g z)) w from
      logDeriv_const_mul w _ (by exact_mod_cast (by linarith : B+1≠0)),
      logDeriv_fun_comp (differentiable_riemannZeta₁ _) deriv.differentiableAt,gw,deriv.deriv]
  rw [ident,norm_mul,kn] at actual
  have q : (120+1/(Real.log (7/6)*d))*d ≤ Q := by
    dsimp [Q]; field_simp [hd.ne',(Real.log_pos (by norm_num : (1:ℝ)<7/6)).ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr ud) (Real.log_pos (by norm_num : (1:ℝ)<7/6)).le]
  have pos : 0 < |t|+2 := by linarith
  have L2 := Real.log_nonneg (by linarith : 1≤|t|+2)
  have mono : Real.log (4*M)≤L+2*Real.log (|t|+2) := by
    have z := Real.log_le_log (by dsimp [M]; positivity : 0<4*M)
      (show 4*M≤(4*A*9)*(|t|+2)^2 by dsimp [M]; nlinarith [mul_nonneg (by linarith : 0≤A) (by nlinarith [abs_nonneg t,sq_nonneg |t|] : 0≤9*(|t|+2)^2-(6+|t|)^2)])
    rwa [Real.log_mul (x := 4*A*9) (by positivity) (by positivity),Real.log_pow] at z
  have mulQ := mul_le_mul q (mono.trans (show L+2*Real.log (|t|+2)≤(L+2)*(1+Real.log (|t|+2)) by nlinarith [mul_nonneg lp L2]))
    (Real.log_nonneg (by linarith : 1≤4*M)) qp.le
  rw [le_div_iff₀ hd]
  nlinarith [mul_le_mul_of_nonneg_right actual hd.le, mul_nonneg (norm_nonneg (logDeriv riemannZeta₁ s)) hd.le]
end ShortPrimes
