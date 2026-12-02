import ReciprocalZeta

noncomputable section
open Complex Set Filter
open scoped Topology
namespace Levinson.Young

/-- The positive envelope in Young's contour error after expansion by n. -/
def contourTail (M x : ℝ) := 1/(x*(1+Real.log (M/x))^2)

private theorem contourTail_step {M x : ℝ} (hx : 1≤x) (hm : x+1≤M) :
    contourTail M (x+1) ≤ 2*((1+Real.log (M/(x+1)))⁻¹-(1+Real.log (M/x))⁻¹) := by
  let d := Real.log ((x+1)/x)
  let l := 1+Real.log (M/(x+1))
  have xp : 0<x := by linarith
  have yp : 0<x+1 := by linarith
  have mp : 0<M := by linarith
  have hl : 1≤l := by dsimp [l]; linarith [Real.log_nonneg ((one_le_div yp).mpr hm)]
  have hd : 1/(x+1)≤d := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos yp xp)
    dsimp only [d]; apply le_trans _ h; rw [inv_div]; field_simp; linarith
  have du : d≤1 := by
    apply (Real.log_le_sub_one_of_pos (div_pos yp xp)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ xp]; linarith
  have hsum : 1+Real.log (M/x)=l+d := by
    dsimp only [l,d]; rw [Real.log_div mp.ne' xp.ne',Real.log_div mp.ne' yp.ne',Real.log_div yp.ne' xp.ne']; ring
  rw [hsum]; change 1/((x+1)*l^2)≤2*(l⁻¹-(l+d)⁻¹)
  have lp : 0<l := by linarith
  have dp : 0<d := lt_of_lt_of_le (by positivity) hd
  have r : 1≤d*(x+1) := (div_le_iff₀ yp).mp hd
  field_simp [ne_of_gt (add_pos lp dp)]
  nlinarith [mul_nonneg (sub_nonneg.mpr r) lp.le]

theorem contourTail_sum {M : ℝ} (N : ℕ) (hn : (N:ℝ)≤M) :
    ∑ k ∈ Finset.range N, contourTail M (k+1) ≤ 3 := by
  have main (n : ℕ) (h : (n:ℝ)+1≤M) : ∑ k ∈ Finset.range (n+1), contourTail M (k+1) ≤
      1+2*(1+Real.log (M/((n:ℝ)+1)))⁻¹ := by
    induction n with
    | zero =>
      have hm : 1≤M := by simpa using h
      simp only [Nat.cast_zero,zero_add,Finset.sum_range_one,div_one,contourTail,one_mul]
      have l := Real.log_nonneg hm
      have le : 1≤(1+Real.log M)^2 := one_le_pow₀ (by linarith)
      linarith [one_div_le_one_div_of_le zero_lt_one le, inv_nonneg.mpr (by linarith : 0≤1+Real.log M)]
    | succ n ih =>
      push_cast at h ⊢
      rw [Finset.sum_range_succ]
      push_cast
      have prev := ih (by linarith)
      have step := contourTail_step (M:=M) (x:=(n:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) h
      linarith
  cases N with
  | zero => simp
  | succ n =>
    push_cast at hn
    apply (main n hn).trans
    have log0 := Real.log_nonneg ((one_le_div (by positivity : 0<(n:ℝ)+1)).mpr hn)
    linarith [inv_le_one_of_one_le₀ (by linarith : 1≤1+Real.log (M/((n:ℝ)+1)))]


private theorem exp_linear_derivative (x α : ℂ) (n : ℕ) :
    iteratedDeriv (n+1) (fun z : ℂ ↦ Complex.exp (x*z)*(α+z)) =
      fun z ↦ Complex.exp (x*z)*(x^(n+1)*(α+z)+(n+1)*x^n) := by
  have ex (z : ℂ) : HasDerivAt (fun u : ℂ ↦ Complex.exp (x*u)) (Complex.exp (x*z)*x) z := by
    simpa using (((hasDerivAt_id z).const_mul x).cexp)
  induction n with
  | zero =>
    funext z
    rw [iteratedDeriv_one]
    apply ((ex z).mul ((hasDerivAt_id z).const_add α)).deriv.trans
    simp; ring
  | succ n ih =>
    funext z
    rw [iteratedDeriv_succ,ih]
    have d := ((((hasDerivAt_id z).const_add α).const_mul (x^(n+1))).add_const (((n:ℂ)+1)*x^n))
    apply ((ex z).mul d).deriv.trans
    simp only [id_eq]; push_cast; ring

open scoped Real in
/-- Cauchy's formula for the single circular integral in the main residue of (6.4).
The source index n+1 is the positive degree of the logarithmic cut. -/
theorem perron_circle_main (x α : ℂ) (n : ℕ) {r : ℝ} (hr : 0<r) :
    (∮ z in C(0,r), (1/z^(n+2)) • (Complex.exp (x*z)*(α+z))) =
      (2*Real.pi*I/(n+1).factorial)*(x^(n+1)*α+(n+1)*x^n) := by
  have h : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (x*z)*(α+z)) (Metric.closedBall 0 r) := by fun_prop
  simpa only [sub_zero,exp_linear_derivative,mul_zero,Complex.exp_zero,one_mul,add_zero,smul_eq_mul]
    using h.circleIntegral_one_div_sub_center_pow_smul hr (n+1)

/-- Direct connection between the numerator left by the Stage 2A s-shift and the
regularized analytic factors used when moving the two remaining lines. -/
theorem factor_stage2a_residue (α β u v : ℂ) (ha : α+u≠0) (hb : β+v≠0) :
    diagonalResidue (1/2+v) (1/2+α) (1/2+u) (1/2+β) =
      riemannZeta (1+(u+v))*riemannZeta (1+(α+β))*
      (reciprocalZeta (1+(α+u))*reciprocalZeta (1+(β+v))*
      arithFactor (1/2+v) (1/2+α) (1/2+u) (1/2+β)) := by
  rw [reciprocal_agrees (by intro e; apply ha; linear_combination e),
    reciprocal_agrees (by intro e; apply hb; linear_combination e)]
  unfold diagonalResidue
  rw [show (1/2+v)+(1/2+u)=1+(u+v) by ring,show (1/2+α)+(1/2+β)=1+(α+β) by ring,
    show (1/2+v)+(1/2+β)=1+(β+v) by ring,show (1/2+u)+(1/2+α)=1+(α+u) by ring,
    div_eq_mul_inv,mul_inv]; ring


/-- A uniform first-order estimate at the origin for all four Euler-factor parameters. -/
theorem arithFactor_near_origin : ∃ C : ℝ, 0<C ∧ ∀ {h : ℝ}, 0<h → h<1/8 →
    ∀ v a u b : ℂ, ‖v‖≤h → ‖a‖≤h → ‖u‖≤h → ‖b‖≤h →
    ‖arithFactor (1/2+v) (1/2+a) (1/2+u) (1/2+b)-1‖ ≤ C*h := by
  obtain ⟨B,b1,bd⟩ := arithFactor_bounded
  refine ⟨8*(B+1),by linarith,?_⟩
  intro h hp hh v a u b hv ha hu hb
  let p := fun (k z : ℂ) ↦ 1/2+z*(k/h)
  let f := fun z : ℂ ↦ arithFactor (p v z) (p a z) (p u z) (p b z)
  let D : Set ℂ := Metric.ball 0 (1/8)
  have reg {k z : ℂ} (hk : ‖k‖≤h) (hz : z∈D) : 3/8≤(p k z).re := by
    have kn : ‖k/(h:ℂ)‖≤1 := by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]; exact (div_le_one hp).mpr hk
    have sm := mul_le_mul_of_nonneg_left kn (norm_nonneg z)
    rw [mul_one,← norm_mul] at sm
    have re := (abs_le.mp ((abs_re_le_norm (z*(k/h))).trans sm)).1
    have zz := mem_ball_zero_iff.mp hz
    change 3/8≤(1/2:ℂ).re+(z*(k/h)).re
    norm_num only [Complex.div_ofNat_re,Complex.one_re]; change ‖z‖<1/8 at zz; linarith
  have full (z) (hz : z∈D) := bd _ _ _ _ (reg hv hz) (reg ha hz) (reg hu hz) (reg hb hz)
  have hol : DifferentiableOn ℂ f D := by
    apply arithFactor_regular Metric.isOpen_ball <;> try (dsimp [p]; fun_prop)
    exact fun z hz ↦ ⟨reg hv hz,reg ha hz,reg hu hz,reg hb hz⟩
  have f0 : f 0=1 := by simpa [f,p] using arithFactor_at_origin
  have fh : f (h:ℂ)=arithFactor (1/2+v) (1/2+a) (1/2+u) (1/2+b) := by
    have hn : (h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have idn (y : ℂ) : (h:ℂ)*(y/h)=y := by field_simp
    simp only [f,p,idn] 
  have maps : MapsTo f D (Metric.closedBall (f 0) (B+1)) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm_sub,f0]
    have h := norm_sub_le (f z) 1
    rw [norm_one] at h; exact h.trans (add_le_add_left (full z hz) _)
  have x : (h:ℂ) ∈D := by apply mem_ball_zero_iff.mpr; simpa [Real.norm_eq_abs,abs_of_pos hp] using hh
  have S := Complex.dist_le_div_mul_dist_of_mapsTo_ball hol maps x
  rw [dist_eq_norm_sub,fh,f0,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at S
  linarith

def perronNumerator (α β u v : ℂ) :=
  reciprocalZeta (1+(α+u))*reciprocalZeta (1+(β+v))*arithFactor (1/2+v) (1/2+α) (1/2+u) (1/2+β)

/-- Taylor error on the two small circles, with the same constant for independent complex shifts. -/
theorem perronNumerator_taylor : ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ ∀ {h : ℝ}, 0<h → h≤δ →
    ∀ α β u v : ℂ, ‖α‖≤h → ‖β‖≤h → ‖u‖≤h → ‖v‖≤h →
    ‖perronNumerator α β u v-(α+u)*(β+v)‖≤C*h^3 := by
  obtain ⟨A,ap,arith⟩ := arithFactor_near_origin
  obtain ⟨B,hB⟩ := reciprocal_taylor.exists_pos
  obtain ⟨r,rp,rb⟩ := Metric.eventually_nhds_iff.mp hB.2.bound
  have bp := hB.1
  let E := 4*B
  let D := 2+E
  refine ⟨A*D^2+E*D+2*E,min (1/16) (r/4),by dsimp [D,E]; positivity,lt_min (by norm_num) (by positivity),?_⟩
  intro h hp hh α β u v ha hb hu hv
  have h1 : h≤1 := by linarith [min_le_left (1/16:ℝ) (r/4)]
  have h8 : h<1/8 := by linarith [min_le_left (1/16:ℝ) (r/4)]
  have one (q : ℂ) (hq : ‖q‖≤2*h) : ‖reciprocalZeta (1+q)-q‖≤E*h^2 ∧ ‖reciprocalZeta (1+q)‖≤D*h := by
    have sm : dist (1+q) 1<r := by rw [dist_eq_norm_sub,add_sub_cancel_left]; linarith [min_le_right (1/16:ℝ) (r/4)]
    have eq := rb sm
    simp only [add_sub_cancel_left,norm_pow] at eq
    have step : ‖reciprocalZeta (1+q)-q‖≤E*h^2 := by
      apply eq.trans
      dsimp [E]; nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg q) hq 2) hB.1.le]
    refine ⟨step,?_⟩
    have tri := norm_sub_norm_le (reciprocalZeta (1+q)) q
    dsimp [D,E] at *; nlinarith [mul_nonneg (by positivity : 0≤4*B*h) (sub_nonneg.mpr h1)]
  let x := α+u
  let y := β+v
  let U := reciprocalZeta (1+x)
  let V := reciprocalZeta (1+y)
  let F := arithFactor (1/2+v) (1/2+α) (1/2+u) (1/2+β)
  have xn : ‖x‖≤2*h := (norm_add_le ..).trans (by linarith)
  have yn : ‖y‖≤2*h := (norm_add_le ..).trans (by linarith)
  obtain ⟨ux,u1⟩ := one x xn
  obtain ⟨vy,v1⟩ := one y yn
  have af := arith hp h8 v α u β hv ha hu hb
  change ‖U*V*F-x*y‖≤_
  rw [show U*V*F-x*y=U*V*(F-1)+(U-x)*V+x*(V-y) by ring]
  apply (norm_add_le ..).trans
  have a := mul_le_mul (mul_le_mul u1 v1 (norm_nonneg _) (by dsimp [D,E]; positivity)) af (norm_nonneg _) (by dsimp [D,E]; positivity)
  have b := mul_le_mul ux v1 (norm_nonneg _) (by dsimp [E]; positivity)
  have c := mul_le_mul xn vy (norm_nonneg _) (by positivity)
  calc
    _ ≤ (‖U*V*(F-1)‖+‖(U-x)*V‖)+‖x*(V-y)‖ := by exact add_le_add_left (norm_add_le ..) _ 
    _ ≤ _ := by simp only [norm_mul]; nlinarith [a,b,c]


open MeasureTheory Metric
private theorem perron_edge_deriv {l r : ℝ} {γ g : ℝ → ℂ} (cg : ContinuousOn g (uIcc l r))
    (cγ : Continuous γ) (p : ℂ) (away : ∀ t ∈ uIcc l r, γ t≠p) (n : ℕ) :
    HasDerivAt (fun q : ℂ ↦ ∫ t in l..r, g t/(γ t-q)^(n+1))
      (((n+1:ℕ):ℂ)*∫ t in l..r, g t/(γ t-p)^(n+2)) p := by
  let S := uIcc l r
  let K := γ '' S
  have op : IsOpen Kᶜ := (isCompact_uIcc.image cγ).isClosed.isOpen_compl
  have pk : p∈Kᶜ := by rintro ⟨t,ht,e⟩; exact away t ht e
  obtain ⟨δ,dp,ball⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds pk)
  let D := closedBall p (δ/2)
  have nz {q : ℂ} (hq : q∈D) {t : ℝ} (ht : t∈S) : γ t-q≠0 := by
    apply sub_ne_zero.mpr; intro e
    exact ball (show q∈Metric.ball p δ from lt_of_le_of_lt (mem_closedBall.mp hq) (by linarith)) ⟨t,ht,e⟩
  let F := fun q t ↦ g t/(γ t-q)^(n+1)
  let G := fun (q : ℂ) t ↦ ((n+1:ℕ):ℂ)*(g t/(γ t-q)^(n+2))
  have fc {q : ℂ} (hq : q∈D) (k : ℕ) : ContinuousOn (fun t ↦ g t/(γ t-q)^k) S :=
    cg.div (((cγ.sub continuous_const).pow _).continuousOn) (fun _ ht ↦ pow_ne_zero _ (nz hq ht))
  have dm : p∈D := mem_closedBall_self (by positivity)
  have cc : ContinuousOn (fun z : ℂ×ℝ ↦ G z.1 z.2) (D ×ˢ S) := by
    apply continuousOn_const.mul
    have m : MapsTo (Prod.snd : ℂ×ℝ → ℝ) (D ×ˢ S) S := fun _ hu ↦ hu.2
    apply (cg.comp continuous_snd.continuousOn m).div
    · exact (((cγ.comp continuous_snd).sub continuous_fst).pow _).continuousOn
    · exact fun _ hu ↦ pow_ne_zero _ (nz hu.1 hu.2)
  obtain ⟨B,hB⟩ := ((ProperSpace.isCompact_closedBall p (δ/2)).prod (isCompact_uIcc (a:=l) (b:=r))).exists_bound_of_continuousOn cc
  have der (q : ℂ) (hq : q∈D) (t : ℝ) (ht : t∈S) : HasDerivAt (fun u ↦ F u t) (G q t) q := by
    have d := ((hasDerivAt_const q (g t)).div ((((hasDerivAt_id q).const_sub (γ t))).pow (n+1))
      (pow_ne_zero _ (nz hq ht)))
    apply d.congr_deriv
    dsimp only [G,id_eq]
    simp only [Pi.pow_apply]; push_cast; field_simp [nz hq ht]; ring
  have nh : D∈𝓝 p := closedBall_mem_nhds p (by positivity)
  have eq := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume) (a:=l) (b:=r) (F:=F) (F':=G) (bound:=fun _ ↦ B)
    nh (Filter.mem_of_superset nh fun q hq ↦ ((fc hq (n+1)).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((fc dm _).intervalIntegrable) (((continuousOn_const.mul (fc dm (n+2))).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (ae_of_all _ fun t ht q hq ↦ hB (q,t) ⟨hq,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (ae_of_all _ fun t ht q hq ↦ der q hq t (uIoc_subset_uIcc ht))
  simpa only [G,intervalIntegral.integral_const_mul] using eq.2

private theorem perron_rect_deriv {z w p : ℂ} {f : ℂ → ℂ} (hf : ContinuousOn f (Salt.SW.closedRect z w))
    (h₁ : z.re<p.re ∧ p.re<w.re) (h₂ : z.im<p.im ∧ p.im<w.im) (n : ℕ) :
    HasDerivAt (fun q ↦ Salt.SW.rectBI z w (fun u ↦ f u/(u-q)^(n+1)))
      (((n+1:ℕ):ℂ)*Salt.SW.rectBI z w (fun u ↦ f u/(u-p)^(n+2))) p := by
  let H := fun (b x : ℝ) ↦ (x:ℂ)+b*I
  let V := fun (b y : ℝ) ↦ (b:ℂ)+y*I
  have hor (b : ℝ) (hb : b∈uIcc z.im w.im) (ne : b≠p.im) :=
    perron_edge_deriv (γ:=H b) (g:=fun t ↦ f (H b t)) (l:=z.re) (r:=w.re)
      (hf.comp (by dsimp [H]; fun_prop) (fun t ht ↦ ⟨by simpa [H] using ht,by simpa [H] using hb⟩))
      (by dsimp [H]; fun_prop) p (fun t _ e ↦ ne (by simpa [H] using congrArg Complex.im e)) n
  have ver (b : ℝ) (hb : b∈uIcc z.re w.re) (ne : b≠p.re) :=
    perron_edge_deriv (γ:=V b) (g:=fun t ↦ f (V b t)) (l:=z.im) (r:=w.im)
      (hf.comp (by dsimp [V]; fun_prop) (fun t ht ↦ ⟨by simpa [V] using hb,by simpa [V] using ht⟩))
      (by dsimp [V]; fun_prop) p (fun t _ e ↦ ne (by simpa [V] using congrArg Complex.re e)) n
  have d := (((hor _ left_mem_uIcc h₂.1.ne).sub (hor _ right_mem_uIcc h₂.2.ne')).add
    ((ver _ right_mem_uIcc h₁.2.ne').const_mul I)).sub ((ver _ left_mem_uIcc h₁.1.ne).const_mul I)
  apply d.congr_deriv
  unfold Salt.SW.rectBI; dsimp only [H,V]; ring

/-- Higher-order Cauchy residue on the finite rectangle swept by one Perron variable. -/
theorem perron_rectangle {z w p : ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Salt.SW.closedRect z w))
    (h₁ : z.re<p.re ∧ p.re<w.re) (h₂ : z.im<p.im ∧ p.im<w.im) (n : ℕ) :
    Salt.SW.rectBI z w (fun u ↦ f u/(u-p)^(n+1)) =
      (2*(Real.pi:ℂ)*I/n.factorial)*iteratedDeriv n f p := by
  induction n generalizing p with
  | zero =>
    simpa using Salt.SW.rectBI_cif_eq hf (h₁.1.trans h₁.2) (h₂.1.trans h₂.2) h₁ h₂
  | succ n ih =>
    have eq : (fun q ↦ Salt.SW.rectBI z w (fun u ↦ f u/(u-q)^(n+1))) =ᶠ[𝓝 p]
        (fun q ↦ (2*(Real.pi:ℂ)*I/n.factorial)*iteratedDeriv n f q) := by
      filter_upwards [(isOpen_Ioo.preimage Complex.continuous_re).mem_nhds h₁,
        (isOpen_Ioo.preimage Complex.continuous_im).mem_nhds h₂] with q qr qi
      exact ih qr qi
    have e := eq.deriv_eq
    rw [(perron_rect_deriv hf.continuousOn h₁ h₂ n).deriv,deriv_const_mul_field,← iteratedDeriv_succ] at e
    rw [Nat.factorial_succ,Nat.cast_mul]
    have nn : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
    have fn : (n.factorial:ℂ)≠0 := by exact_mod_cast n.factorial_ne_zero
    field_simp [nn,fn] at e ⊢
    linear_combination e


/-- A logarithmic rectangle for the two Perron variables. Both the reciprocal factors
are regular and the numerator has a common polylogarithmic majorant on this product. -/
theorem perron_box : ∃ b K A : ℝ, 0<b ∧ 0<K ∧ 1≤A ∧ ∀ {H η d₀ : ℝ}, 1≤H → 0<η →
    η≤1/32 → η≤b/Real.log (3*H+5) → 0<d₀ → ∀ α β : ℂ, ‖α‖ ≤ min η (d₀/2) → ‖β‖ ≤ min η (d₀/2) →
    let D := {z : ℂ | -η≤z.re ∧ (|z.im|≤H ∨ d₀≤z.re)}
    (∀ u ∈ D, ∀ v ∈ D, ‖perronNumerator α β u v‖≤A*(K*(1+Real.log (3*H+5))^5+1+2/d₀)^2) ∧
    (∀ u ∈ D, DifferentiableOn ℂ (perronNumerator α β u) D) ∧
    (∀ v ∈ D, DifferentiableOn ℂ (fun u ↦ perronNumerator α β u v) D) := by
  obtain ⟨d,K,dp,kp,strip⟩ := reciprocal_polylog
  obtain ⟨A,ap,arith⟩ := arithFactor_bounded
  refine ⟨d/2,K,A,by positivity,kp,ap,?_⟩
  intro H η d₀ H1 ep e1 ed d₀p α β ha₀ hb₀ D
  obtain ⟨ha,haR⟩ := le_min_iff.mp ha₀
  obtain ⟨hb,hbR⟩ := le_min_iff.mp hb₀
  let L := 1+Real.log (3*H+5)
  have l0 : 0<Real.log (3*H+5) := Real.log_pos (by linarith)
  have recip {a z : ℂ} (hz : z∈D) (ha : ‖a‖≤η) (haR : ‖a‖≤d₀/2) :
      AnalyticAt ℂ reciprocalZeta (1+(a+z)) ∧ ‖reciprocalZeta (1+(a+z))‖≤K*L^5+1+2/d₀ := by
    obtain ⟨zr,zi⟩ := hz
    have lp₀ : 0<L := by dsimp only [L]; linarith
    rcases zi with zi|zr'
    swap
    · let w : ℂ := 1+(a+z)
      have wr : 1+d₀/2 ≤ w.re := by simp only [w,add_re,one_re]; linarith [(abs_le.mp ((abs_re_le_norm a).trans haR)).1]
      have w1 : w≠1 := by intro e; rw [e] at wr; simp at wr; linarith
      have nz : riemannZeta₁ w≠0 := by
        intro he; apply riemannZeta_ne_zero_of_one_lt_re (show 1<w.re by linarith)
        rw [riemannZeta_eq_inv_sub_mul w1,he,mul_zero]
      refine ⟨reciprocal_analytic nz,?_⟩
      change ‖reciprocalZeta w‖≤_
      rw [reciprocal_agrees w1]
      have B := Salt.SW.norm_zeta_inv_cline_le (by linarith : 1<w.re) w.im
      rw [Complex.re_add_im] at B
      have q := one_div_le_one_div_of_le (by positivity : 0<d₀/2) (show d₀/2≤w.re-1 by linarith)
      rw [one_div_div] at q
      linarith [mul_nonneg kp.le (pow_nonneg lp₀.le 5)]

    have ar := abs_le.mp ((abs_re_le_norm a).trans ha)
    have ai := (abs_im_le_norm a).trans ha
    have hi : |(1+(a+z)).im|≤H+1 := by simp only [add_im,one_im,zero_add]; linarith [abs_add_le a.im z.im]
    have lp : 0<Real.log (3*|(1+(a+z)).im|+2) := Real.log_pos (by linarith [abs_nonneg (1+(a+z)).im])
    have lg : Real.log (3*|(1+(a+z)).im|+2)≤Real.log (3*H+5) := Real.log_le_log (by positivity) (by linarith)
    have el : 2*η≤d/Real.log (3*H+5) := by linarith [show d/2/Real.log (3*H+5)=(d/Real.log (3*H+5))/2 by ring]
    have ee := el.trans (div_le_div_of_nonneg_left dp.le lp lg)
    obtain ⟨ac,bd⟩ := strip (1+(a+z)) (by simp only [add_re,one_re]; linarith)
    refine ⟨ac,bd.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (show 1+Real.log (3*|(1+(a+z)).im|+2)≤L from add_le_add_right lg 1) _) kp.le).trans ?_)⟩
    linarith [show 0<2/d₀ by positivity]
  have rz {z : ℂ} (h : z∈D) : 3/8<(1/2+z).re := by have := h.1; rw [add_re]; norm_num only [Complex.div_ofNat_re,Complex.one_re]; linarith
  have ra {a : ℂ} (h : ‖a‖≤η) : 3/8<(1/2+a).re := by
    have q := (abs_le.mp ((abs_re_le_norm a).trans h)).1
    rw [add_re]; norm_num only [Complex.div_ofNat_re,Complex.one_re]; linarith
  have reg {u v : ℂ → ℂ} (du : Differentiable ℂ u) (dv : Differentiable ℂ v) {z : ℂ}
      (hu : u z∈D) (hv : v z∈D) : DifferentiableAt ℂ (fun z ↦ perronNumerator α β (u z) (v z)) z := by
    let U := {z : ℂ | 3/8<(1/2+u z).re ∧ 3/8<(1/2+v z).re}
    have cu := du.continuous
    have cv := dv.continuous
    have op : IsOpen U := by
      change IsOpen ({z : ℂ | (3/8:ℝ)<(1/2+u z).re} ∩ {z : ℂ | (3/8:ℝ)<(1/2+v z).re})
      apply IsOpen.inter <;> apply isOpen_lt continuous_const <;> fun_prop
    have ad : DifferentiableOn ℂ (fun z ↦ arithFactor (1/2+v z) (1/2+α) (1/2+u z) (1/2+β)) U := by
      apply arithFactor_regular op (by fun_prop) (differentiableOn_const _) (by fun_prop) (differentiableOn_const _)
      exact fun _ hz ↦ ⟨hz.2.le,(ra ha).le,hz.1.le,(ra hb).le⟩
    have l := (recip hu ha haR).1.differentiableAt.comp z (by fun_prop : DifferentiableAt ℂ (fun z ↦ 1+(α+u z)) z)
    have r := (recip hv hb hbR).1.differentiableAt.comp z (by fun_prop : DifferentiableAt ℂ (fun z ↦ 1+(β+v z)) z)
    exact (l.mul r).mul (ad.differentiableAt (op.mem_nhds ⟨rz hu,rz hv⟩))
  refine ⟨?_,fun u hu v hv ↦ (reg (differentiable_const u) differentiable_id hu hv).differentiableWithinAt,
    fun v hv u hu ↦ (reg differentiable_id (differentiable_const v) hu hv).differentiableWithinAt⟩
  intro u hu v hv
  have af := arith _ _ _ _ (rz hv).le (ra ha).le (rz hu).le (ra hb).le
  have lp : 0<L := by dsimp [L]; linarith
  unfold perronNumerator
  rw [norm_mul,norm_mul]
  apply (mul_le_mul (mul_le_mul (recip hu ha haR).2 (recip hv hb hbR).2 (norm_nonneg _) (by positivity)) af (norm_nonneg _) (by positivity)).trans_eq
  dsimp only [L]; ring


def perronWave (x : ℝ) (i : ℕ) (f : ℂ → ℂ) (z : ℂ) := Complex.exp (x*z)*f z/z^(i+2)

private theorem perronWave_major {d x C : ℝ} (dp : 0<d) {f : ℂ → ℂ} (i : ℕ)
    (bound : ∀ z : ℂ, d≤z.re → ‖f z‖≤C) {e : ℝ} (de : d≤e) (t : ℝ) :
    ‖perronWave x i f (vertical e t)‖≤Real.exp (x*e)*C*‖(1:ℂ)/(vertical d t)^(i+2)‖ := by
  have α : 0<‖vertical d t‖ := by apply norm_pos_iff.mpr; intro h; have := congrArg Complex.re h; simp [vertical] at this; linarith
  have le : ‖vertical d t‖≤‖vertical e t‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _),← Real.sqrt_sq (norm_nonneg (vertical e t))]
    apply Real.sqrt_le_sqrt
    simp [Complex.sq_norm,Complex.normSq_apply,vertical]; nlinarith [sq_nonneg (e-d)]
  have ex : ((x:ℂ)*vertical e t).re=x*e := by simp [vertical]
  rw [perronWave,norm_div,norm_mul,Complex.norm_exp,ex,norm_pow,norm_div,norm_one,norm_pow,← mul_div_assoc]
  rw [mul_one]
  exact div_le_div₀ (mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans (bound (vertical e t) (by simpa [vertical] using de))))
    (mul_le_mul_of_nonneg_left (bound _ (by simpa [vertical] using de)) (Real.exp_pos _).le)
    (pow_pos α _) (pow_le_pow_left₀ (norm_nonneg _) le _)

/-- Shift the Perron line to the right without residues. The two horizontal edges
vanish under quadratic decay, including for the lowest logarithmic degree. -/
theorem perron_right_shift {d e x C : ℝ} {f : ℂ → ℂ} (i : ℕ)
    (dp : 0<d) (de : d≤e) (df : DifferentiableOn ℂ f {z | d≤z.re})
    (bound : ∀ z : ℂ, d≤z.re → ‖f z‖≤C) :
    (∫ t, perronWave x i f (vertical e t)) = ∫ t, perronWave x i f (vertical d t) := by
  let g := perronWave x i f
  let D := {z : ℂ | d≤z.re}
  have dg : DifferentiableOn ℂ g D := by
    apply DifferentiableOn.div ((by fun_prop : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (x*z)) D).mul df) (by fun_prop)
    intro z hz; apply pow_ne_zero; intro eq; rw [eq] at hz; change d≤0 at hz; linarith
  have vi {r : ℝ} (hr : d≤r) : Integrable (fun t ↦ g (vertical r t)) := by
    have cv : Continuous (fun t ↦ g (vertical r t)) := by
      apply continuousOn_univ.mp
      have cv1 : Continuous (vertical r) := by unfold vertical; fun_prop
      exact dg.continuousOn.comp cv1.continuousOn
        (fun y _ ↦ (show vertical r y∈D by simpa [D,vertical] using hr))
    exact ((invPower_integrable i dp).norm.const_mul (Real.exp (x*r)*C)).mono' cv.aestronglyMeasurable
      (ae_of_all _ (perronWave_major dp i bound hr))
  let h := fun y ↦ ∫ r in d..e, g (vertical r y)
  let B := Real.exp (|x| * (|d| + |e|))*C
  have C0 : 0≤C := (norm_nonneg _).trans (bound (d:ℂ) (by simp))
  have hbound {H : ℝ} (hH : 1≤H) (y : ℝ) (hy : |y|=H) : ‖h y‖≤B/H^2*|e-d| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr; rw [uIoc_of_le de] at hr
    have rn : |r|≤|d|+|e| := by rw [abs_le]; constructor <;> linarith [le_abs_self e,neg_abs_le d,abs_nonneg d,abs_nonneg e,hr.1,hr.2]
    have ex : ((x:ℂ)*vertical r y).re=x*r := by simp [vertical]
    have z := abs_im_le_norm (vertical r y); simp only [vertical,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add,hy] at z
    have powle : H^2≤‖vertical r y‖^(i+2) :=
      (pow_le_pow_left₀ (by linarith) z 2).trans (pow_le_pow_right₀ (hH.trans z) (by omega))
    unfold g perronWave; rw [norm_div,norm_pow,norm_mul,Complex.norm_exp,ex]
    apply div_le_div₀ (by dsimp [B]; positivity) _ (by positivity) powle
    apply mul_le_mul _ (bound _ (by simpa [vertical] using hr.1.le)) (norm_nonneg _) (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr ((le_abs_self (x*r)).trans (by rw [abs_mul]; gcongr))
  have to0 : Tendsto (fun H : ℝ ↦ B/H^2*|e-d|) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=B)).div_atTop (tendsto_pow_atTop (α:=ℝ) (n:=2) (by decide))).mul_const |e-d|
  have hor (sign : ℝ→ℝ) (hy : ∀ H≥1, |sign H|=H) : Tendsto (fun H ↦ h (sign H)) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_ge_atTop (1:ℝ)).mono fun H hH ↦ hbound hH _ (hy _ hH)) to0
  have l := (((hor (-·) (fun H hH ↦ by simp [abs_of_nonneg (by linarith : 0≤H)])).sub
    (hor id (fun H hH ↦ abs_of_nonneg (by change 0≤H; linarith)))).add
    ((intervalIntegral_tendsto_integral (vi de) tendsto_neg_atTop_atBot tendsto_id).const_mul I)).sub
    ((intervalIntegral_tendsto_integral (vi (le_refl d)) tendsto_neg_atTop_atBot tendsto_id).const_mul I)
  have zero (H : ℝ) : Salt.SW.rectBI ⟨d,-H⟩ ⟨e,H⟩ g=0 := by
    apply Salt.SW.rectBI_eq_zero_of_differentiableOn (dg.mono ?_)
    intro z hz; have h := hz.1; change z.re∈uIcc d e at h; rw [uIcc_of_le de] at h; exact h.1
  have q : Tendsto (fun H : ℝ ↦ Salt.SW.rectBI ⟨d,-H⟩ ⟨e,H⟩ g) atTop (𝓝 0) := by simp only [zero]; exact tendsto_const_nhds
  have E := tendsto_nhds_unique (by simpa only [Salt.SW.rectBI,h,vertical,id_eq,Pi.neg_apply] using l :
    Tendsto (fun H : ℝ ↦ Salt.SW.rectBI ⟨d,-H⟩ ⟨e,H⟩ g) atTop _) q
  simpa only [g,vertical,sub_zero,zero_add,sub_eq_zero,mul_right_inj' I_ne_zero] using E

/-- If n>M, x=log(M/n)<0. Closing one Perron contour then gives exactly zero. -/
theorem perron_vanish_to_right {d x C : ℝ} {f : ℂ → ℂ} (i : ℕ)
    (dp : 0<d) (xn : x<0) (df : DifferentiableOn ℂ f {z | d≤z.re})
    (bound : ∀ z : ℂ, d≤z.re → ‖f z‖≤C) :
    (∫ t, perronWave x i f (vertical d t))=0 := by
  let B := ∫ t : ℝ, ‖(1:ℂ)/(vertical d t)^(i+2)‖
  have h : ∀ᶠ r : ℝ in atTop, ‖∫ t, perronWave x i f (vertical d t)‖≤ Real.exp (x*r)*C*B := by
    filter_upwards [eventually_ge_atTop d] with r hr
    rw [← perron_right_shift i dp hr df bound]
    exact (norm_integral_le_of_norm_le ((invPower_integrable i dp).norm.const_mul (Real.exp (x*r)*C))
      (ae_of_all _ (perronWave_major dp i bound hr))).trans_eq (integral_const_mul ..)
  have l := ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg xn)).mul_const C).mul_const B
  have eq := le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using l : Tendsto (fun r : ℝ ↦ Real.exp (x*r)*C*B) atTop (𝓝 0)) h
  exact norm_le_zero_iff.mp eq


/-- Normalized Cauchy coefficient functional in one Perron variable. -/
def circleCoeff (r : ℝ) (i : ℕ) (f : ℂ → ℂ) : ℂ :=
  (2*(Real.pi:ℂ)*I)⁻¹ • (∮ z in C(0,r), f z/z^(i+2))

private theorem circleCoeff_bound {r B : ℝ} (rp : 0<r) (i : ℕ) {f : ℂ → ℂ}
    (h : ∀ z : ℂ, ‖z‖=r → ‖f z‖≤B) : ‖circleCoeff r i f‖≤B/r^(i+1) := by
  apply (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const rp.le (C:=B/r^(i+2)) ?_).trans_eq
  · field_simp; ring
  · intro z hz
    have n := mem_sphere_zero_iff_norm.mp hz
    rw [norm_div,norm_pow,n]
    exact div_le_div_of_nonneg_right (h z n) (by positivity)

def localTaylorError (x h : ℝ) (i j : ℕ) (α β : ℂ) :=
  circleCoeff h i fun u ↦ circleCoeff h j fun v ↦ Complex.exp (x*(u+v))*
    (perronNumerator α β u v-(α+u)*(β+v))

theorem localTaylorError_bound : ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ ∀ {h x : ℝ}, 0<h → h≤δ → 0≤x →
    ∀ i j : ℕ, ∀ α β : ℂ, ‖α‖≤h → ‖β‖≤h →
    ‖localTaylorError x h i j α β‖ ≤ Real.exp (2*x*h)*C*h/h^(i+j) := by
  obtain ⟨C,δ,cp,dp,taylor⟩ := perronNumerator_taylor
  refine ⟨C,δ,cp,dp,?_⟩
  intro h x hp hh xp i j α β ha hb
  have bd {u v : ℂ} (hu : ‖u‖=h) (hv : ‖v‖=h) :
      ‖Complex.exp (x*(u+v))*(perronNumerator α β u v-(α+u)*(β+v))‖≤Real.exp (2*x*h)*(C*h^3) := by
    have r := ((Complex.re_le_norm _).trans (norm_add_le u v))
    rw [hu,hv] at r
    rw [norm_mul,Complex.norm_exp,Complex.re_ofReal_mul]
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left r xp]))
      (taylor hp hh α β u v ha hb hu.le hv.le) (norm_nonneg _) (Real.exp_pos _).le
  apply (circleCoeff_bound hp i (fun u hu ↦ circleCoeff_bound hp j (fun v hv ↦ bd hu hv))).trans_eq
  rw [pow_add]; field_simp; ring

/-- Uniform constant for the sum of the actual Taylor-error integrals in the critical
source case i=j=1 (represented by i=j=0). The radius is K/log M. -/
theorem critical_taylor_sum {K : ℝ} (kp : 0<K) :
    ∃ C : ℝ, ∀ᶠ M : ℝ in atTop, ∀ α β : ℂ, ‖α‖≤K/Real.log M → ‖β‖≤K/Real.log M →
    ‖∑ n ∈ Finset.Icc 1 ⌊M⌋₊, localTaylorError (Real.log (M/n)) (K/Real.log M) 0 0 α β / n‖ ≤ C := by
  obtain ⟨B,δ,bp,dp,bd⟩ := localTaylorError_bound
  refine ⟨Real.exp (2*K)*B*(2*K),?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (K/δ))] with M m2 lg
  intro α β ha hb
  let L := Real.log M
  let h := K/L
  have lp : 0<L := Real.log_pos (by linarith)
  have hp : 0<h := div_pos kp lp
  have hd : h≤δ := (div_le_iff₀ lp).mpr (by have := (div_le_iff₀ dp).mp ((le_max_right ..).trans lg); linarith)
  let N := ⌊M⌋₊
  have nf : (N:ℝ)≤M := Nat.floor_le (by linarith)
  have n1 : 1≤N := Nat.le_floor (by norm_num; linarith)
  have hm := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hm
  simp only [Rat.cast_inv,Rat.cast_natCast] at hm
  have e : Real.log N≤L := Real.log_le_log (by exact_mod_cast n1) nf
  let D := Real.exp (2*K)*B
  have d0 : 0<D := by dsimp [D]; positivity
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (D*h)*(n:ℝ)⁻¹ := Finset.sum_le_sum fun n hn ↦ by
      obtain ⟨one,up⟩ := Finset.mem_Icc.mp hn
      have one' : (1:ℝ)≤n := by exact_mod_cast one
      have np : 0<(n:ℝ) := by linarith
      have nm : (n:ℝ)≤M := (Nat.cast_le.mpr up).trans nf
      have x0 := Real.log_nonneg ((one_le_div np).mpr nm)
      have xle : Real.log (M/n)≤L := Real.log_le_log (by positivity) (div_le_self (by linarith) one')
      have ex : 2*Real.log (M/n)*h≤2*K := by
        have := mul_le_mul_of_nonneg_right xle hp.le
        have eq : L*h=K := by dsimp [h]; field_simp
        linarith
      have b := bd hp hd x0 0 0 α β ha hb
      simp only [Nat.zero_add,pow_zero,div_one] at b
      rw [norm_div,Complex.norm_natCast,div_eq_mul_inv]
      gcongr
      exact b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ex) bp.le) hp.le)
    _ = (D*h)*∑ n ∈ Finset.Icc 1 N, (n:ℝ)⁻¹ := (Finset.mul_sum ..).symm
    _ ≤ D*(2*K) := by
      have h1 : 1≤L := (le_max_left ..).trans lg
      have hn := hm.trans (add_le_add_right e 1)
      have eq : h*L=K := by dsimp [h]; field_simp
      calc
        _ ≤ D*h*(2*L) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = D*(2*K) := by rw [← eq]; ring


private theorem numerator_right {α β : ℂ} {d : ℝ} (dp : 0<d) (d1 : d≤1/8)
    (ha : ‖α‖≤d/2) (hb : ‖β‖≤d/2) :
    ∃ B : ℝ, 0≤B ∧ ∀ u v : ℂ, d≤u.re → d≤v.re →
    ‖perronNumerator α β u v‖≤B ∧
    DifferentiableOn ℂ (perronNumerator α β u) {z | d≤z.re} := by
  obtain ⟨A,ap,bd⟩ := arithFactor_bounded
  have shift {a : ℂ} (h : ‖a‖≤d/2) := (abs_le.mp ((abs_re_le_norm a).trans h)).1
  have right {a z : ℂ} (hz : d≤z.re) (h : ‖a‖≤d/2) :
      ‖reciprocalZeta (1+(a+z))‖≤1+1/(d/2) ∧ AnalyticAt ℂ reciprocalZeta (1+(a+z)) := by
    let s : ℂ := 1+(a+z)
    have sr : 1+d/2 ≤ s.re := by simp only [s,add_re,one_re]; linarith [shift h]
    have s1 : s≠1 := by intro e; rw [e] at sr; simp at sr; linarith
    have nz : riemannZeta₁ s≠0 := by
      intro eq; apply riemannZeta_ne_zero_of_one_lt_re (show 1<s.re by linarith); rw [riemannZeta_eq_inv_sub_mul s1,eq,mul_zero]
    refine ⟨?_,reciprocal_analytic nz⟩
    change ‖reciprocalZeta s‖≤_; rw [reciprocal_agrees s1]
    have e := Salt.SW.norm_zeta_inv_cline_le (by linarith : 1<s.re) s.im
    rw [Complex.re_add_im] at e
    exact e.trans (by linarith [one_div_le_one_div_of_le (by positivity : 0<d/2) (show d/2 ≤ s.re-1 by linarith)])
  let B := 1+1/(d/2)
  refine ⟨B*B*A,by dsimp [B]; positivity,?_⟩
  intro u v hu hv
  have r {z : ℂ} (h : -(d/2)≤z.re) : 3/8≤(1/2+z).re := by
    rw [add_re]; norm_num only [Complex.div_ofNat_re,Complex.one_re]; linarith
  have au := right hu ha
  have bv := right hv hb
  constructor
  · unfold perronNumerator; rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul au.1 bv.1 (norm_nonneg _) (by dsimp [B]; positivity))
      (bd _ _ _ _ (r (by linarith)) (r (by linarith [shift ha])) (r (by linarith)) (r (by linarith [shift hb])))
      (norm_nonneg _) (by dsimp [B]; positivity)
  · let D := {z : ℂ | -d/2<z.re}
    have ad : DifferentiableOn ℂ (fun w : ℂ ↦ arithFactor (1/2+w) (1/2+α) (1/2+u) (1/2+β)) D := by
      apply arithFactor_regular (isOpen_lt continuous_const Complex.continuous_re) (by fun_prop)
        (differentiableOn_const _) (differentiableOn_const _) (differentiableOn_const _)
      intro w hw
      change -d/2<w.re at hw
      exact ⟨r (by linarith),r (by linarith [shift ha]),r (by linarith),r (by linarith [shift hb])⟩
    intro w hw; change d≤w.re at hw
    have aw := (right hw hb).2.differentiableAt.comp w (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ 1+(β+z)) w)
    exact (aw.const_mul _).differentiableWithinAt.mul
      (ad.mono (fun z hz ↦ (show -d/2<z.re by change d≤z.re at hz; linarith)) w hw)

set_option maxHeartbeats 1000000 in
private theorem numerator_on_paths (α β : ℂ) {u v : ℝ×ℝ → ℂ} (cu : Continuous u) (cv : Continuous v) :
    StronglyMeasurable (fun p : ℝ×ℝ ↦ perronNumerator α β (u p) (v p)) := by
  let U := fun p : ℝ×ℝ ↦ (1/2:ℂ)+u p
  let V := fun p : ℝ×ℝ ↦ (1/2:ℂ)+v p
  have uc : Continuous U := by unfold U; fun_prop
  have vc : Continuous V := by unfold V; fun_prop
  have ar : StronglyMeasurable (fun p ↦ arithFactor (V p) (1/2+α) (U p) (1/2+β)) := by
    apply StronglyMeasurable.tprod
    intro n
    have nc : (n:ℕ)≠0 := n.prop.ne_zero
    have pw {f : ℝ×ℝ → ℂ} (fc : Continuous f) : Measurable (fun p ↦ dirPower (f p) n) := by
      simp only [dirPower_apply _ nc,one_div,← Complex.cpow_neg]
      apply Continuous.measurable
      fun_prop (disch := first | left; exact_mod_cast nc | exact_mod_cast nc)
    have h := pw vc
    have k := pw uc
    have y := k.mul (measurable_const (a:=dirPower (1/2+α) n))
    have x := h.mul (measurable_const (a:=dirPower (1/2+β) n))
    have hk := h.mul k
    have o : Measurable (fun _ : ℝ×ℝ ↦ (1:ℂ)) := measurable_const
    exact (((((o.add hk).sub x).sub y).mul (o.sub hk)).div ((o.sub x).mul (o.sub y))).stronglyMeasurable
  have rm : Measurable reciprocalZeta := by
    unfold reciprocalZeta
    exact (measurable_id.sub (measurable_const (a:=(1:ℂ)))).div differentiable_riemannZeta₁.continuous.measurable
  have left : Continuous (fun p : ℝ×ℝ ↦ 1+(α+u p)) := by fun_prop
  have right : Continuous (fun p : ℝ×ℝ ↦ 1+(β+v p)) := by fun_prop
  exact (((rm.comp left.measurable).mul (rm.comp right.measurable)).stronglyMeasurable).mul ar


private theorem projection_exchange {M d : ℝ} (mp : 0<M) (dp : 0<d) (i j : ℕ)
    {A : ℕ → ℝ×ℝ → ℂ} {B : ℕ → ℝ} (am : ∀ n, StronglyMeasurable (A n))
    (sum : Summable B) (bound : ∀ n p, ‖A n p‖≤B n) :
    HasSum (fun n ↦ projectLines M d i j (A n)) (projectLines M d i j (fun p ↦ ∑' n, A n p)) := by
  let μ : Measure (ℝ×ℝ) := volume.prod volume
  let k := fun p : ℝ×ℝ ↦ logKernel M d i p.1*logKernel M d j p.2
  have ki : Integrable k μ := (logKernel_integrable mp dp i).mul_prod (logKernel_integrable mp dp j)
  have dom {F : ℝ×ℝ → ℂ} {C : ℝ} (fm : StronglyMeasurable F) (b : ∀ p, ‖F p‖≤C) :
      Integrable (fun p ↦ k p*F p) μ := (ki.norm.mul_const C).mono' (ki.aestronglyMeasurable.mul fm.aestronglyMeasurable)
        (ae_of_all _ fun p ↦ by rw [norm_mul]; gcongr; exact b p)
  have rep {F : ℝ×ℝ → ℂ} (fi : Integrable (fun p ↦ k p*F p) μ) :
      projectLines M d i j F = ∫ p, k p*F p ∂μ := by
    rw [integral_prod _ fi]; simp only [k,projectLines,mul_assoc,integral_const_mul]
  have ai n := dom (am n) (bound n)
  have fs : ∀ p, Summable (fun n ↦ ‖A n p‖) := fun p ↦ sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ bound n p)
  have tot : Summable (fun n ↦ ∫ p, ‖k p*A n p‖ ∂μ) := by
    apply (sum.mul_left (∫ p, ‖k p‖ ∂μ)).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [← integral_mul_const]; exact integral_mono (ai n).norm (ki.norm.mul_const _) (fun p ↦ by rw [norm_mul]; gcongr; exact bound n p)
  have h := hasSum_integral_of_summable_integral_norm ai tot
  simp only [tsum_mul_left] at h
  simp_rw [rep (ai _)]
  rw [rep (dom (StronglyMeasurable.tsum am) fun p ↦
    (norm_tsum_le_tsum_norm (fs p)).trans ((fs p).tsum_le_tsum (fun n ↦ bound n p) sum))]
  exact h


def expandedPerron (Y d : ℝ) (i j : ℕ) (α β : ℂ) :=
  projectLines Y d i j (fun p ↦ perronNumerator α β (vertical d p.1) (vertical d p.2))

private theorem kernel_rescale {M r : ℝ} (mp : 0<M) (rp : 0<r) (d : ℝ) (i : ℕ) (t : ℝ) :
    logKernel M d i t*(r:ℂ)^(-(vertical d t)) = logKernel (M/r) d i t := by
  unfold logKernel
  rw [Complex.cpow_neg,Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg mp.le rp.le]
  ring

private theorem projection_rescale {M r d : ℝ} (mp : 0<M) (rp : 0<r) (i j : ℕ)
    (N : ℝ×ℝ → ℂ) (Z : ℂ) :
    projectLines M d i j (fun p ↦ (r:ℂ)^(-(1+vertical d p.1+vertical d p.2))*N p*Z) =
      Z/(r:ℂ)*projectLines (M/r) d i j N := by
  have rn : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr rp.ne'
  have spl (u v : ℂ) : (r:ℂ)^(-(1+u+v))=(r:ℂ)⁻¹*(r:ℂ)^(-u)*(r:ℂ)^(-v) := by
    simp only [neg_add,Complex.cpow_add _ _ rn,Complex.cpow_neg_one]
  unfold projectLines
  rw [← integral_const_mul]
  apply integral_congr_ae; filter_upwards with y
  rw [← mul_assoc,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae; filter_upwards with z
  rw [spl,← kernel_rescale mp rp d i y,← kernel_rescale mp rp d j z]; ring

private theorem expanded_vanish {Y d : ℝ} (yp : 0<Y) (y1 : Y<1) (dp : 0<d) (d1 : d≤1/8)
    (i j : ℕ) {α β : ℂ} (ha : ‖α‖≤d/2) (hb : ‖β‖≤d/2) : expandedPerron Y d i j α β=0 := by
  obtain ⟨B,_,bound⟩ := numerator_right dp d1 ha hb
  have inner (y : ℝ) : (∫ z, logKernel Y d j z*perronNumerator α β (vertical d y) (vertical d z))=0 := by
    let f := perronNumerator α β (vertical d y)
    have bd := bound (vertical d y) (vertical d 0) (by simp [vertical]) (by simp [vertical])
    have zero := perron_vanish_to_right (f:=f) j dp (Real.log_neg yp y1) bd.2
      (fun v hv ↦ (bound _ v (by simp [vertical]) hv).1)
    have eq (z : ℝ) : logKernel Y d j z*f (vertical d z)=
        ((1/(2*(Real.pi:ℂ)))*((j+1).factorial:ℂ))*perronWave (Real.log Y) j f (vertical d z) := by
      rw [logKernel,perronWave,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr yp.ne'),← Complex.ofReal_log yp.le]; ring
    change (∫ z, logKernel Y d j z*f (vertical d z))=0
    simp_rw [eq]; rw [integral_const_mul,zero,mul_zero]
  simp [expandedPerron,projectLines,inner]

private theorem projection_expand_weighted {M d : ℝ} (mp : 0<M) (dp : 0<d) (d1 : d≤1/8)
    (i j : ℕ) {α β : ℂ} (ha : ‖α‖≤d/2) (hb : ‖β‖≤d/2) (Z : ℂ) :
    projectLines M d i j (fun p ↦ riemannZeta (1+vertical d p.1+vertical d p.2)*
      perronNumerator α β (vertical d p.1) (vertical d p.2)*Z) =
      ∑ n ∈ Finset.range ⌊M⌋₊, Z/((n:ℂ)+1)*expandedPerron (M/(n+1)) d i j α β := by
  let s := fun p : ℝ×ℝ ↦ 1+vertical d p.1+vertical d p.2
  let N := fun p : ℝ×ℝ ↦ perronNumerator α β (vertical d p.1) (vertical d p.2)
  let A := fun n (p : ℝ×ℝ) ↦ dsTerm (s p) n * N p * Z
  obtain ⟨B,b0,bd⟩ := numerator_right dp d1 ha hb
  let b := fun n : ℕ ↦ ((n:ℝ)+1)^(-(1+d+d))
  have sum : Summable b := by
    simpa [b] using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (show -(1+d+d)< -1 by linarith))
  have nz (n : ℕ) : (n:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have major (n p) : ‖A n p‖≤b n*(B*‖Z‖) := by
    have nd : ‖dsTerm (s p) n‖=b n := by
      dsimp [dsTerm,b]; rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp [s,vertical]
    have h := (bd (vertical d p.1) (vertical d p.2) (by simp [vertical]) (by simp [vertical])).1
    dsimp only [A]; rw [norm_mul,norm_mul,nd,← mul_assoc]
    gcongr
  have am (n) : StronglyMeasurable (A n) := by
    apply StronglyMeasurable.mul _ stronglyMeasurable_const
    apply StronglyMeasurable.mul _ (numerator_on_paths α β (by unfold vertical; fun_prop) (by unfold vertical; fun_prop))
    dsimp only [dsTerm,s,vertical]
    apply Continuous.stronglyMeasurable
    fun_prop (disch := first | left; exact nz n | exact nz n)
  have expansion (p) : (∑' n, A n p)=riemannZeta (s p)*N p*Z := by
    have sr : 1<(s p).re := by simp [s,vertical]; linarith
    have sz : ∑' n, dsTerm (s p) n = riemannZeta (s p) := by
      simp only [dsTerm,Complex.cpow_neg,← one_div,zeta_eq_tsum_one_div_nat_add_one_cpow sr]
    simp only [A,tsum_mul_right,sz]
  have h := projection_exchange mp dp i j am (sum.mul_right (B*‖Z‖)) major
  simp_rw [expansion] at h
  change projectLines M d i j (fun p ↦ riemannZeta (s p)*N p*Z)=_
  rw [← h.tsum_eq]
  let term := fun n : ℕ ↦ Z/((n:ℂ)+1)*expandedPerron (M/(n+1)) d i j α β
  have scale (n : ℕ) : projectLines M d i j (A n) = term n := by
    simpa only [A,dsTerm,s,N,term,expandedPerron,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] using
      projection_rescale (d:=d) mp (by positivity : 0<(n:ℝ)+1) i j N Z
  simp_rw [scale]
  apply tsum_eq_sum
  intro n hn; rw [Finset.mem_range,not_lt] at hn
  have nM : M<(n:ℝ)+1 := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.add_le_add_right hn 1)
  dsimp only [term]
  rw [expanded_vanish (by positivity) ((div_lt_one (by positivity)).mpr nM) dp d1 i j ha hb,mul_zero]


/-- Dirichlet expansion of the actual Stage 2A projection, with the cutoff n≤M
proved by closing the right-hand Perron contour. The factorials of Stage 2A are retained. -/
theorem expanded_stage2a_projection {M d : ℝ} (mp : 0<M) (dp : 0<d) (d1 : d≤1/8)
    (i j : ℕ) {α β : ℂ} (ha : ‖α‖≤d/2) (hb : ‖β‖≤d/2) :
    projectLines M d i j (residueAt (1/2+α) (1/2+β) d) =
      ∑ n ∈ Finset.range ⌊M⌋₊, riemannZeta (1+(α+β))/((n:ℂ)+1)*expandedPerron (M/(n+1)) d i j α β := by
  rw [←projection_expand_weighted mp dp d1 i j ha hb]
  apply congrArg (projectLines M d i j)
  funext p
  have ne (a : ℂ) (h : ‖a‖≤d/2) (t : ℝ) : a+vertical d t≠0 := by
    intro e; have r := congrArg Complex.re e; simp [vertical] at r
    linarith [(abs_le.mp ((abs_re_le_norm a).trans h)).1]
  rw [residueAt,factor_stage2a_residue _ _ _ _ (ne _ ha _) (ne _ hb _)]
  unfold perronNumerator
  rw [add_assoc (1:ℂ)]; ring

/-- Young's double Perron integral with both factorials supplied by the Stage 2A kernels. -/
def factorialPerronJ (M d : ℝ) (i j : ℕ) (α β : ℂ) :=
  projectLines M d i j (fun p ↦ riemannZeta (1+vertical d p.1+vertical d p.2)*
    perronNumerator α β (vertical d p.1) (vertical d p.2))

theorem factorialPerronJ_expand {M d : ℝ} (mp : 0<M) (dp : 0<d) (d1 : d≤1/8)
    (i j : ℕ) {α β : ℂ} (ha : ‖α‖≤d/2) (hb : ‖β‖≤d/2) :
    factorialPerronJ M d i j α β=∑ n ∈ Finset.range ⌊M⌋₊, expandedPerron (M/(n+1)) d i j α β/((n:ℂ)+1) := by
  simpa only [factorialPerronJ,mul_one,one_div,div_eq_inv_mul] using projection_expand_weighted mp dp d1 i j ha hb 1

private theorem perron_truncate {H B : ℝ} (hH : 1≤H) {g : ℝ → ℂ} (gi : Integrable g)
    (bound : ∀ t, H≤|t| → ‖g t‖≤B/t^2) :
    ‖(∫ t, g t)-(∫ t in -H..H, g t)‖≤2*B/H := by
  have hp : 0<H := by linarith
  have ii : IntegrableOn (fun t : ℝ ↦ t^(-(2:ℝ))) (Ioi H) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hp
  have tail (f : ℝ → ℂ) (h : ∀ t>H, ‖f t‖≤B/t^2) : ‖∫ t in Ioi H, f t‖≤B/H := by
    apply (norm_integral_le_of_norm_le (ii.const_mul B) ?_).trans_eq
    · rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hp]
      norm_num; rw [Real.rpow_neg_one]; ring
    · apply (ae_restrict_iff' measurableSet_Ioi).mpr
      filter_upwards with t ht
      simpa [Real.rpow_neg (hp.trans ht).le,Real.rpow_two,div_eq_mul_inv] using h t ht
  have up := tail g (fun t ht ↦ bound t (by rw [abs_of_pos (hp.trans ht)]; linarith))
  have lo := tail (fun t ↦ g (-t)) (fun t ht ↦ by simpa using bound (-t) (by rw [abs_neg,abs_of_pos (hp.trans ht)]; linarith))
  rw [integral_comp_neg_Ioi] at lo
  have split := intervalIntegral.integral_Iic_add_Ioi (b:=H) gi.integrableOn gi.integrableOn
  have mid := intervalIntegral.integral_Iic_sub_Iic (a:=-H) (b:=H) gi.integrableOn gi.integrableOn
  rw [← split,← mid,show (∫ t in Iic H, g t)+(∫ t in Ioi H, g t)-((∫ t in Iic H, g t)-(∫ t in Iic (-H), g t))=
    (∫ t in Iic (-H), g t)+(∫ t in Ioi H, g t) by ring]
  exact (norm_add_le ..).trans ((add_le_add lo up).trans_eq (by ring))

/-- Error budget for one Perron shift across the origin. The right tail, the two
horizontal edges and the left vertical edge are all included. -/
theorem perron_slice_error {d η r H x B A : ℝ} (i : ℕ) {f : ℂ → ℂ}
    (dp : 0<d) (ep : 0<η) (rp : 0<r) (hH : 1≤H) (xp : 0≤x)
    (dr : r≤d) (er : r≤η) (hr : r≤H)
    (df : DifferentiableOn ℂ f (Salt.SW.closedRect ⟨-η,-H⟩ ⟨d,H⟩))
    (box : ∀ z ∈ Salt.SW.closedRect ⟨-η,-H⟩ ⟨d,H⟩, ‖f z‖≤A)
    (right : ∀ t : ℝ, ‖f (vertical d t)‖≤B)
    (gi : Integrable (fun t ↦ perronWave x i f (vertical d t))) :
    ‖(∫ t, perronWave x i f (vertical d t))-2*(Real.pi:ℂ)*circleCoeff r i (fun z ↦ Complex.exp (x*z)*f z)‖ ≤
      2*(Real.exp (x*d)*B)/H +
      2*(Real.exp (x*d)*A/H^2)*(d+η) +
      (Real.exp (-x*η)*A/η^(i+2))*(2*H) := by
  let p : ℂ := ⟨-η,-H⟩
  let q : ℂ := ⟨d,H⟩
  let F := fun z : ℂ ↦ Complex.exp (x*z)*f z
  let g := perronWave x i f
  have reg : DifferentiableOn ℂ F (Salt.SW.closedRect p q) := (by fun_prop : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (x*z)) _).mul df
  have mem {z : ℂ} (re : -η≤z.re ∧ z.re≤d) (im : -H≤z.im ∧ z.im≤H) :
      z∈Salt.SW.closedRect p q := by
    change z.re∈uIcc (-η) d ∧ z.im∈uIcc (-H) H
    rw [uIcc_of_le (by linarith),uIcc_of_le (by linarith)]; exact ⟨re,im⟩
  have within : closedBall (0:ℂ) r⊆Salt.SW.closedRect p q := by
    intro z hz
    have zz := mem_closedBall_zero_iff.mp hz
    have l := abs_le.mp ((abs_re_le_norm z).trans zz)
    have h := abs_le.mp ((abs_im_le_norm z).trans zz)
    exact mem ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  let R := circleCoeff r i F
  have rect : Salt.SW.rectBI p q g=(2*(Real.pi:ℂ)*I)*R := by
    have rec' := perron_rectangle (p:=0) reg (by change -η<0 ∧ 0<d; constructor <;> linarith)
      (by change -H<0 ∧ 0<H; constructor <;> linarith) (i+1)
    have c := (reg.mono within).circleIntegral_one_div_sub_center_pow_smul rp (i+1)
    simp only [sub_zero,smul_eq_mul,one_div,← div_eq_inv_mul] at c
    change Salt.SW.rectBI p q (fun z ↦ F z/z^(i+2))=_
    simp only [sub_zero] at rec'; rw [rec']
    dsimp only [R,circleCoeff]; rw [smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (by simp [Real.pi_ne_zero]),one_mul]; exact c.symm
  have A0 : 0≤A := (norm_nonneg _).trans (box 0 (mem ⟨by simp; linarith,by simp; linarith⟩ ⟨by simp; linarith,by simp; linarith⟩))
  have B0 : 0≤B := (norm_nonneg _).trans (right 0)
  have normg (l t) : ‖g (vertical l t)‖= Real.exp (x*l)*‖f (vertical l t)‖/‖vertical l t‖^(i+2) := by
    simp [g,perronWave,Complex.norm_exp,vertical]
  have ypow {t : ℝ} (ht : 1≤|t|) (l : ℝ) : |t|^2≤‖vertical l t‖^(i+2) := by
    have v : |t|≤‖vertical l t‖ := by simpa [vertical] using abs_im_le_norm (vertical l t)
    exact (pow_le_pow_left₀ (abs_nonneg t) v 2).trans (pow_le_pow_right₀ (ht.trans v) (by omega))
  have trunc := perron_truncate hH gi (B:=Real.exp (x*d)*B) (fun t ht ↦ by
    rw [normg,← sq_abs t]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (right t) (Real.exp_pos _).le)
      (by have := hH.trans ht; positivity) (ypow (hH.trans ht) d))
  let hor := fun t ↦ ∫ l : ℝ in -η..d, g (vertical l t)
  have he {t : ℝ} (ht : |t|=H) : ‖hor t‖≤(Real.exp (x*d)*A/H^2)*(d+η) := by
    have len : |d- -η|=d+η := by rw [abs_of_pos (by linarith)]; ring
    rw [← len]; apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro l hl; rw [uIoc_of_le (by linarith)] at hl
    have zz : vertical l t∈Salt.SW.closedRect p q := mem (by simpa [vertical] using And.intro hl.1.le hl.2) (by simpa [vertical] using abs_le.mp ht.le)
    rw [normg]
    exact div_le_div₀ (by positivity) (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl.2 xp)) (box _ zz) (norm_nonneg _) (Real.exp_pos _).le)
      (by positivity) (by simpa [ht] using ypow (hH.trans ht.ge) l)
  let line := fun l ↦ ∫ t : ℝ in -H..H, g (vertical l t)
  have le' : ‖line (-η)‖≤(Real.exp (-x*η)*A/η^(i+2))*(2*H) := by
    rw [show 2*H=|H- -H| by rw [abs_of_pos (by linarith)]; ring]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht; rw [uIoc_of_le (by linarith)] at ht
    have zz : vertical (-η) t∈Salt.SW.closedRect p q := mem (by simp [vertical]; linarith) (by simpa [vertical] using And.intro ht.1.le ht.2)
    have en : η≤‖vertical (-η) t‖ := by simpa [vertical,abs_of_pos ep] using abs_re_le_norm (vertical (-η) t)
    rw [normg,show x*(-η)= -x*η by ring]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (box _ zz) (Real.exp_pos _).le)
      (by positivity) (pow_le_pow_left₀ ep.le en _)
  change hor (-H)-hor H+I*line d-I*line (-η)=2*Real.pi*I*R at rect
  have diff : I*(line d-2*Real.pi*R) = hor H-hor (-H)+I*line (-η) := by linear_combination rect
  have mag := congrArg norm diff
  rw [norm_mul,Complex.norm_I,one_mul] at mag
  have both := norm_add_le (hor H-hor (-H)) (I*line (-η))
  rw [norm_mul,Complex.norm_I,one_mul] at both
  have edges := norm_sub_le (hor H) (hor (-H))
  change ‖(∫ t, g (vertical d t))-2*Real.pi*R‖≤_
  have tri := norm_add_le ((∫ t, g (vertical d t))-line d) (line d-2*Real.pi*R)
  rw [sub_add_sub_cancel] at tri
  change ‖(∫ t, g (vertical d t))-line d‖≤_ at trunc
  linarith [he (t:=H) (abs_of_pos (by linarith)),he (t:=-H) (by simp [abs_of_pos (by linarith : 0<H)])]


/-- Harmonic sum in (6.4) minus its integral, uniformly also at nonintegral M.
The power k of the endpoint logarithm is saved relative to the main term. -/
theorem harmonic_log_polynomial (k : ℕ) {M : ℝ} (hm : 1≤M) :
    |(∑ n ∈ Finset.Icc 1 ⌊M⌋₊, Real.log (M/n)^k/n) - Real.log M^(k+1)/(k+1)| ≤ Real.log M^k := by
  let N := ⌊M⌋₊
  let f := fun x : ℝ ↦ (Real.log M-Real.log x)^k/x
  let L := Real.log M
  have mp : 0<M := by linarith
  have n₁ : 1≤N := Nat.le_floor (by simpa using hm)
  have nf : (N:ℝ)≤M := Nat.floor_le mp.le
  have np : (1:ℝ)≤N := by exact_mod_cast n₁
  have fc : ContinuousOn f (Icc 1 M) := by
    apply ContinuousOn.div
    · apply ContinuousOn.pow
      exact continuousOn_const.sub (Real.continuousOn_log.mono (fun x hx ↦ (by have := hx.1; change x≠0; linarith)))
    · exact continuous_id.continuousOn
    · intro x hx; linarith [hx.1]
  have nn {x : ℝ} (x₁ : 1≤x) (xM : x≤M) : 0≤f x := div_nonneg
    (pow_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) xM)) _) (by linarith)
  have anti : AntitoneOn f (Icc 1 M) := by
    intro x hx y hy xy
    apply div_le_div₀ (pow_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith [hx.1]) hx.2)) _)
      (pow_le_pow_left₀ (sub_nonneg.mpr (Real.log_le_log (by linarith [hy.1]) hy.2))
        (sub_le_sub_left (Real.log_le_log (by linarith [hx.1]) xy) _) _) (by linarith [hx.1]) xy
  have antiN : AntitoneOn f (Icc ((1:ℕ):ℝ) N) := anti.mono (by simp; exact Icc_subset_Icc_right nf)
  have lo := antiN.integral_le_sum_Ico n₁
  have hi := antiN.sum_le_integral_Ico n₁
  let S := ∑ n ∈ Finset.Icc 1 N, f n
  have upS : S≤f 1+∫ t in 1..(N:ℝ), f t := by
    have e : S=f 1+∑ n ∈ Finset.Ico 1 N, f ↑(n+1) := by
      dsimp only [S]
      rw [← Finset.insert_left_Ioc n₁,Finset.sum_insert (by simp)]
      simp only [Nat.cast_one]; congr 1
      rw [← Finset.Icc_add_one_left_eq_Ioc,← Finset.Ico_succ_right_eq_Icc]
      simpa only [Nat.succ_eq_succ,Nat.succ_eq_add_one,Nat.add_comm 1] using (Finset.sum_Ico_add (fun n : ℕ ↦ f n) 1 N 1).symm
    rw [e]; simpa using add_le_add_right hi (f 1)
  have lowS : (∫ t in 1..(N:ℝ), f t)≤S := by
    apply le_trans (by simpa using lo)
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
    intro n hn _; have ⟨hn₁,hnN⟩ := Finset.mem_Icc.mp hn
    exact nn (by exact_mod_cast hn₁) ((Nat.cast_le.mpr hnN).trans nf)
  have ui {a b : ℝ} (h : 1≤a) (ab : a≤b) (hb : b≤M) : IntervalIntegrable f volume a b :=
    (fc.mono (by rw [uIcc_of_le ab]; exact Icc_subset_Icc h hb)).intervalIntegrable
  have u := ui np nf le_rfl
  have pos : 0≤∫ t in (N:ℝ)..M, f t := intervalIntegral.integral_nonneg nf (fun x hx ↦ nn (np.trans hx.1) hx.2)
  have last : (∫ t in (N:ℝ)..M, f t)≤f 1 := by
    have est := intervalIntegral.integral_mono_on nf u (intervalIntegrable_const (b:=M) (c:=f 1)) (fun t ht ↦
      anti ⟨le_rfl,hm⟩ ⟨np.trans ht.1,ht.2⟩ (np.trans ht.1))
    simp only [intervalIntegral.integral_const,smul_eq_mul] at est
    exact est.trans (mul_le_of_le_one_left (nn le_rfl hm) (by linarith [Nat.lt_floor_add_one M]))
  have der (t : ℝ) (ht : t∈uIcc 1 M) :
      HasDerivAt (fun x ↦ -((L-Real.log x)^(k+1))/(k+1)) (f t) t := by
    rw [uIcc_of_le hm] at ht
    have htp : 0<t := by linarith [ht.1]
    have d := ((((Real.hasDerivAt_log htp.ne').const_sub L).pow (k+1)).neg).div_const ((k:ℝ)+1)
    apply d.congr_deriv
    simp only [Nat.add_sub_cancel,Nat.cast_succ,f,L]; field_simp
  have integ := intervalIntegral.integral_eq_sub_of_hasDerivAt der (ui le_rfl hm le_rfl)
  simp [L] at integ
  have full := intervalIntegral.integral_add_adjacent_intervals (ui le_rfl np nf) u
  have at₁ : f 1=L^k := by simp [f,L]
  have eqS : (∑ n ∈ Finset.Icc 1 N, Real.log (M/n)^k/n) = S := by
    apply Finset.sum_congr rfl; intro n hn
    rw [Real.log_div mp.ne' (by exact_mod_cast (show 0<n from (Finset.mem_Icc.mp hn).1).ne' : (n:ℝ)≠0)]
  rw [eqS,abs_le]
  change -L^k≤S-L^(k+1)/(k+1) ∧ S-L^(k+1)/(k+1)≤L^k
  rw [neg_div,neg_neg] at integ
  change (∫ y in (1:ℝ)..M, f y)=L^(k+1)/(k+1) at integ
  rw [← integ,← full,← at₁]
  constructor <;> linarith only [upS,lowS,pos,last]


private def productForm (μ ν : Measure ℝ) (k l : ℝ → ℂ) (F : ℝ → ℝ → ℂ) :=
  ∫ s, k s*(∫ t, l t*F s t ∂ν) ∂μ

private theorem productForm_integrable {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {k l : ℝ → ℂ} {F : ℝ → ℝ → ℂ} (ki : Integrable k μ) (li : Integrable l ν)
    (fm : StronglyMeasurable (Function.uncurry F)) {B : ℝ} (bd : ∀ s t, ‖F s t‖≤B) :
    Integrable (fun p : ℝ×ℝ ↦ k p.1*(l p.2*F p.1 p.2)) (μ.prod ν) := by
  have h := ki.mul_prod li
  simp_rw [← mul_assoc]
  exact (h.norm.mul_const B).mono' (h.aestronglyMeasurable.mul fm.aestronglyMeasurable)
    (ae_of_all _ fun p ↦ by rw [norm_mul]; gcongr; exact bd ..)

private theorem productForm_flip {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {k l : ℝ → ℂ}
    {F : ℝ → ℝ → ℂ} (h : Integrable (fun p : ℝ×ℝ ↦ k p.1*(l p.2*F p.1 p.2)) (μ.prod ν)) :
    productForm μ ν k l F = productForm ν μ l k (fun t s ↦ F s t) := by
  have eq := integral_integral_swap (f:=fun s t ↦ k s*(l t*F s t)) h
  simp_rw [integral_const_mul] at eq
  unfold productForm
  rw [eq]
  apply integral_congr_ae; filter_upwards with t
  rw [← integral_const_mul]
  apply integral_congr_ae; filter_upwards with s; ring

private theorem productForm_sub {μ ν ν' : Measure ℝ} [SFinite μ] [SFinite ν] [SFinite ν']
    {k l m : ℝ → ℂ} {F G : ℝ → ℝ → ℂ} (ki : Integrable k μ)
    (f : Integrable (fun p : ℝ×ℝ ↦ k p.1*(l p.2*F p.1 p.2)) (μ.prod ν))
    (g : Integrable (fun p : ℝ×ℝ ↦ k p.1*(m p.2*G p.1 p.2)) (μ.prod ν')) {E : ℝ}
    (edge : ∀ s, ‖(∫ t, l t*F s t ∂ν)-(∫ t, m t*G s t ∂ν')‖≤E) :
    ‖productForm μ ν k l F - productForm μ ν' k m G‖ ≤ (∫ s, ‖k s‖ ∂μ)*E := by
  have fi := f.integral_prod_left
  have gi := g.integral_prod_left
  simp only [integral_const_mul] at fi gi
  unfold productForm; rw [← integral_sub fi gi]
  apply (norm_integral_le_of_norm_le (ki.norm.mul_const E) ?_).trans_eq (integral_mul_const ..)
  filter_upwards with s
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (edge s) (norm_nonneg _)

private theorem integral_kernel_power {d : ℝ} (dp : 0<d) (i : ℕ) :
    (∫ t : ℝ, ‖(1:ℂ)/(vertical d t)^(i+2)‖) ≤ Real.pi/d^(i+1) := by
  have major := (integrable_inv_one_add_mul_sq (inv_ne_zero dp.ne')).const_mul (1/d^(i+2))
  apply (integral_mono (invPower_integrable i dp).norm major ?_).trans_eq
  · rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos (inv_pos.mpr dp)]; field_simp; ring
  · intro t
    let z := vertical d t
    have sz : d≤‖z‖ := by simpa [z,vertical] using Complex.re_le_norm z
    have sq : ‖z‖^2=d^2+t^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; simp [z,vertical]; ring
    change ‖(1:ℂ)/z^(i+2)‖ ≤ (1/d^(i+2))*(1+(d⁻¹*t)^2)⁻¹
    rw [norm_div,norm_one,norm_pow,pow_add,sq,pow_add]
    have zp : 0<‖z‖ := dp.trans_le sz
    field_simp; exact pow_le_pow_left₀ dp.le sz i

private def lineWeight (d x : ℝ) (i : ℕ) (t : ℝ) := perronWave x i (fun _ ↦ 1) (vertical d t)
private def angleWeight (r x : ℝ) (i : ℕ) (t : ℝ) :=
  (2*(Real.pi:ℂ)*I)⁻¹*(circleMap 0 r t*I)*perronWave x i (fun _ ↦ 1) (circleMap 0 r t)
private def angles : Measure ℝ := volume.restrict (Ioc 0 (2*Real.pi))

private theorem angle_rep (r x : ℝ) (i : ℕ) (f : ℂ → ℂ) :
    circleCoeff r i (fun z ↦ Complex.exp (x*z)*f z)= ∫ t, angleWeight r x i t*f (circleMap 0 r t) ∂angles := by
  unfold circleCoeff circleIntegral angles angleWeight perronWave
  simp only [smul_eq_mul,deriv_circleMap,intervalIntegral.integral_of_le Real.two_pi_pos.le,← integral_const_mul]
  apply integral_congr_ae; filter_upwards with t; ring

private theorem line_rep (d x : ℝ) (i : ℕ) (f : ℂ → ℂ) (t : ℝ) :
    perronWave x i f (vertical d t) = lineWeight d x i t*f (vertical d t) := by
  unfold lineWeight perronWave; ring

private theorem line_mass {d : ℝ} (dp : 0<d) (x : ℝ) (i : ℕ) :
    Integrable (lineWeight d x i) ∧ (∫ t, ‖lineWeight d x i t‖)≤ Real.exp (x*d)*Real.pi/d^(i+1) := by
  have eq (t) : ‖lineWeight d x i t‖ = Real.exp (x*d)*‖(1:ℂ)/(vertical d t)^(i+2)‖ := by
    simp [lineWeight,perronWave,Complex.norm_exp,vertical,div_eq_mul_inv]
  have cv : Continuous (lineWeight d x i) := by
    unfold lineWeight perronWave vertical; fun_prop (disch := intros; apply pow_ne_zero; intro e; have v := congrArg Complex.re e; simp at v; linarith)
  refine ⟨((invPower_integrable i dp).norm.const_mul _).mono' cv.aestronglyMeasurable (ae_of_all _ fun t ↦ (eq t).le),?_⟩
  simp_rw [eq]; rw [integral_const_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (integral_kernel_power dp i) (Real.exp_pos _).le

private theorem angle_mass {r : ℝ} (rp : 0<r) {x : ℝ} (xp : 0≤x) (i : ℕ) :
    Integrable (angleWeight r x i) angles ∧ (∫ t, ‖angleWeight r x i t‖ ∂angles)≤ Real.exp (x*r)/r^(i+1) := by
  let B := (2*Real.pi)⁻¹*r*Real.exp (x*r)/r^(i+2)
  have c : Continuous (angleWeight r x i) := by
    unfold angleWeight perronWave; fun_prop (disch := intros; exact pow_ne_zero _ (circleMap_ne_center rp.ne'))
  have bd (t : ℝ) : ‖angleWeight r x i t‖≤B := by
    have z : ‖circleMap 0 r t‖=r := by simp [abs_of_pos rp]
    have le := Complex.re_le_norm (circleMap 0 r t)
    rw [z] at le
    dsimp only [angleWeight,perronWave,B]
    simp only [norm_mul,norm_inv,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat,abs_of_pos Real.pi_pos,
      norm_div,norm_pow,z,Complex.norm_exp,Complex.re_ofReal_mul]
    rw [← mul_div_assoc]; gcongr
  have iB : Integrable (fun _ : ℝ ↦ B) angles := integrableOn_const (measure_Ioc_lt_top (μ:=volume)).ne
  refine ⟨iB.mono' c.aestronglyMeasurable (ae_of_all _ bd),?_⟩
  apply (integral_mono_of_nonneg (ae_of_all _ fun t ↦ norm_nonneg _) iB (ae_of_all _ bd)).trans_eq
  change (∫ _ in Ioc (0:ℝ) (2*Real.pi), B)=_
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left Real.two_pi_pos.le,smul_eq_mul]
  dsimp only [B]; field_simp [Real.pi_ne_zero]; ring


private instance : IsFiniteMeasure angles := ⟨by rw [angles,Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

def sliceBudget (x d η H A : ℝ) (i : ℕ) :=
  2*(Real.exp (x*d)*A)/H + 2*(Real.exp (x*d)*A/H^2)*(d+η) + Real.exp (-x*η)*A/η^(i+2)*(2*H)

def circleMain (r x : ℝ) (i j : ℕ) (α β : ℂ) :=
  circleCoeff r i fun u ↦ Complex.exp (x*u)*circleCoeff r j fun v ↦
    Complex.exp (x*v)*perronNumerator α β u v

set_option maxHeartbeats 1500000 in
private theorem mixed_to_circles {α β : ℂ} {d η r H x A : ℝ} (i j : ℕ)
    (dp : 0<d) (ep : 0<η) (rp : 0<r) (hH : 1≤H) (xp : 0≤x) (ap : 0≤A)
    (dr : r≤d) (er : r≤η) (rh : r≤H)
    (D : Set ℂ) (rect : Salt.SW.closedRect ⟨-η,-H⟩ ⟨d,H⟩ ⊆ D)
    (line : ∀ t, vertical d t∈D) (circle : ∀ t, circleMap 0 r t∈D)
    (bound : ∀ u ∈ D, ∀ v ∈ D, ‖perronNumerator α β u v‖≤A)
    (regV : ∀ u ∈ D, DifferentiableOn ℂ (perronNumerator α β u) D)
    (regU : ∀ v ∈ D, DifferentiableOn ℂ (fun u ↦ perronNumerator α β u v) D) :
    let a := lineWeight d x
    let F := perronNumerator α β
    ‖productForm volume volume (a i) (a j) (fun s t ↦ F (vertical d s) (vertical d t))-
      (2*(Real.pi:ℂ))^2*circleMain r x i j α β‖ ≤
      Real.exp (x*d)*Real.pi/d^(i+1)*sliceBudget x d η H A j +
      (2*Real.pi)*(Real.exp (x*r)/r^(j+1))*sliceBudget x d η H A i := by
  intro a F
  let b := fun k t ↦ (2*(Real.pi:ℂ))*angleWeight r x k t
  let u := vertical d
  let v := circleMap 0 r
  have uc : Continuous u := by change Continuous (fun t : ℝ ↦ (d:ℂ)+t*I); fun_prop
  have vc : Continuous v := continuous_circleMap .. 
  have ai k := (line_mass dp x k).1
  have bi k : Integrable (b k) angles := (angle_mass rp xp k).1.const_mul _
  have reg {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {p q : ℝ → ℂ} {k l : ℝ → ℂ}
      (cp : Continuous p) (cq : Continuous q) (pd : ∀ t,p t∈D) (qd : ∀ t,q t∈D)
      (ki : Integrable k μ) (li : Integrable l ν) :
      Integrable (fun h : ℝ×ℝ ↦ k h.1*(l h.2*F (p h.1) (q h.2))) (μ.prod ν) :=
    productForm_integrable (F:=fun s t ↦ F (p s) (q t)) (B:=A) ki li (numerator_on_paths α β (cp.comp continuous_fst) (cq.comp continuous_snd))
      (fun s t ↦ bound _ (pd s) _ (qd t))
  have rev {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {p q : ℝ → ℂ} {k l : ℝ → ℂ}
      (cp : Continuous p) (cq : Continuous q) (pd : ∀ t,p t∈D) (qd : ∀ t,q t∈D)
      (ki : Integrable k μ) (li : Integrable l ν) :
      Integrable (fun h : ℝ×ℝ ↦ k h.1*(l h.2*F (q h.2) (p h.1))) (μ.prod ν) :=
    productForm_integrable (F:=fun s t ↦ F (q t) (p s)) (B:=A) ki li (numerator_on_paths α β (cq.comp continuous_snd) (cp.comp continuous_fst))
      (fun s t ↦ bound _ (qd t) _ (pd s))
  have cc (k) (f : ℂ → ℂ) : (∫ t, b k t*f (v t) ∂angles) =
      2*(Real.pi:ℂ)*circleCoeff r k (fun z ↦ Complex.exp (x*z)*f z) := by
    rw [angle_rep,← integral_const_mul]; apply integral_congr_ae; filter_upwards with t; dsimp only [v,b]; ring
  have edge (k : ℕ) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f D) (sup : ∀ z∈D, ‖f z‖≤A) :
      ‖(∫ t, a k t*f (u t))-(∫ t, b k t*f (v t) ∂angles)‖ ≤ sliceBudget x d η H A k := by
    have fc : Continuous (fun t ↦ f (u t)) := continuousOn_univ.mp (hf.continuousOn.comp uc.continuousOn (fun t _ ↦ line t))
    have fi : Integrable (fun t ↦ a k t*f (u t)) := ((ai k).norm.mul_const A).mono'
      ((ai k).aestronglyMeasurable.mul fc.aestronglyMeasurable) (ae_of_all _ fun t ↦ by rw [norm_mul]; gcongr; exact sup _ (line t))
    have gi : Integrable (fun t ↦ perronWave x k f (vertical d t)) := by simpa only [line_rep] using fi
    have e := perron_slice_error k dp ep rp hH xp dr er rh (hf.mono rect) (fun z hz ↦ sup z (rect hz)) (fun t ↦ sup _ (line t)) gi
    rw [cc]; simpa only [a,u,sliceBudget,line_rep] using e
  let ll := productForm volume volume (a i) (a j) (fun s t ↦ F (u s) (u t))
  let lr := productForm volume angles (a i) (b j) (fun s t ↦ F (u s) (v t))
  let rr := productForm angles angles (b i) (b j) (fun s t ↦ F (v s) (v t))
  have e1 : ‖ll-lr‖≤(∫ s, ‖a i s‖)*sliceBudget x d η H A j :=
    productForm_sub (F:=fun s t ↦ F (u s) (u t)) (G:=fun s t ↦ F (u s) (v t)) (k:=a i) (l:=a j) (m:=b j) (E:=sliceBudget x d η H A j) (ai i) (reg uc uc line line (ai i) (ai j)) (reg uc vc line circle (ai i) (bi j))
      (fun s ↦ edge j _ (regV _ (line s)) (bound _ (line s)))
  have e2 : ‖lr-rr‖≤(∫ t, ‖b j t‖ ∂angles)*sliceBudget x d η H A i := by
    dsimp only [lr,rr]
    rw [productForm_flip (F:=fun s t ↦ F (u s) (v t)) (k:=a i) (l:=b j) (reg uc vc line circle (ai i) (bi j))]
    nth_rw 1 [productForm_flip (F:=fun s t ↦ F (v s) (v t)) (k:=b i) (l:=b j) (reg vc vc circle circle (bi i) (bi j))]
    exact productForm_sub (F:=fun t s ↦ F (u s) (v t)) (G:=fun t s ↦ F (v s) (v t)) (k:=b j) (l:=a i) (m:=b i) (E:=sliceBudget x d η H A i) (bi j) (rev vc uc circle line (bi j) (ai i)) (rev vc vc circle circle (bi j) (bi i))
      (fun t ↦ edge i (fun z ↦ F z (v t)) (regU (v t) (circle t)) (fun z hz ↦ bound z hz (v t) (circle t)))
  have eqR : rr=(2*(Real.pi:ℂ))^2*circleMain r x i j α β := by
    dsimp only [rr,productForm,circleMain]
    have e (s) := cc j (F (v s))
    simp_rw [e]
    rw [angle_rep,← integral_const_mul]
    apply integral_congr_ae; filter_upwards with t; dsimp only [b,F,v]; ring
  have posB k : 0 ≤ sliceBudget x d η H A k := by unfold sliceBudget; positivity
  have mass : (∫ t, ‖b j t‖ ∂angles)≤(2*Real.pi)*(Real.exp (x*r)/r^(j+1)) := by
    simp only [b,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat,abs_of_pos Real.pi_pos,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (angle_mass rp xp j).2 Real.two_pi_pos.le
  rw [← eqR]
  exact (norm_sub_le_norm_sub_add_norm_sub ll lr rr).trans (add_le_add
    (e1.trans (mul_le_mul_of_nonneg_right (line_mass dp x i).2 (posB j)))
    (e2.trans (mul_le_mul_of_nonneg_right mass (posB i))))


private def cutNormalization (i j : ℕ) : ℂ :=
  ((i+1).factorial/(2*(Real.pi:ℂ)))*((j+1).factorial/(2*(Real.pi:ℂ)))

private theorem expanded_as_product {Y : ℝ} (yp : 0<Y) (d : ℝ) (i j : ℕ) (α β : ℂ) :
    expandedPerron Y d i j α β=cutNormalization i j * productForm volume volume
      (lineWeight d (Real.log Y) i) (lineWeight d (Real.log Y) j)
      (fun s t ↦ perronNumerator α β (vertical d s) (vertical d t)) := by
  have k (n t) : logKernel Y d n t=((n+1).factorial/(2*(Real.pi:ℂ)))*lineWeight d (Real.log Y) n t := by
    unfold logKernel lineWeight perronWave
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr yp.ne'),← Complex.ofReal_log yp.le]; ring
  unfold expandedPerron projectLines cutNormalization productForm
  simp_rw [k]
  simp only [mul_assoc,integral_const_mul]
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae; filter_upwards with s; ring

set_option maxHeartbeats 1500000 in
private theorem expanded_line_invariant {Y d e : ℝ} (yp : 0<Y) (dp : 0<d) (de : d≤e)
    (i j : ℕ) (α β : ℂ) {D : Set ℂ} {A : ℝ} (half : {z : ℂ | d≤z.re} ⊆ D)
    (bd : ∀ u∈D, ∀ v∈D, ‖perronNumerator α β u v‖≤A)
    (rv : ∀ u∈D, DifferentiableOn ℂ (perronNumerator α β u) D)
    (ru : ∀ v∈D, DifferentiableOn ℂ (fun u ↦ perronNumerator α β u v) D) :
    expandedPerron Y e i j α β=expandedPerron Y d i j α β := by
  let F := perronNumerator α β
  let x := Real.log Y
  let k := fun q ↦ lineWeight q x
  let op := fun a b ↦ productForm volume volume (k a i) (k b j) (fun s t ↦ F (vertical a s) (vertical b t))
  have sd {q t : ℝ} (hq : d≤q) : vertical q t∈D := half (by change d≤(vertical q t).re; simpa [vertical] using hq)
  have swap (a b) (ha : d≤a) (hb : d≤b) : op a b =
      productForm volume volume (k b j) (k a i) (fun t s ↦ F (vertical a s) (vertical b t)) := by
    apply productForm_flip (F:=fun s t ↦ F (vertical a s) (vertical b t)) (k:=k a i) (l:=k b j)
    have u (c : ℝ) : Continuous (vertical c) := by unfold vertical; fun_prop
    exact productForm_integrable (F:=fun s t ↦ F (vertical a s) (vertical b t)) (B:=A) (line_mass (dp.trans_le ha) x i).1 (line_mass (dp.trans_le hb) x j).1
      (numerator_on_paths α β ((u a).comp continuous_fst) ((u b).comp continuous_snd))
      (fun _ _ ↦ bd _ (sd ha) _ (sd hb))
  have move (n) (f : ℂ → ℂ) (reg : DifferentiableOn ℂ f D) (sup : ∀ z∈D, ‖f z‖≤A) :
      (∫ t, k e n t*f (vertical e t))=∫ t, k d n t*f (vertical d t) := by
    simpa only [line_rep] using perron_right_shift (f:=f) (x:=x) n dp de (reg.mono half) (fun z hz ↦ sup z (half hz))
  rw [expanded_as_product yp e i j α β,expanded_as_product yp d i j α β]
  apply congrArg (cutNormalization i j * ·)
  change op e e = op d d
  calc
    op e e=op e d := by
      unfold op productForm
      apply integral_congr_ae; filter_upwards with y
      exact congrArg (k e i y * ·) (move j (F (vertical e y)) (rv _ (sd de)) (bd _ (sd de)))
    _ = op d d := by
      rw [swap _ _ de le_rfl,swap _ _ le_rfl le_rfl]
      unfold productForm
      apply integral_congr_ae; filter_upwards with y
      exact congrArg (k d j y * ·) (move i (fun z ↦ F z (vertical d y)) (ru (vertical d y) (sd (q:=d) (t:=y) le_rfl)) (fun z hz ↦ bd z hz (vertical d y) (sd (q:=d) (t:=y) le_rfl)))

private theorem circleCommon {r x : ℝ} (i j : ℕ) (F : ℂ → ℂ → ℂ) :
    (circleCoeff r i fun u ↦ Complex.exp (x*u)*(circleCoeff r j fun v ↦ Complex.exp (x*v)*F u v)) =
    productForm angles angles (angleWeight r x i) (angleWeight r x j)
      (fun s t ↦ F (circleMap 0 r s) (circleMap 0 r t)) := by
  unfold productForm
  rw [angle_rep]
  apply integral_congr_ae; filter_upwards with s
  rw [angle_rep]

private theorem circle_slices_equal {r s x : ℝ} (rp : 0<r) (sp : 0<s) (i : ℕ) (f : ℂ → ℂ)
    (dr : DifferentiableOn ℂ f (closedBall 0 r)) (ds : DifferentiableOn ℂ f (closedBall 0 s)) :
    circleCoeff r i (fun z ↦ Complex.exp (x*z)*f z) = circleCoeff s i (fun z ↦ Complex.exp (x*z)*f z) := by
  let g := fun z : ℂ ↦ Complex.exp (x*z)*f z
  have one {t : ℝ} (tp : 0<t) (df : DifferentiableOn ℂ f (closedBall 0 t)) :
      circleCoeff t i g=(2*(Real.pi:ℂ)*I)⁻¹*((2*(Real.pi:ℂ)*I/(i+1).factorial)*iteratedDeriv (i+1) g 0) := by
    have d : DifferentiableOn ℂ g (closedBall 0 t) := (by fun_prop : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (x*z)) _).mul df
    have e := d.circleIntegral_one_div_sub_center_pow_smul tp (i+1)
    simpa only [circleCoeff,sub_zero,smul_eq_mul,one_div,← div_eq_inv_mul] using congrArg ((2*(Real.pi:ℂ)*I)⁻¹ * ·) e
  exact (one rp dr).trans (one sp ds).symm

set_option maxHeartbeats 1000000 in
private theorem circleMain_invariant {α β : ℂ} {r s x : ℝ} (rp : 0<r) (sp : 0<s) (xp : 0≤x) (i j : ℕ)
    {D : Set ℂ} {A : ℝ} (rd : closedBall 0 r⊆D) (sd : closedBall 0 s⊆D)
    (bd : ∀ u∈D, ∀ v∈D, ‖perronNumerator α β u v‖≤A)
    (rv : ∀ u∈D, DifferentiableOn ℂ (perronNumerator α β u) D)
    (ru : ∀ v∈D, DifferentiableOn ℂ (fun u ↦ perronNumerator α β u v) D) :
    circleMain r x i j α β=circleMain s x i j α β := by
  let F := perronNumerator α β
  let path := circleMap (0:ℂ)
  let op := fun a b ↦ productForm angles angles (angleWeight a x i) (angleWeight b x j)
      (fun y t ↦ F (path a y) (path b t))
  have mem {a : ℝ} (p : 0<a) (d : closedBall 0 a⊆D) (y : ℝ) : path a y∈D :=
    d (sphere_subset_closedBall (circleMap_mem_sphere _ p.le _))
  have mov (k) (f : ℂ → ℂ) (h : DifferentiableOn ℂ f D) :
      (∫ t, angleWeight r x k t*f (path r t) ∂angles) = ∫ t, angleWeight s x k t*f (path s t) ∂angles := by
    simpa only [angle_rep] using circle_slices_equal (x:=x) rp sp k f (h.mono rd) (h.mono sd)
  have sw {a b : ℝ} (ap : 0<a) (bp : 0<b) (ad : closedBall 0 a⊆D) (bd' : closedBall 0 b⊆D) :
      op a b = productForm angles angles (angleWeight b x j) (angleWeight a x i) (fun t y ↦ F (path a y) (path b t)) := by
    let G := fun y t ↦ F (path a y) (path b t)
    exact productForm_flip (F:=G) (productForm_integrable (F:=G) (B:=A) (angle_mass ap xp i).1 (angle_mass bp xp j).1
      (numerator_on_paths α β ((continuous_circleMap ..).comp continuous_fst) ((continuous_circleMap ..).comp continuous_snd))
      (fun y t ↦ bd _ (mem ap ad y) _ (mem bp bd' t)))
  unfold circleMain
  rw [circleCommon,circleCommon]; change op r r=op s s
  calc
    op r r=op r s := by
      unfold op productForm; apply integral_congr_ae; filter_upwards with y
      rw [mov _ _ (rv _ (mem rp rd y))]
    _ =op s s := by
      rw [sw rp sp rd sd,sw sp sp sd sd]; unfold productForm; apply integral_congr_ae; filter_upwards with t
      rw [mov _ _ (ru _ (mem sp sd t))]

/-- Simultaneous deformation of the actual Stage 2A Perron summand.
The first and second addends account also for mixed residues. -/
theorem expanded_circle_error : ∃ b K A : ℝ, 0<b ∧ 0<K ∧ 1≤A ∧
    ∀ {H η d r h Y : ℝ}, 1≤H → 0<η → η≤1/32 → η≤b/Real.log (3*H+5) →
    0<d → d≤1/16 → 0<r → r≤d → r≤η → r≤H → 0<h → h≤r → 1≤Y →
    ∀ i j : ℕ, ∀ α β : ℂ, ‖α‖ ≤ min η (d/2) → ‖β‖ ≤ min η (d/2) →
    let x := Real.log Y
    let B := A*(K*(1+Real.log (3*H+5))^5+1+2/d)^2
    ‖expandedPerron Y (1/16) i j α β-((i+1).factorial*(j+1).factorial:ℕ)*circleMain h x i j α β‖ ≤
      ‖cutNormalization i j‖*(Real.exp (x*d)*Real.pi/d^(i+1)*sliceBudget x d η H B j +
       2*Real.pi*(Real.exp (x*r)/r^(j+1))*sliceBudget x d η H B i) := by
  obtain ⟨b,K,A,bp,kp,ap,box⟩ := perron_box
  refine ⟨b,K,A,bp,kp,ap,?_⟩
  intro H η d r h Y H1 ep e1 ed dp d1 rp dr er rh hp hr y1 i j α β ha hb x B
  let D := {z : ℂ | -η≤z.re ∧ (|z.im|≤H ∨ d≤z.re)}
  obtain ⟨bd,rv,ru⟩ := box H1 ep e1 ed dp α β ha hb
  have half : {z : ℂ | d≤z.re}⊆D := fun z hz ↦ ⟨by change d≤z.re at hz; linarith,Or.inr hz⟩
  have ll (t) : vertical d t∈D := half (by simp [vertical])
  have circ (t) : circleMap 0 r t∈D := by
    have e : ‖circleMap 0 r t‖=r := by simp [abs_of_pos rp]
    have a := (abs_le.mp ((abs_re_le_norm _).trans e.le)).1
    exact ⟨by linarith,Or.inl ((abs_im_le_norm _).trans (e.le.trans rh))⟩
  have rect : Salt.SW.closedRect ⟨-η,-H⟩ ⟨d,H⟩⊆D := by
    intro z hz; obtain ⟨a,b⟩ := hz
    change z.re∈uIcc (-η) d at a; change z.im∈uIcc (-H) H at b
    rw [uIcc_of_le (by linarith)] at a b
    exact ⟨a.1,Or.inl (abs_le.mpr b)⟩
  have yp : 0<Y := by linarith
  rw [expanded_line_invariant yp dp d1 i j α β half bd rv ru,expanded_as_product yp]
  have e := mixed_to_circles (A:=B) (α:=α) (β:=β) i j dp ep rp H1 (Real.log_nonneg y1) (by dsimp [B]; positivity) dr er rh D rect ll circ bd rv ru
  have fact : (((i+1).factorial*(j+1).factorial:ℕ):ℂ)=cutNormalization i j*(2*(Real.pi:ℂ))^2 := by
    unfold cutNormalization; push_cast; field_simp [Real.pi_ne_zero]
  have disc : closedBall (0:ℂ) r⊆D := by
    intro z hz
    have nz := mem_closedBall_zero_iff.mp hz
    exact ⟨by linarith only [(abs_le.mp ((abs_re_le_norm z).trans nz)).1,er], Or.inl ((abs_im_le_norm z).trans (nz.trans rh))⟩
  have moveCircle := circleMain_invariant (α:=α) (β:=β) rp hp (Real.log_nonneg y1) i j disc ((closedBall_subset_closedBall hr).trans disc) bd rv ru
  rw [← moveCircle,fact,mul_assoc,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left e (norm_nonneg _)


private theorem integral_main_monomial (r x : ℝ) (rp : 0<r) (i : ℕ) (α : ℂ) :
    circleCoeff r i (fun z ↦ Complex.exp (x*z)*(α+z)) =
      ((x:ℂ)^(i+1)*α+(i+1)*(x:ℂ)^i)/(i+1).factorial := by
  have h := perron_circle_main (x:ℂ) α i rp
  simp only [smul_eq_mul,one_div,← div_eq_inv_mul] at h
  rw [circleCoeff,h,smul_eq_mul]; field_simp [Real.pi_ne_zero]

def residueMonomial (i : ℕ) (α : ℂ) (x : ℝ) := (x:ℂ)^(i+1)*α+(i+1)*(x:ℂ)^i


private theorem poly_absorb_exp (p : Polynomial ℝ) {a : ℝ} (ap : 0<a) :
    ∃ C : ℝ, 0≤C ∧ ∀ y≥1, p.eval y ≤ C*Real.exp (a*y) := by
  let f := fun i : ℕ ↦ |p.coeff i| *((i.factorial:ℝ)/a^i)
  refine ⟨∑ i ∈ p.support, f i, Finset.sum_nonneg (fun i _ ↦ by dsimp only [f]; positivity),?_⟩
  intro y y1
  rw [Polynomial.eval_eq_sum,Polynomial.sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have pow := Real.pow_div_factorial_le_exp (a*y) (by positivity) i
  have mag : y^i≤((i.factorial:ℝ)/a^i)*Real.exp (a*y) := by
    rw [mul_pow,div_le_iff₀ (by positivity)] at pow
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ap i)]
    linarith only [pow]
  calc
    p.coeff i*y^i≤|p.coeff i| *y^i := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ _ := by dsimp only [f]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left mag (abs_nonneg _)

private def errorPolynomial (i j : ℕ) (b D S K A : ℝ) : Polynomial ℝ :=
  let y := Polynomial.X (R:=ℝ)
  let C := Polynomial.C (R:=ℝ)
  let q := (C S+y^2)*C (1/D)
  let m := C A*(C K*(C (1+Real.log 8)+C b*y)^5+1+2*q)^2
  let p := fun k : ℕ ↦ 6*C (Real.exp D)*m + 2*C (Real.exp (4*b))*m*(y*C (1/(4*b)))^(k+2)
  C ‖cutNormalization i j‖*(C (Real.exp D*Real.pi)*q^(i+1)*p j + C (2*Real.pi*Real.exp D)*q^(j+1)*p i)*y^4

set_option maxHeartbeats 900000 in
private theorem chosen_budget (i j : ℕ) {b D S K A y : ℝ} (ap : 0<b)
    (dp : 0<D) (sp : 0<S) (kp : 0<K) (A1 : 1≤A) (y1 : 1≤y)
    (dy : D/(S+y^2)≤1) (ey : 4*b/y≤1) :
    let x := y^2-1
    let d := D/(S+y^2)
    let η := 4*b/y
    let H := Real.exp (b*y)
    let B := A*(K*(1+Real.log (3*H+5))^5+1+2/d)^2
    let e := ‖cutNormalization i j‖*(Real.exp (x*d)*Real.pi/d^(i+1)*sliceBudget x d η H B j +
               2*Real.pi*(Real.exp (x*d)/d^(j+1))*sliceBudget x d η H B i)
    e*y^4 ≤ (errorPolynomial i j b D S K A).eval y*Real.exp (-(b*y)) := by
  intro x d η H B e
  have yp : 0<y := by linarith
  have xp : 0≤x := by dsimp [x]; nlinarith
  have dd : 0<d := by dsimp [d]; positivity
  have ep : 0<η := by dsimp [η]; positivity
  have H1 : 1≤H := Real.one_le_exp (by positivity)
  let q := (S+y^2)/D
  let M := A*(K*(1+Real.log 8+b*y)^5+1+2*q)^2
  let p := fun k : ℕ ↦ 6*Real.exp D*M + 2*Real.exp (4*b)*M*(y*(1/(4*b)))^(k+2)
  have q0 : 0<q := by dsimp [q]; positivity
  have invd : d⁻¹=q := by dsimp [d,q]; rw [inv_div]
  have inve : η⁻¹=y*(1/(4*b)) := by dsimp [η]; rw [inv_div]; ring
  have l0 : 0≤Real.log (3*H+5) := Real.log_nonneg (by linarith)
  have l8 : 0<Real.log 8 := Real.log_pos (by norm_num)
  have lg : Real.log (3*H+5)≤Real.log 8+b*y := by
    rw [← Real.log_exp (b*y),← Real.log_mul (by norm_num) (Real.exp_pos _).ne']
    apply Real.log_le_log (by positivity); change 3*H+5≤8*H; linarith
  have B0 : 0≤B := by dsimp [B]; positivity
  have BM : B≤M := by
    dsimp only [B,M]; rw [div_eq_mul_inv 2 d,invd]
    have lg5 := pow_le_pow_left₀ (by linarith only [l0] : 0≤1+Real.log (3*H+5)) (by linarith only [lg] : 1+Real.log (3*H+5)≤1+Real.log 8+b*y) 5
    apply mul_le_mul_of_nonneg_left _ (by linarith only [A1]); apply pow_le_pow_left₀ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left lg5 kp.le]
  have mp : 0≤M := B0.trans BM
  have de : Real.exp (x*d)≤Real.exp D := by
    apply Real.exp_le_exp.mpr; dsimp only [x,d]; rw [mul_div_assoc',div_le_iff₀ (by positivity)]; nlinarith [mul_pos sp dp]
  have h_inv : 1/H=Real.exp (-(b*y)) := by simp [H,one_div,Real.exp_neg]
  have edge : Real.exp (-x*η)*H≤Real.exp (4*b)*Real.exp (-(b*y)) := by
    dsimp only [H]; rw [← Real.exp_add,← Real.exp_add]; apply Real.exp_le_exp.mpr
    dsimp only [x,η]; field_simp; nlinarith only [y1,sq_nonneg y]
  have box (k : ℕ) : sliceBudget x d η H B k≤p k*Real.exp (-(b*y)) := by
    have ed := mul_le_mul de BM B0 (Real.exp_pos _).le
    have H0 : 0<H := by linarith
    have Q : 1/H^2≤Real.exp (-(b*y)) := h_inv ▸ one_div_le_one_div_of_le H0 (by nlinarith)
    have top : Real.exp (x*d)*B/H ≤ Real.exp D*M*Real.exp (-(b*y)) := by
      rw [div_eq_mul_one_div, h_inv]; exact mul_le_mul_of_nonneg_right ed (Real.exp_pos _).le
    have top2 : Real.exp (x*d)*B/H^2 ≤ Real.exp D*M*Real.exp (-(b*y)) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul ed Q (by positivity) (by positivity)
    have hor := mul_le_mul top2 (show d+η≤2 by linarith) (by positivity) (by positivity)
    have v := mul_le_mul (mul_le_mul_of_nonneg_right edge B0) (le_refl ((η⁻¹)^(k+2))) (by positivity) (by positivity)
    have l := mul_le_mul_of_nonneg_right BM (by positivity : 0≤Real.exp (4*b)*Real.exp (-(b*y))*(η⁻¹)^(k+2))
    dsimp only [sliceBudget,p]
    rw [← inve,div_eq_mul_inv (Real.exp (-x*η)*B),← inv_pow]
    linear_combination (norm := ring_nf) 2*top + 2*hor + 2*v + 2*l
    exact le_rfl
  have m1 (k : ℕ) : Real.exp (x*d)/d^(k+1)≤Real.exp D*q^(k+1) := by
    rw [div_eq_mul_inv,← inv_pow,invd]; exact mul_le_mul_of_nonneg_right de (by positivity)
  have sj (k : ℕ) : 0 ≤ sliceBudget x d η H B k := by dsimp [sliceBudget]; positivity
  have pj (k : ℕ) : 0≤p k := by dsimp [p]; positivity
  have u := mul_le_mul (mul_le_mul_of_nonneg_right (m1 i) Real.pi_pos.le) (box j) (sj j) (by positivity)
  have v := mul_le_mul (mul_le_mul_of_nonneg_left (m1 j) Real.two_pi_pos.le) (box i) (sj i) (by positivity)
  have w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add u v) (norm_nonneg (cutNormalization i j))) (by positivity : 0≤y^4)
  dsimp only [e]
  simp [errorPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow]
  dsimp only [p,M,q] at w
  convert w using 1 <;> ring


private theorem contour_geometry {g K : ℝ} (gp : 0 < g) (kp : 0 < K) :
    ∃ b D S : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 < D ∧ 0 < S ∧ ∀ {m x : ℝ}, S+1 ≤ m  →  0 ≤ x  →  x ≤ m  → 
    let y := Real.sqrt (1+x)
    let d := D/(S+y^2)
    let η := 4*b/y
    let H := Real.exp (b*y)
    1 ≤ y ∧ 0 < d ∧ d ≤ 1/16 ∧ 0 < η ∧ η ≤ 1/32 ∧ η ≤ g/Real.log (3*H+5) ∧
      d ≤ η ∧ 1 ≤ H ∧ K/m ≤ d/2 := by
  let b := min (1/256:ℝ) (g/32)
  let D := 4*(K+1)
  let S := (D/b)^2+32*D+2
  have bp : 0 < b := lt_min (by norm_num) (by positivity)
  have b1 : b ≤ 1/256 := min_le_left .. 
  have bg : b ≤ g/32 := min_le_right .. 
  have D0 : 0 < D := by dsimp [D]; positivity
  have S0 : 0 < S := by dsimp [S]; positivity
  refine ⟨b,D,S,bp,by linarith only [b1],D0,S0,?_⟩
  intro m x m1 x0 xm y d η H
  have y2 : y^2=1+x := Real.sq_sqrt (by linarith)
  have y0 : 0 ≤ y := Real.sqrt_nonneg _
  have y1 : 1 ≤ y := by nlinarith only [y0,y2,x0]
  have yp : 0 < y := by linarith only [y1]
  have den : 0 < S+y^2 := by positivity
  have mp : 0 < m := by linarith only [S0,m1]
  have H1 : 1 ≤ H := Real.one_le_exp (by positivity)
  have d0 : 0 < d := div_pos D0 den
  have e0 : 0 < η := by dsimp [η]; positivity
  have e1 : η ≤ 1/32 := (div_le_iff₀ yp).mpr (by linarith only [b1,y1])
  have lg' : Real.log (3*H+5) ≤ 8*y := by
    have e : Real.log 8 ≤ 7 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0 < (8:ℝ))]
    have l := Real.log_le_log (by positivity : 0 < 3*H+5) (by linarith only [H1] : 3*H+5 ≤ 8*H)
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at l
    nlinarith only [l,e,y1,mul_le_mul_of_nonneg_right (show b ≤ 1 by linarith only [b1]) yp.le]
  have lp : 0 < Real.log (3*H+5) := Real.log_pos (by linarith only [H1])
  refine ⟨y1,d0,(div_le_iff₀ den).mpr ?_,e0,e1,(le_div_iff₀ lp).mpr ?_,?_,H1,?_⟩
  · dsimp only [S]; nlinarith only [sq_nonneg (D/b),sq_nonneg y,D0]
  · have e := mul_le_mul_of_nonneg_left lg' e0.le
    have eq : η*(8*y)=32*b := by dsimp [η]; field_simp; norm_num
    linarith only [e,eq,bg]
  · dsimp only [d,η]; apply (div_le_div_iff₀ den yp).mpr
    have e := mul_nonneg bp.le (sq_nonneg (D/b-y))
    have f : b*(D/b)=D := by field_simp
    have off : 0 ≤ 32*D+2 := by positivity
    dsimp only [S]
    nlinarith only [e,mul_nonneg bp.le off,mul_nonneg bp.le (sq_nonneg y),mul_nonneg bp.le (sq_nonneg (D/b)),congrArg (· * y) f]
  · change K/m ≤ (D/(S+y^2))/2
    rw [div_div,div_le_div_iff₀ mp (by positivity)]
    have h : S+y^2 ≤ 2*m := by linarith only [m1,y2,xm]
    dsimp only [D]
    nlinarith only [mul_le_mul_of_nonneg_left h kp.le,mp]

/-- For every pair of logarithmic degrees the total contour error, including the two
mixed paths, stays bounded without a logarithmic loss at the endpoint. -/
theorem summed_contour_error {K : ℝ} (kp : 0<K) (i j : ℕ) :
    ∃ C : ℝ, ∀ᶠ M : ℝ in atTop, ∀ α β : ℂ, ‖α‖≤K/Real.log M → ‖β‖≤K/Real.log M →
    ‖∑ n ∈ Finset.range ⌊M⌋₊, (expandedPerron (M/(n+1)) (1/16) i j α β -
       ((i+1).factorial*(j+1).factorial:ℕ)*circleMain (K/Real.log M) (Real.log (M/(n+1))) i j α β)/((n:ℂ)+1)‖≤C := by
  obtain ⟨g,J,A,gp,jp,A1,cut⟩ := expanded_circle_error
  obtain ⟨b,D,S,bp,_,dp,sp,geom⟩ := contour_geometry gp kp
  obtain ⟨C,C0,poly⟩ := poly_absorb_exp (errorPolynomial i j b D S J A) bp
  refine ⟨C*3,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (S+1),eventually_ge_atTop (2:ℝ)] with M lg M2
  intro α β ha hb
  let m := Real.log M
  let h := K/m
  have mp : 0 < m := Real.log_pos (by linarith)
  have hp : 0<h := div_pos kp mp
  have nf := Nat.floor_le (by linarith : 0≤M)
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ n ∈ Finset.range ⌊M⌋₊, C*contourTail M (n+1) := Finset.sum_le_sum fun n hn ↦ by
      let z : ℝ := n+1
      let Y := M/z
      let x := Real.log Y
      let y := Real.sqrt (1+x)
      let d := D/(S+y^2)
      let η := 4*b/y
      let H := Real.exp (b*y)
      let B := A*(J*(1+Real.log (3*H+5))^5+1+2/d)^2
      have z1 : 1≤z := by dsimp [z]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
      have zp : 0<z := by linarith only [z1]
      have zm : z≤M := (show z≤(⌊M⌋₊:ℝ) by dsimp only [z]; exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hn)).trans nf
      have Y1 : 1≤Y := (one_le_div zp).mpr zm
      have x0 : 0≤x := Real.log_nonneg Y1
      have xm : x ≤ m := Real.log_le_log (by positivity : 0<M/z) (div_le_self (by linarith) z1)
      obtain ⟨y1,d0,d1,e0,e1,gH,de,H1,hd⟩ := geom lg x0 xm
      have yp : 0<y := by linarith only [y1]
      have y2 : y^2=1+x := Real.sq_sqrt (by linarith only [x0])
      have dh : h≤d := by linarith only [hd,d0]
      have hh : d≤H := by linarith only [d1,H1]
      have sh : h ≤ min η (d/2) := le_min (dh.trans de) hd
      have c := cut H1 e0 e1 gH d0 d1 d0 le_rfl de hh hp dh Y1 i j α β (ha.trans sh) (hb.trans sh)
      have budget := chosen_budget i j bp dp sp jp A1 y1 (by linarith only [d1]) (by linarith only [e1])
      change ‖expandedPerron Y _ _ _ _ _-_*circleMain h x i j α β‖ ≤ _ at c
      rw [show y^2-1=x by linarith only [y2]] at budget
      have pc := mul_le_mul_of_nonneg_right (poly y y1) (Real.exp_pos (-(b*y))).le
      rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at pc
      have v := (mul_le_mul_of_nonneg_right c (pow_nonneg yp.le 4)).trans (budget.trans pc)
      have y4 : y^4=(1+x)^2 := by rw [←y2]; ring
      rw [y4] at v
      have nc : ‖(n:ℂ)+1‖=z := by simpa only [z,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs] using abs_of_pos zp
      rw [norm_div,nc]
      change _/z≤C*(1/(z*(1+x)^2))
      rw [div_le_iff₀ zp]
      have w := (le_div_iff₀ (by positivity : 0<(1+x)^2)).mpr v
      convert w using 1; field_simp
    _ = C*∑ n ∈ Finset.range ⌊M⌋₊, contourTail M (n+1) := (Finset.mul_sum ..).symm
    _ ≤ C*3 := mul_le_mul_of_nonneg_left (contourTail_sum _ nf) C0

private theorem circleCoeff_const (r : ℝ) (i : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    circleCoeff r i (fun z ↦ c*f z)=c*circleCoeff r i f := by
  unfold circleCoeff
  simp only [mul_div_assoc,circleIntegral.integral_const_mul,smul_eq_mul]
  ring

private theorem circle_polynomial {r x : ℝ} (rp : 0<r) (i j : ℕ) (α β : ℂ) :
    productForm angles angles (angleWeight r x i) (angleWeight r x j)
      (fun y t ↦ (α+circleMap 0 r y)*(β+circleMap 0 r t))=
      (residueMonomial i α x/(i+1).factorial)*(residueMonomial j β x/(j+1).factorial) := by
  rw [← circleCommon (r:=r) (x:=x) i j (fun u v ↦ (α+u)*(β+v))]
  have inside (u : ℂ) : circleCoeff r j (fun v ↦ Complex.exp (x*v)*((α+u)*(β+v)))=
      (α+u)*(residueMonomial j β x/(j+1).factorial) := by
    rw [show (fun v : ℂ ↦ Complex.exp (x*v)*((α+u)*(β+v)))=fun v ↦ (α+u)*(Complex.exp (x*v)*(β+v)) by funext v; ring,
        circleCoeff_const,integral_main_monomial _ _ rp]; rfl
  simp_rw [inside]
  rw [show (fun u : ℂ ↦ Complex.exp (x*u)*((α+u)*(residueMonomial j β x/(j+1).factorial)))=
      fun u ↦ (residueMonomial j β x/(j+1).factorial)*(Complex.exp (x*u)*(α+u)) by funext u; ring,
      circleCoeff_const,integral_main_monomial _ _ rp,mul_comm]; rfl

set_option maxHeartbeats 1200000 in
/-- Taylor estimate for the actual double circle residue with both factorials restored. -/
theorem double_circle_taylor (i j : ℕ) : ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ ∀ {h x : ℝ},
    0<h → h≤δ → 0≤x → ∀ α β : ℂ, ‖α‖≤h → ‖β‖≤h →
    ‖((i+1).factorial*(j+1).factorial:ℕ)*circleMain h x i j α β-residueMonomial i α x*residueMonomial j β x‖ ≤
      C*Real.exp (2*x*h)*h/h^(i+j) := by
  obtain ⟨C,δ,cp,ep,tay⟩ := perronNumerator_taylor
  let q : ℝ := (i+1).factorial*(j+1).factorial
  refine ⟨q*C,δ,by dsimp [q]; positivity,ep,?_⟩
  intro h x hp hd xp α β ha hb
  let path := circleMap (0:ℂ) h
  let a := angleWeight h x i
  let b := angleWeight h x j
  let F := fun y t ↦ perronNumerator α β (path y) (path t)
  let G := fun y t ↦ (α+path y)*(β+path t)
  have hc : Continuous path := continuous_circleMap ..
  have ph (v) : ‖path v‖=h := by simp [path,abs_of_pos hp]
  have bG (y t) : ‖G y t‖≤(2*h)^2 := by
    dsimp only [G]; rw [norm_mul,pow_two]
    exact mul_le_mul ((norm_add_le ..).trans (by linarith only [ha,ph y])) ((norm_add_le ..).trans (by linarith only [hb,ph t])) (norm_nonneg _) (by positivity)
  have bFG (y t) : ‖F y t-G y t‖≤C*h^3 := tay hp hd _ _ _ _ ha hb (ph _).le (ph _).le
  have bF (y t) : ‖F y t‖≤C*h^3+(2*h)^2 := (norm_le_norm_sub_add _ _).trans (add_le_add (bFG ..) (bG ..))
  have ai := (angle_mass hp xp i).1
  have bi := (angle_mass hp xp j).1
  have gm : Continuous (Function.uncurry G) := by dsimp [Function.uncurry,G]; fun_prop
  have fi := productForm_integrable (F:=F) ai bi (numerator_on_paths α β (hc.comp continuous_fst) (hc.comp continuous_snd)) bF
  have gi := productForm_integrable (F:=G) ai bi gm.stronglyMeasurable bG
  have eb (y : ℝ) : ‖(∫ t,b t*F y t ∂angles)-(∫ t,b t*G y t ∂angles)‖≤(∫ t, ‖b t‖ ∂angles)*(C*h^3) := by
    have fm : StronglyMeasurable (Function.uncurry F) := numerator_on_paths α β (hc.comp continuous_fst) (hc.comp continuous_snd)
    have emb : Measurable (fun t : ℝ ↦ (y,t)) := measurable_const.prodMk measurable_id
    have meas := fm.comp_measurable emb
    change StronglyMeasurable (F y) at meas
    have gm' := gm.comp (show Continuous (fun t : ℝ ↦ (y,t)) from continuous_const.prodMk continuous_id)
    change Continuous (G y) at gm' 
    have integ (f : ℝ → ℂ) (fm : StronglyMeasurable f) {A : ℝ} (bd : ∀ t, ‖f t‖≤A) : Integrable (fun t ↦ b t*f t) angles :=
      (bi.norm.mul_const A).mono' (bi.aestronglyMeasurable.mul fm.aestronglyMeasurable) (ae_of_all _ fun t ↦ by rw [norm_mul]; gcongr; exact bd t)
    rw [← integral_sub (integ (F y) meas (bF y)) (integ (G y) gm'.stronglyMeasurable (bG y))]
    apply (norm_integral_le_of_norm_le (bi.norm.mul_const (C*h^3)) ?_).trans_eq (integral_mul_const ..)
    filter_upwards with t; rw [← mul_sub,norm_mul]; exact mul_le_mul_of_nonneg_left (bFG y t) (norm_nonneg _)
  have e := productForm_sub (F:=F) (G:=G) (k:=a) (l:=b) (m:=b) ai fi gi eb
  have one : productForm angles angles a b F=circleMain h x i j α β := (circleCommon (r:=h) (x:=x) i j (perronNumerator α β)).symm
  have two := circle_polynomial (x:=x) hp i j α β
  have two' : (q:ℂ)*productForm angles angles a b G=residueMonomial i α x*residueMonomial j β x := by
    have ni : ((i+1).factorial:ℂ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero (i+1))
    have nj : ((j+1).factorial:ℂ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero (j+1))
    rw [show productForm angles angles a b G=_ from two]; dsimp [q]; push_cast; field_simp
  rw [←two',←one,show (((i+1).factorial*(j+1).factorial:ℕ):ℂ)=(q:ℂ) by dsimp [q]; push_cast; rfl,←mul_sub,norm_mul]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by dsimp [q]; positivity : 0≤q)]
  have m := mul_le_mul (angle_mass hp xp i).2 (mul_le_mul_of_nonneg_right (angle_mass hp xp j).2 (by positivity : 0≤C*h^3))
              (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left (e.trans m) (by dsimp [q]; positivity : 0≤q)).trans_eq
  rw [show 2*x*h=x*h+x*h by ring,Real.exp_add,pow_add]
  field_simp; ring

/-- Young's summed double-residue estimate. The indices are one less than the paper's
degrees. In particular the exponent of log M is zero for the linear/linear term. -/
theorem summed_double_residue {K : ℝ} (kp : 0<K) (i j : ℕ) :
    ∃ C : ℝ, ∀ᶠ M : ℝ in atTop, ∀ α β : ℂ, ‖α‖≤K/Real.log M → ‖β‖≤K/Real.log M →
    ‖∑ n ∈ Finset.range ⌊M⌋₊, (expandedPerron (M/(n+1)) (1/16) i j α β -
      residueMonomial i α (Real.log (M/(n+1)))*residueMonomial j β (Real.log (M/(n+1))))/((n:ℂ)+1)‖≤C*Real.log M^(i+j) := by
  obtain ⟨B,cut⟩ := summed_contour_error kp i j
  obtain ⟨A,δ,ap,ep,tay⟩ := double_circle_taylor i j
  let D := A*Real.exp (2*K)*K/K^(i+j)
  have dp : 0<D := by dsimp [D]; positivity
  refine ⟨|B|+2*D,?_⟩
  filter_upwards [cut,eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (K/δ))] with M cut M2 lg
  intro α β ha hb
  let m := Real.log M
  let h := K/m
  have m1 : 1 ≤ m := (le_max_left ..).trans lg
  have mp : 0 < m := by linarith only [m1]
  have hp : 0<h := div_pos kp mp
  have hd : h≤δ := (div_le_iff₀ mp).mpr (by linarith only [(div_le_iff₀ ep).mp ((le_max_right ..).trans lg)])
  let E := fun n : ℕ ↦ expandedPerron (M/(n+1)) (1/16) i j α β
  let x := fun n : ℕ ↦ Real.log (M/(n+1))
  let V := fun n : ℕ ↦ (((i+1).factorial*(j+1).factorial:ℕ):ℂ)*circleMain h (x n) i j α β
  let U := fun n : ℕ ↦ residueMonomial i α (x n)*residueMonomial j β (x n)
  let S := Finset.range ⌊M⌋₊
  have c := cut α β ha hb
  change ‖∑ n ∈ S, (E n-V n)/((n:ℂ)+1)‖≤B at c
  have hm := harmonic_log_polynomial 0 (show 1≤M by linarith)
  simp only [pow_zero,pow_one,Nat.cast_zero,zero_add,div_one] at hm
  rw [← Finset.Ico_succ_right_eq_Icc,Finset.sum_Ico_eq_sum_range] at hm
  simp only [Nat.add_comm 1,Nat.cast_add,Nat.cast_one] at hm
  rw [show Order.succ ⌊M⌋₊-1=⌊M⌋₊ by change ⌊M⌋₊+1-1=⌊M⌋₊; omega] at hm
  have weight : ∑ n ∈ S, 1/((n:ℝ)+1) ≤ 2*m := by
    change (∑ n ∈ Finset.range ⌊M⌋₊, 1/((n:ℝ)+1))≤2*m
    linarith only [(abs_le.mp hm).2,m1]
  let W := D*m^(i+j)/m
  have wp : 0<W := by dsimp [W]; positivity
  have term (n : ℕ) (hn : n∈S) : ‖V n-U n‖≤W := by
    have nm : (n:ℝ)+1≤M := (show (n:ℝ)+1≤(⌊M⌋₊:ℝ) by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hn)).trans (Nat.floor_le (by linarith))
    have x0 : 0≤x n := Real.log_nonneg ((one_le_div (by positivity)).mpr nm)
    have xm : x n ≤ m := Real.log_le_log (by positivity) (div_le_self (by linarith) (by linarith only [Nat.cast_nonneg (α:=ℝ) n]))
    have ex : 2*x n*h≤2*K := by
      have eq : m*h=K := by dsimp [h]; field_simp
      linarith only [eq,mul_le_mul_of_nonneg_right xm hp.le]
    apply (tay hp hd x0 α β ha hb).trans
    calc
      _ ≤ A*Real.exp (2*K)*h/h^(i+j) := by gcongr
      _ = W := by dsimp [W,D,h]; rw [div_pow]; field_simp
  have localErr : ‖∑ n ∈ S, (V n-U n)/((n:ℂ)+1)‖≤2*D*m^(i+j) := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ n ∈ S, W*(1/((n:ℝ)+1)) := Finset.sum_le_sum fun n hn ↦ by
        have nn : ‖(n:ℂ)+1‖=(n:ℝ)+1 := by norm_cast
        rw [norm_div,nn,← div_eq_mul_one_div]; gcongr; exact term n hn
      _ = W*∑ n ∈ S, 1/((n:ℝ)+1) := (Finset.mul_sum ..).symm
      _ ≤ W*(2*m) := mul_le_mul_of_nonneg_left weight wp.le
      _ = _ := by dsimp [W]; field_simp
  have eq : (∑ n ∈ S, (E n-U n)/((n:ℂ)+1)) =
      (∑ n ∈ S, (E n-V n)/((n:ℂ)+1))+(∑ n ∈ S, (V n-U n)/((n:ℂ)+1)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  change ‖∑ n ∈ S, (E n-U n)/((n:ℂ)+1)‖≤_
  rw [eq]; apply (norm_add_le ..).trans
  apply (add_le_add c localErr).trans
  nlinarith only [le_abs_self B,mul_le_mul_of_nonneg_left (one_le_pow₀ m1 (n:=i+j)) (abs_nonneg B)]

/-- Lemma 7 in the normalization exported by Stage 2A. The unscaled
error precedes the external zeta factor in the projection. -/
theorem double_residue_projection {K : ℝ} (kp : 0<K) (i j : ℕ) :
    ∃ C : ℝ, ∀ᶠ M : ℝ in atTop, ∀ α β : ℂ, ‖α‖≤K/Real.log M → ‖β‖≤K/Real.log M →
    ‖projectLines M (1/16) i j (residueAt (1/2+α) (1/2+β) (1/16)) -
      riemannZeta (1+(α+β))*(∑ n ∈ Finset.range ⌊M⌋₊,
        residueMonomial i α (Real.log (M/(n+1)))*residueMonomial j β (Real.log (M/(n+1)))/((n:ℂ)+1))‖ ≤
      ‖riemannZeta (1+(α+β))‖*(C*Real.log M^(i+j)) := by
  obtain ⟨C,bd⟩ := summed_double_residue kp i j
  refine ⟨C,?_⟩
  filter_upwards [bd,eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (32*K)] with M bd M2 lg
  intro α β ha hb
  have mp : 0<Real.log M := Real.log_pos (by linarith)
  have sm : K/Real.log M≤1/16/2 := (div_le_iff₀ mp).mpr (by linarith only [lg])
  rw [expanded_stage2a_projection (by linarith) (by norm_num) (by norm_num) i j (ha.trans sm) (hb.trans sm)]
  let z := riemannZeta (1+(α+β))
  let x := fun n : ℕ ↦ Real.log (M/(n+1))
  have eq : (∑ n ∈ Finset.range ⌊M⌋₊, z/((n:ℂ)+1)*expandedPerron (M/(n+1)) (1/16) i j α β) -
      z*(∑ n ∈ Finset.range ⌊M⌋₊, residueMonomial i α (x n)*residueMonomial j β (x n)/((n:ℂ)+1)) =
      z*(∑ n ∈ Finset.range ⌊M⌋₊, (expandedPerron (M/(n+1)) (1/16) i j α β -
          residueMonomial i α (x n)*residueMonomial j β (x n))/((n:ℂ)+1)) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro n _; ring
  rw [eq,norm_mul]
  exact mul_le_mul_of_nonneg_left (bd α β ha hb) (norm_nonneg _)

private def sampleLog (M : ℝ) (n : ℕ) := Real.log (M/((n:ℝ)+1))/Real.log M

private theorem quadrature_power {M : ℝ} (hM : 1≤M) (m1 : 1<Real.log M) (k : ℕ) :
    |(∑ n ∈ Finset.range ⌊M⌋₊, sampleLog M n^k/((n:ℝ)+1)) -
      Real.log M*(∫ u : ℝ in 0..1, u^k)| ≤ 1 := by
  have h := harmonic_log_polynomial k hM
  rw [← Finset.Ico_succ_right_eq_Icc,Finset.sum_Ico_eq_sum_range] at h
  rw [show Order.succ ⌊M⌋₊-1=⌊M⌋₊ by change ⌊M⌋₊+1-1=⌊M⌋₊; omega] at h
  simp only [Nat.add_comm 1,Nat.cast_add,Nat.cast_one] at h
  have mp : 0<Real.log M := by linarith
  let m := Real.log M
  have ident (n : ℕ) : sampleLog M n^k/((n:ℝ)+1)=(Real.log (M/((n:ℝ)+1))^k/((n:ℝ)+1))/m^k := by
    unfold sampleLog; rw [div_pow]; dsimp [m]; ring
  simp_rw [ident]
  rw [← Finset.sum_div,integral_pow]; simp only [one_pow,zero_pow (Nat.succ_ne_zero k),sub_zero]
  have eq : m*(1/((k:ℝ)+1))=(m^(k+1)/((k:ℝ)+1))/m^k := by have nz : m≠0 := mp.ne'; rw [pow_succ]; field_simp
  change |_/m^k-m*(1/((k:ℝ)+1))|≤1
  rw [eq,←sub_div,abs_div,abs_of_pos (pow_pos mp k),div_le_iff₀ (pow_pos mp k),one_mul]
  exact h

/-- Normalized harmonic quadrature for any fixed real polynomial. -/
theorem log_quadrature (P : Polynomial ℝ) {M : ℝ} (hm : 1≤M) (m1 : 1<Real.log M) :
    |(∑ n ∈ Finset.range ⌊M⌋₊, P.eval (sampleLog M n)/((n:ℝ)+1)) -
      Real.log M*(∫ u : ℝ in 0..1, P.eval u)| ≤ ∑ k ∈ Finset.range (P.natDegree+1), |P.coeff k| := by
  let S := Finset.range (P.natDegree+1)
  let m := Real.log M
  let t := fun k : ℕ ↦ ∑ n ∈ Finset.range ⌊M⌋₊, sampleLog M n^k/((n:ℝ)+1)
  let v := fun k : ℕ ↦ ∫ u : ℝ in 0..1, u^k
  have sumP : (∑ n ∈ Finset.range ⌊M⌋₊, P.eval (sampleLog M n)/((n:ℝ)+1))=∑ k ∈ S, P.coeff k*t k := by
    simp_rw [Polynomial.eval_eq_sum_range,Finset.sum_div]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
  have intP : (∫ u : ℝ in 0..1, P.eval u)=∑ k ∈ S, P.coeff k*v k := by
    simp_rw [Polynomial.eval_eq_sum_range]; rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul]; rfl
    · intro k _; exact (by fun_prop : Continuous (fun u : ℝ ↦ P.coeff k*u^k)).intervalIntegrable ..
  rw [sumP,intP,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum; intro k _
  rw [show P.coeff k*t k-Real.log M*(P.coeff k*v k)=P.coeff k*(t k-m*v k) by dsimp [m]; ring,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (quadrature_power hm m1 k)

/-- The factor after taking one dummy-shift derivative at zero, in (6.4).
The degree in the paper is i+1. -/
def monomialDensity (i : ℕ) (α : ℂ) (m u : ℝ) : ℂ :=
  ((i+1):ℂ)*(u:ℂ)^i+(α*m)*(u:ℂ)^(i+1)

private theorem normalized_monomial {m : ℝ} (mp : 0 < m) (x : ℝ) (i : ℕ) (α : ℂ) :
    residueMonomial i α x=(m:ℂ)^i*monomialDensity i α m (x/m) := by
  have nz := Complex.ofReal_ne_zero.mpr mp.ne'
  unfold monomialDensity residueMonomial
  rw [Complex.ofReal_div,div_pow,div_pow,pow_succ (m:ℂ)]; field_simp; ring

private theorem three_power_quadrature (k : ℕ) (a b c : ℂ) {M : ℝ} (M1 : 1≤M) (ml : 1<Real.log M) :
    let f := fun (u : ℝ) ↦ a*(u:ℂ)^k+b*(u:ℂ)^(k+1)+c*(u:ℂ)^(k+2)
    ‖(∑ n ∈ Finset.range ⌊M⌋₊, f (sampleLog M n)/((n:ℂ)+1)) -
      (Real.log M:ℂ)*(∫ u : ℝ in 0..1, f u)‖≤‖a‖+‖b‖+‖c‖ := by
  intro f
  let S := Finset.range ⌊M⌋₊
  let H := fun l : ℕ ↦ ∑ n ∈ S, (sampleLog M n:ℂ)^l/((n:ℂ)+1)
  let V := fun l : ℕ ↦ ∫ u : ℝ in 0..1, (u:ℂ)^l
  let m : ℂ := Real.log M
  have single (l : ℕ) : ‖H l-m*V l‖≤1 := by
    have eq : H l=Complex.ofReal (∑ n ∈ S, sampleLog M n^l/((n:ℝ)+1)) := by simp [H,Complex.ofReal_sum]
    have ve : V l=Complex.ofReal (∫ u : ℝ in 0..1, u^l) := by dsimp only [V]; simp only [←Complex.ofReal_pow,intervalIntegral.integral_ofReal]
    rw [eq,ve]; change ‖_-(Real.log M:ℂ)*_‖≤_; rw [←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real]
    exact quadrature_power M1 ml l
  have e : (∑ n ∈ S, f (sampleLog M n)/((n:ℂ)+1))=a*H k+b*H (k+1)+c*H (k+2) := by
    dsimp only [f,H]; simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n _; ring
  have v : (∫ u : ℝ in 0..1, f u)=a*V k+b*V (k+1)+c*V (k+2) := by
    dsimp only [f,V]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_add,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] <;> apply Continuous.intervalIntegrable <;> fun_prop
  rw [e,v]
  change ‖_-m*_‖≤_
  rw [show a*H k+b*H (k+1)+c*H (k+2)-m*(a*V k+b*V (k+1)+c*V (k+2))=
      a*(H k-m*V k)+b*(H (k+1)-m*V (k+1))+c*(H (k+2)-m*V (k+2)) by ring]
  have coeff (z : ℂ) (l : ℕ) : ‖z*(H l-m*V l)‖≤‖z‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (single l)
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add (coeff a k) (coeff b (k+1)))) (coeff c (k+2)))

/-- Young (6.4) for the actual double integral. Multiplication by (i+1)! (j+1)!
is built into factorialPerronJ. Both shifts range independently, including opposite shifts. -/
theorem young_lemma_seven {K : ℝ} (kp : 0<K) (i j : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ M : ℝ in atTop, ∀ α β : ℂ, ‖α‖≤K/Real.log M → ‖β‖≤K/Real.log M →
    ‖factorialPerronJ M (1/16) i j α β-(Real.log M:ℂ)^(i+j+1)*
      (∫ u : ℝ in 0..1, monomialDensity i α (Real.log M) u*monomialDensity j β (Real.log M) u)‖≤C*Real.log M^(i+j) := by
  obtain ⟨C,est⟩ := summed_double_residue kp i j
  let p : ℝ := i+1
  let q : ℝ := j+1
  let B := p*q+(p+q)*K+K^2
  have pp : 0<p := by dsimp [p]; positivity
  have qp : 0<q := by dsimp [q]; positivity
  have bp : 0≤B := by dsimp [B]; positivity
  refine ⟨|C|+B,by positivity,?_⟩
  filter_upwards [est,eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_gt_atTop (max 1 (32*K))] with M est M2 lg
  intro α β ha hb
  let m := Real.log M
  have m1 : 1 < m := (le_max_left ..).trans_lt lg
  have mp : 0 < m := by linarith only [m1]
  have msmall : K/m≤1/16/2 := (div_le_iff₀ mp).mpr (by linarith only [(le_max_right ..).trans_lt lg])
  let S := Finset.range ⌊M⌋₊
  let x := fun n : ℕ ↦ Real.log (M/(n+1))
  let f := fun u ↦ monomialDensity i α m u*monomialDensity j β m u
  let a : ℂ := (p:ℂ)*q
  let b : ℂ := (p:ℂ)*(β*m)+(q:ℂ)*(α*m)
  let c : ℂ := (α*m)*(β*m)
  have find (u : ℝ) : f u=a*(u:ℂ)^(i+j)+b*(u:ℂ)^(i+j+1)+c*(u:ℂ)^(i+j+2) := by
    dsimp only [f,monomialDensity,a,b,c,p,q]; push_cast; simp only [pow_add,pow_one,pow_two]; ring
  have quad := three_power_quadrature (i+j) a b c (by linarith : 1≤M) m1
  dsimp only [] at quad; simp_rw [←find] at quad
  have sm (z : ℂ) (h : ‖z‖≤K/m) : ‖z*(m:ℂ)‖≤K := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp]; exact (le_div_iff₀ mp).mp h
  have Bbound : ‖a‖+‖b‖+‖c‖≤B := by
    have e := norm_add_le ((p:ℂ)*(β*m)) ((q:ℂ)*(α*m))
    dsimp only [a,b,c,B]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pp,abs_of_pos qp,abs_of_pos mp] at e ⊢
    have ua := (le_div_iff₀ mp).mp ha; have ub := (le_div_iff₀ mp).mp hb
    nlinarith only [e,mul_le_mul_of_nonneg_left ub pp.le,mul_le_mul_of_nonneg_left ua qp.le,
      mul_le_mul ua ub (by positivity) kp.le]
  let U := ∑ n ∈ S, residueMonomial i α (x n)*residueMonomial j β (x n)/((n:ℂ)+1)
  have ue : U=(m:ℂ)^(i+j)*(∑ n ∈ S, f (sampleLog M n)/((n:ℂ)+1)) := by
    dsimp only [U]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _
    rw [normalized_monomial mp,normalized_monomial mp,pow_add]; dsimp only [sampleLog,x,m,f]; ring
  have err := est α β ha hb
  have first : ‖factorialPerronJ M (1/16) i j α β-U‖≤C*m^(i+j) := by
    rw [factorialPerronJ_expand (by linarith) (by norm_num) (by norm_num) i j (ha.trans msmall) (hb.trans msmall)]
    dsimp only [U,S,x]; rw [← Finset.sum_sub_distrib]; simpa only [sub_div] using err
  have second : ‖U-(m:ℂ)^(i+j+1)*(∫ u : ℝ in 0..1, f u)‖ ≤ m^(i+j)*B := by
    rw [ue,pow_succ,mul_assoc,←mul_sub,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp]
    exact mul_le_mul_of_nonneg_left (quad.trans Bbound) (pow_nonneg mp.le _)
  apply (norm_sub_le_norm_sub_add_norm_sub _ U _).trans ((add_le_add first second).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg mp.le (i+j))]

theorem monomialDensity_deriv (i : ℕ) (α : ℂ) (m u : ℝ) :
    HasDerivAt (fun x : ℂ ↦ Complex.exp ((α*m)*x)*(x+u)^(i+1)) (monomialDensity i α m u) 0 := by
  have L := ((hasDerivAt_id (0:ℂ)).const_mul (α*(m:ℂ))).cexp
  have R := ((hasDerivAt_id (0:ℂ)).add_const (u:ℂ)).pow (i+1)
  apply (L.mul R).congr_deriv
  simp [monomialDensity]; ring

end Levinson.Young
