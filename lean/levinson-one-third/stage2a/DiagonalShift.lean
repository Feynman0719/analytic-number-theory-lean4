import DiagonalEuler
import LogPerron
import ProductAFE
import TwistedDiagonal
import RegionInverse

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology
namespace Levinson.Young

/-- Analytic continuation across the translated zeta pole. -/
def cancelledZeta (q s : ℂ) := Complex.exp (s^2)*(q-2*s)/q^2*riemannZeta₁ (1+q+2*s)

theorem cancelled_agrees {q s : ℂ} (hq : q≠0) (hs : q+2*s≠0) :
    cancelledZeta q s = smoothing q s*riemannZeta (1+q+2*s) := by
  have ne : 1+q+2*s≠1 := by intro eq; apply hs; linear_combination eq
  rw [riemannZeta_eq_inv_sub_mul ne]
  unfold cancelledZeta smoothing
  rw [show 1+q+2*s-1=q+2*s by ring]
  rw [show q+2*s=q+s*2 by ring] at hs ⊢
  field_simp [hs,hq]
  ring

theorem cancelled_entire (q : ℂ) : Differentiable ℂ (cancelledZeta q) := by
  unfold cancelledZeta; fun_prop

theorem cancelled_at_zero {q : ℂ} (hq : q≠0) : cancelledZeta q 0=riemannZeta (1+q) := by
  simpa [smoothing_zero] using cancelled_agrees (s:=0) hq (by simpa using hq)

def gammaAtHeight (a b : ℂ) (t : ℝ) := gammaRatio (a+t*I) (b-t*I)
def diagonalNumerator (v a u b : ℂ) (t : ℝ) (s : ℂ) :=
  gammaAtHeight a b t s * cancelledZeta (a+b-1) s *
    (riemannZeta (v+u)/(riemannZeta (v+b+s)*riemannZeta (u+a+s))) *
    arithFactor v (a+s) u (b+s)

def diagonalResidue (v a u b : ℂ) :=
  riemannZeta (v+u)*riemannZeta (a+b)/(riemannZeta (v+b)*riemannZeta (u+a))*arithFactor v a u b

theorem numerator_on_initial_line {v a u b s : ℂ} (t : ℝ) (da : 1<(a+s).re-v.re)
    (db : 1<(b+s).re-u.re) (duv : 1<v.re+u.re) (hq : a+b-1≠0)
    (hs : a+b-1+2*s≠0) :
    diagonalNumerator v a u b t s =
      gammaAtHeight a b t s * smoothing (a+b-1) s * diagonalSeries v (a+s) u (b+s) := by
  rw [diagonal_euler da db duv]
  unfold diagonalNumerator
  rw [cancelled_agrees hq hs,show 1+(a+b-1)+2*s=(a+s)+(b+s) by ring,
    ← add_assoc v b s,← add_assoc u a s]
  ring

theorem diagonalNumerator_zero {v a u b : ℂ} (t : ℝ) (ha : 0<a.re) (hb : 0<b.re) (hq : a+b-1≠0) :
    diagonalNumerator v a u b t 0 = diagonalResidue v a u b := by
  unfold diagonalNumerator gammaAtHeight diagonalResidue
  rw [gammaRatio_zero (by simpa using ha) (by simpa using hb),cancelled_at_zero hq,show 1+(a+b-1)=a+b by ring]
  simp only [add_zero,one_mul]
  ring

private theorem diagonal_regular {v a u b : ℂ} (t : ℝ) {l : ℝ}
    (v0 : 3/8≤v.re) (u0 : 3/8≤u.re) (a0 : 3/8≤a.re+l) (b0 : 3/8≤b.re+l)
    (vb : 1≤v.re+b.re+l) (ua : 1≤u.re+a.re+l) :
    DifferentiableOn ℂ (diagonalNumerator v a u b t) {s | l<s.re} := by
  let U := {s : ℂ | l<s.re}
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have ar : DifferentiableOn ℂ (fun s ↦ arithFactor v (a+s) u (b+s)) U := by
    apply arithFactor_regular op (differentiableOn_const _) (by fun_prop) (differentiableOn_const _) (by fun_prop)
    intro s hs
    change l<s.re at hs
    exact ⟨v0,by simp; linarith,u0,by simp; linarith⟩
  intro s hs
  change l<s.re at hs
  have z {x : ℂ} (h : 1<(x+s).re) : DifferentiableAt ℂ (fun w ↦ riemannZeta (x+w)) s :=
    (differentiableAt_riemannZeta (ne_of_apply_ne Complex.re (by simpa using ne_of_gt h))).comp s
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ x+w) s)
  have h1 : 1<(v+b+s).re := by simp; linarith
  have h2 : 1<(u+a+s).re := by simp; linarith
  have g := (gammaRatio_regular (a:=a+t*I) (b:=b-t*I) (s:=s) (by simp; linarith) (by simp; linarith)).differentiableAt
  have zz := (differentiableAt_const (c:=riemannZeta (v+u)) (𝕜:=ℂ) (x:=s)).fun_div
    ((z h1).fun_mul (z h2)) (mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re h1) (riemannZeta_ne_zero_of_one_lt_re h2))
  exact (((g.fun_mul ((cancelled_entire _) s)).fun_mul zz).differentiableWithinAt).fun_mul (ar s hs)

/-- A rectangle containing zero; the kernel-cancelled moving pole may be anywhere
in its interior. All four boundary integrals have their original orientations. -/
theorem shift_rectangle {v a u b : ℂ} (t : ℝ) {d e H : ℝ} (hd : d<0) (he : 0<e) (hH : 0<H)
    (v0 : 3/8≤v.re) (u0 : 3/8≤u.re) (a0 : 3/8<a.re+d) (b0 : 3/8<b.re+d)
    (vb : 1<v.re+b.re+d) (ua : 1<u.re+a.re+d) (hq : a+b-1≠0) :
    Salt.SW.rectBI ⟨d,-H⟩ ⟨e,H⟩ (fun s ↦ diagonalNumerator v a u b t s/s) =
      2*(Real.pi:ℂ)*I * diagonalResidue v a u b := by
  let l := max (max (3/8-a.re) (3/8-b.re)) (max (1-v.re-b.re) (1-u.re-a.re))
  have ld : l<d := by dsimp [l]; simp only [max_lt_iff]; constructor <;> constructor <;> linarith
  have ll : 3/8-a.re≤l ∧ 3/8-b.re≤l ∧ 1-v.re-b.re≤l ∧ 1-u.re-a.re≤l := by
    exact ⟨(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨l₁,l₂,l₃,l₄⟩ := ll
  have reg := diagonal_regular (v:=v) (u:=u) (a:=a) (b:=b) t (l:=l) v0 u0 (by linarith)
    (by linarith) (by linarith) (by linarith)
  have sm : Salt.SW.closedRect (⟨d,-H⟩:ℂ) ⟨e,H⟩ ⊆ {s : ℂ | l<s.re} := by
    intro s hx
    have hr := hx.1
    change s.re ∈ uIcc d e at hr
    rw [uIcc_of_le (by linarith)] at hr
    exact ld.trans_le hr.1
  have eq := Salt.SW.rectBI_cif_eq (p:=0) (reg.mono sm) (by change d<e; linarith) (by change -H<H; linarith)
    (by exact ⟨hd,he⟩) (by exact ⟨by simpa using hH,hH⟩)
  simpa only [sub_zero,diagonalNumerator_zero t (by linarith : 0<a.re) (by linarith : 0<b.re) hq] using eq


private theorem zeta_upper {z : ℂ} (hz : 1<z.re) :
    ‖riemannZeta z‖ ≤ 1+1/(z.re-1) := by
  rw [← tsum_riemannZetaSummand hz]
  apply (norm_tsum_le_tsum_norm (summable_riemannZetaSummand hz)).trans
  apply le_trans _ (Salt.SW.tsum_rpow_neg_le hz)
  apply le_of_eq
  apply tsum_congr
  intro n
  change ‖(n:ℂ)^(-z)‖ = _
  rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_nonneg (Nat.cast_nonneg n) (by simp; linarith : (-z).re≠0),neg_re]

private theorem inv_zeta_upper {z : ℂ} {η : ℝ} (p : 0<η) (h : 1+η≤z.re) :
    ‖(riemannZeta z)⁻¹‖ ≤ 1+1/η := by
  have H := Salt.SW.norm_zeta_inv_cline_le (σ:=z.re) (by linarith) z.im
  rw [Complex.re_add_im] at H
  exact H.trans (by gcongr; linarith)

theorem cancelled_bound {q s : ℂ} (q1 : ‖q‖≤1) (rs : |s.re|≤2)
    (lo : 1/40≤(1+q+2*s).re) :
    ‖cancelledZeta q s‖ ≤ (42*5*7^2*Real.exp 13)/‖q‖^2*Real.exp (-(3/4)*s.im^2) := by
  let Y := |s.im|
  have y0 : 0≤Y := abs_nonneg _
  have ns : ‖s‖≤2+Y := (norm_le_abs_re_add_abs_im s).trans (by linarith)
  have z : ‖1+q+2*s‖≤6+2*Y := by
    have z1 := norm_add_le (1+q) (2*s)
    have z2 := norm_add_le (1:ℂ) q
    rw [norm_mul,Complex.norm_ofNat] at z1; rw [norm_one] at z2; linarith
  have small : ‖q-2*s‖≤5*(1+Y) := by
    have zz := norm_sub_le q (2*s)
    rw [norm_mul,Complex.norm_ofNat] at zz; linarith
  have reg : ‖riemannZeta₁ (1+q+2*s)‖ ≤ 42*(7*(1+Y))^2 := by
    apply (ShortPrimes.disc_zeta_growth lo).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity) (by linarith)
  have ga : ‖Complex.exp (s^2)‖≤Real.exp (4-s.im^2) := by
    rw [Complex.norm_exp,show (s^2).re=s.re^2-s.im^2 by simp [pow_two,Complex.mul_re]]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_abs s.re,pow_le_pow_left₀ (abs_nonneg _) rs 2])
  have poly : (1+Y)^3≤Real.exp (3*Y) := by
    change (1+Y)^3≤Real.exp (((3:ℕ):ℝ)*Y)
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp Y]) _
  have e : 4-s.im^2+3*Y ≤ 13-(3/4)*s.im^2 := by nlinarith [sq_nonneg (Y/2-3),sq_abs s.im]
  unfold cancelledZeta
  simp only [norm_mul,norm_div,norm_pow]
  calc
    _ ≤ Real.exp (4-s.im^2)*(5*(1+Y))/‖q‖^2 * (42*(7*(1+Y))^2) := by gcongr
    _ = (42*5*7^2/‖q‖^2)*(Real.exp (4-s.im^2)*(1+Y)^3) := by ring
    _ ≤ (42*5*7^2/‖q‖^2)*(Real.exp (4-s.im^2)*Real.exp (3*Y)) := by gcongr
    _ ≤ (42*5*7^2/‖q‖^2)*(Real.exp 13*Real.exp (-(3/4)*s.im^2)) := by
      rw [← Real.exp_add,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = _ := by ring

/-- Uniform in both Perron heights. The factor T^Re(s) gives the saving
on the new vertical line. No height of u or v enters the constant. -/
theorem numerator_bound {η : ℝ} (he : 0<η) : ∃ C : ℝ, 0<C ∧
    ∀ {T t : ℝ} {v a u b s : ℂ}, 2≤T → OnBlock T (a+t*I) → OnBlock T (b-t*I) →
    ‖a+b-1‖≤1 → 3/8≤v.re → 3/8≤u.re → 3/8≤(a+s).re → 3/8≤(b+s).re →
    1+η≤(v+u).re → 1+η≤(v+b+s).re → 1+η≤(u+a+s).re → -1 ≤ s.re → s.re≤2 →
    ‖diagonalNumerator v a u b t s‖ ≤ C/‖a+b-1‖^2*T^s.re*Real.exp (-(1/2)*s.im^2) := by
  obtain ⟨B,hB,ab⟩ := arithFactor_bounded
  obtain ⟨K,hK,gg⟩ := gamma_gaussian 2
  let Z := 1+1/η
  let D := 42*5*7^2*Real.exp 13
  refine ⟨K*D*Z^3*B,by dsimp [D,Z]; positivity,?_⟩
  intro T t v a u b s T2 ha hb hq v0 u0 a0 b0 vu vb ua sr sr'
  have sx : |s.re|≤2 := abs_le.mpr ⟨by linarith,sr'⟩
  have z : ‖riemannZeta (v+u)‖≤Z := (zeta_upper (by linarith)).trans (by
    dsimp only [Z]; apply add_le_add_right _ _; apply one_div_le_one_div_of_le he; linarith)
  have g := gg (w:=s) (y:=s.im) T2 ha hb sr sr' ((norm_le_abs_re_add_abs_im s).trans (by linarith))
    (by simpa using (show 1/8≤(a+s).re by linarith)) (by simpa using (show 1/8≤(b+s).re by linarith))
  have cc := cancelled_bound (s:=s) hq sx (by
    rw [show 1+(a+b-1)+2*s=(a+s)+(b+s) by ring,add_re]; linarith)
  have ar := ab v (a+s) u (b+s) v0 a0 u0 b0
  have iz1 := inv_zeta_upper he vb
  have iz2 := inv_zeta_upper he ua
  have prod : ‖riemannZeta (v+u)/(riemannZeta (v+b+s)*riemannZeta (u+a+s))‖≤ Z^3 := by
    rw [div_eq_mul_inv,mul_inv,norm_mul,norm_mul]
    calc
      _ ≤ Z*(Z*Z) := mul_le_mul z (mul_le_mul iz1 iz2 (norm_nonneg _) ((norm_nonneg _).trans iz1)) (by positivity) ((norm_nonneg _).trans z)
      _ = _ := by ring
  unfold diagonalNumerator gammaAtHeight
  simp only [norm_mul]
  calc
    _ ≤ (K*T^s.re*Real.exp (s.im^2/4))*(D/‖a+b-1‖^2*Real.exp (-(3/4)*s.im^2))*Z^3*B := by
      gcongr
    _ = _ := by
      have ex : Real.exp (s.im^2/4)*Real.exp (-(3/4)*s.im^2)=Real.exp (-(1/2)*s.im^2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← ex]; ring

def diagonalLine (v a u b : ℂ) (t d : ℝ) :=
  1/(2*(Real.pi:ℂ))*(∫ y : ℝ, diagonalNumerator v a u b t (vertical d y)/vertical d y)

set_option maxHeartbeats 750000 in
private theorem strip_data {η T t l : ℝ} (he : 0<η) (T2 : 2≤T) (_l₀ : -1≤l) (l₂ : l<0)
    {v a u b : ℂ} (_ha : OnBlock T (a+t*I)) (_hb : OnBlock T (b-t*I))
    (_hq : ‖a+b-1‖≤1) (v0 : 3/8≤v.re) (u0 : 3/8≤u.re) (a0 : 3/8<a.re+l) (b0 : 3/8<b.re+l)
    (_vu : 1+η≤(v+u).re) (vb : 1+η≤(v+b).re+l) (ua : 1+η≤(u+a).re+l)
    {C : ℝ} (C0 : 0<C) (bound : ∀ s : ℂ, l ≤ s.re → s.re≤2 →
      ‖diagonalNumerator v a u b t s‖ ≤ C/‖a+b-1‖^2*T^s.re*Real.exp (-(1/2)*s.im^2))
    (qn : a+b-1≠0) :
    diagonalLine v a u b t 2 - diagonalResidue v a u b = diagonalLine v a u b t l := by
  let f := fun s ↦ diagonalNumerator v a u b t s/s
  have p := norm_pos_iff.mpr qn
  have ml : l≤2 := by linarith
  have endpoints (x : ℝ) (h : x ∈ ({l,2}:Set ℝ)) : l≤x ∧ x≠0 := by
    rcases h with h|h
    · subst x; exact ⟨le_rfl,l₂.ne⟩
    · rw [Set.mem_singleton_iff.mp h]; exact ⟨ml,by norm_num⟩
  have eq := rectangle_limit f ml (2*(Real.pi:ℂ)*I*diagonalResidue v a u b) (by
    intro x hx
    obtain ⟨lx,xn⟩ := endpoints x hx
    let e := min (min (a.re+l-3/8) (b.re+l-3/8)) η /2
    have ep : 0<e := by dsimp [e]; positivity
    have ea : e≤a.re+l-3/8 := by dsimp [e]; linarith [min_le_left (min (a.re+l-3/8) (b.re+l-3/8)) η,min_le_left (a.re+l-3/8) (b.re+l-3/8)]
    have eb : e≤b.re+l-3/8 := by dsimp [e]; linarith [min_le_left (min (a.re+l-3/8) (b.re+l-3/8)) η,min_le_right (a.re+l-3/8) (b.re+l-3/8)]
    have eη : e≤η := by dsimp [e]; linarith [min_le_right (min (a.re+l-3/8) (b.re+l-3/8)) η]
    have reg := diagonal_regular (a:=a) (b:=b) t (l:=l-e) v0 u0 (by linarith) (by linarith)
      (by simp only [add_re] at vb; linarith) (by simp only [add_re] at ua; linarith)
    have op : IsOpen {s : ℂ | l-e<s.re} := isOpen_lt continuous_const Complex.continuous_re
    apply continuous_iff_continuousAt.mpr
    intro y
    have sy : (vertical x y).re=x := by simp [vertical]
    have hy : vertical x y ∈ {s : ℂ | l-e<s.re} := by change l-e<(vertical x y).re; rw [sy]; linarith
    have nz : vertical x y ≠ 0 := fun h ↦ xn (by simpa [h] using sy.symm)
    exact ContinuousAt.comp (f:=vertical x) (g:=f) ((reg.differentiableAt (op.mem_nhds hy)).continuousAt.div continuousAt_id nz)
      (by unfold vertical; fun_prop)) (by
    filter_upwards [eventually_ge_atTop (C/‖a+b-1‖^2*T^((2:ℝ))),eventually_gt_atTop (0:ℝ)] with H large hp
    intro x hx y ey
    let s := vertical x y
    have sr : s.re=x := by simp [s,vertical]
    have si : s.im=y := by simp [s,vertical]
    have ns : H≤‖s‖ := ey ▸ (si ▸ abs_im_le_norm s)
    have bd := bound s (sr ▸ hx.1) (sr ▸ hx.2)
    rw [sr,si] at bd
    change ‖diagonalNumerator v a u b t s/s‖≤_
    rw [norm_div,div_le_iff₀ (hp.trans_le ns)]
    apply bd.trans
    rw [mul_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hx.2) (by positivity)).trans (large.trans ns)) (by
    intro H h
    apply shift_rectangle t l₂ (by norm_num) h v0 u0 a0 b0 (by simp only [add_re] at vb; linarith)
      (by simp only [add_re] at ua; linarith) qn
    )
  unfold diagonalLine
  change I*_ - I*_= _ at eq
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  apply mul_left_cancel₀ I_ne_zero
  dsimp only [f] at eq
  linear_combination eq

set_option maxHeartbeats 750000 in
/-- Residue at zero and uniform power of the height on the displaced line. -/
theorem diagonal_shift {η l : ℝ} (he : 0<η) (l₀ : -1≤l) (l₂ : l<0) :
    ∃ K : ℝ, 0≤K ∧ ∀ {T t : ℝ} {v a u b : ℂ}, 2≤T →
    OnBlock T (a+t*I) → OnBlock T (b-t*I) → a+b-1≠0 → ‖a+b-1‖≤1 →
    3/8≤v.re → 3/8≤u.re → 3/8<a.re+l → 3/8<b.re+l →
    1+η≤(v+u).re → 1+η≤(v+b).re+l → 1+η≤(u+a).re+l →
    diagonalLine v a u b t 2-diagonalResidue v a u b=diagonalLine v a u b t l ∧
    ‖diagonalLine v a u b t 2-diagonalResidue v a u b‖≤K/‖a+b-1‖^2*T^l := by
  obtain ⟨C,hC,bd⟩ := numerator_bound he
  let J := ∫ y : ℝ, Real.exp (-(1/2)*y^2)
  let P : ℂ := 1/(2*(Real.pi:ℂ))
  have J0 : 0≤J := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨‖P‖*(C/|l|)*J,by positivity,?_⟩
  intro T t v a u b T2 ha hb qn hq v0 u0 a0 b0 vu vb ua
  have bound (s : ℂ) (sl : l ≤ s.re) (sr : s.re≤2) := bd (a:=a) (b:=b) (s:=s) T2 ha hb hq v0 u0
    (by simp only [add_re]; linarith : 3/8≤(a+s).re) (by simp only [add_re]; linarith : 3/8≤(b+s).re)
    vu (by rw [add_re]; linarith) (by rw [add_re]; linarith) (l₀.trans sl) sr
  have eq := strip_data (a:=a) (b:=b) (v:=v) (u:=u) he T2 l₀ l₂ ha hb hq v0 u0 a0 b0 vu vb ua hC bound qn
  refine ⟨eq,?_⟩
  rw [eq]
  let B := C/‖a+b-1‖^2*T^l/|l|
  have B0 : 0≤B := by dsimp [B]; positivity
  have gl := (integrable_exp_neg_mul_sq (b:=(1/2:ℝ)) (by norm_num)).const_mul B
  have val (y : ℝ) : ‖diagonalNumerator v a u b t (vertical l y)/vertical l y‖ ≤ B*Real.exp (-(1/2)*y^2) := by
    have r : (vertical l y).re=l := by simp [vertical]
    have i : (vertical l y).im=y := by simp [vertical]
    have ns : |l|≤‖vertical l y‖ := by simpa only [r] using abs_re_le_norm (vertical l y)
    have est := bound (vertical l y) r.ge (by rw [r]; linarith)
    rw [r,i] at est
    rw [norm_div]
    calc
      _ ≤ (C/‖a+b-1‖^2*T^l*Real.exp (-(1/2)*y^2))/|l| := div_le_div₀ (by positivity) est (abs_pos.mpr l₂.ne) ns
      _ = _ := by dsimp [B]; ring
  change ‖P*(∫ y : ℝ, diagonalNumerator v a u b t (vertical l y)/vertical l y)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ ‖P‖*(∫ y : ℝ, B*Real.exp (-(1/2)*y^2)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (norm_integral_le_integral_norm ..).trans
      exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) gl (ae_of_all _ val)
    _ = _ := by rw [integral_const_mul]; dsimp only [B,J]; ring

/-- A power saving even after the t-interval length X and both M^d
factors from Perron inversion. The two imaginary Perron ordinates are arbitrary. -/
theorem dyadic_shift_power {θ K : ℝ} (hθ : 0<θ) (hθ' : θ<1/2) (kp : 0<K) :
    let d : ℝ := 1/16
    let ν : ℝ := d*(1-2*θ)/4
    0<ν ∧ ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ (t : ℝ) (α β u v : ℂ),
      t∈Icc (X/4) (2*X) → ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X →
      1/(K*Real.log X)≤‖α+β‖ → v.re=1/2+d → u.re=1/2+d →
      X*(X^θ)^(2*d)*‖diagonalLine v (1/2+α) u (1/2+β) t 2-diagonalResidue v (1/2+α) u (1/2+β)‖
        ≤ C*X^(1-ν) := by
  intro d ν
  let l := -d+2*ν
  have pos : 0<ν := by dsimp [ν,d]; linarith
  have nu : ν<1/64 := by dsimp [ν,d]; linarith
  have lo : -1≤l := by dsimp [l,d]; linarith
  have hi : l<0 := by dsimp [l,d]; linarith
  obtain ⟨B,B0,bd⟩ := diagonal_shift pos lo hi
  let F := (1/12:ℝ)^l
  have F0 : 0<F := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨pos,B*K^2*F,by positivity,?_⟩
  have logs := (isLittleO_log_rpow_rpow_atTop (s:=ν) (2:ℕ) pos).bound zero_lt_one
  filter_upwards [logs,Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (K/ν)),eventually_ge_atTop (32:ℝ)] with X logs long big
  intro t α β u v ht hα hβ hq hv hu
  have xp : 0<X := by linarith
  have log0 : 0<Real.log X := by linarith [le_max_left 1 (K/ν)]
  have cut : K/Real.log X ≤ν := by
    rw [div_le_iff₀ log0]
    have le := (le_max_right 1 (K/ν)).trans long
    linarith [(div_le_iff₀ pos).mp le]
  have logSquare : (Real.log X)^2≤X^ν := by
    simpa only [Real.rpow_natCast,one_mul,Real.norm_of_nonneg (Real.rpow_nonneg xp.le _),
      Real.norm_of_nonneg (sq_nonneg _)] using logs
  let a : ℂ := 1/2+α
  let b : ℂ := 1/2+β
  have q : a+b-1=α+β := by dsimp [a,b]; ring
  have data (z : ℂ) (h : ‖z‖≤K/Real.log X) :
      ‖(1/2:ℂ)+z‖≤1 ∧ 1/4≤((1/2:ℂ)+z).re ∧ ((1/2:ℂ)+z).re≤3/4 ∧
      1/2-ν≤((1/2:ℂ)+z).re := by
    have zn := h.trans cut
    have tri := norm_add_le (1/2:ℂ) z
    norm_num at tri
    have rz := abs_le.mp (abs_re_le_norm z)
    simp only [add_re,div_ofNat_re,one_re]
    exact ⟨by linarith,by linarith [rz.1],by linarith [rz.2],by linarith [rz.1]⟩
  obtain ⟨na,al,ah,al'⟩ := data α hα
  obtain ⟨nb,bl,bh,bl'⟩ := data β hβ
  have ir := block_height big ht na nb al ah bl bh
  have qpos : 0<‖α+β‖ := lt_of_lt_of_le (by positivity) hq
  have qn : a+b-1≠0 := by rw [q]; exact norm_pos_iff.mp qpos
  have ql : ‖a+b-1‖≤1 := by rw [q]; linarith [norm_add_le α β,hα.trans cut,hβ.trans cut]
  have hest := (bd (v:=v) (u:=u) (a:=a) (b:=b) ir.1 ir.2.1 ir.2.2 qn ql
    (by rw [hv]; dsimp [d]; norm_num) (by rw [hu]; dsimp [d]; norm_num)
    (by change 3/8<((1/2:ℂ)+α).re+(-(1/16)+2*ν); linarith)
    (by change 3/8<((1/2:ℂ)+β).re+(-(1/16)+2*ν); linarith)
    (by rw [add_re,hv,hu]; dsimp [d]; linarith)
    (by rw [add_re,hv]; dsimp only [b,l]; linarith)
    (by rw [add_re,hu]; dsimp only [a,l]; linarith)).2
  rw [q] at hest
  have tcomp : (t/3)^l≤F*X^l := by
    dsimp only [F]; rw [← Real.mul_rpow (by norm_num) xp.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [ht.1]) hi.le
  have tpos : 0<t/3 := by linarith [ir.1]
  have iq : 1/‖α+β‖≤K*Real.log X := by
    rw [div_le_iff₀ qpos]
    have eq := (div_le_iff₀ (mul_pos kp log0)).mp hq
    linarith only [eq]
  have err : ‖diagonalLine v a u b t 2-diagonalResidue v a u b‖≤
      (B*K^2*F)*((Real.log X)^2*X^l) := by
    apply hest.trans
    rw [show B/‖α+β‖^2=B*(1/‖α+β‖)^2 by ring]
    calc
      _ ≤ (B*(K*Real.log X)^2)*(F*X^l) := by gcongr
      _ = _ := by ring
  change X*(X^θ)^(2*d)*‖diagonalLine v a u b t 2-diagonalResidue v a u b‖≤_
  apply (mul_le_mul_of_nonneg_left err (by positivity)).trans
  calc
    _ ≤ X*(X^θ)^(2*d)*((B*K^2*F)*(X^ν*X^l)) := by gcongr
    _ = _ := by
      have ex : 1-ν=1+θ*(2*d)+ν+l := by dsimp only [ν,l]; ring
      rw [← Real.rpow_mul xp.le,ex,Real.rpow_add xp (1+θ*(2*d)+ν) l,
        Real.rpow_add xp (1+θ*(2*d)) ν,Real.rpow_add xp 1 (θ*(2*d)),Real.rpow_one]; ring

/-- The difference of the original Mellin line and its residue, integrated
against both logarithmic Perron kernels and the dyadic cutoff. Indices i,j
represent positive log orders i+1 and j+1, before factorial normalization. -/
def perronShiftError (θ X : ℝ) (α β : ℂ) (w : ℝ → ℂ) (i j : ℕ) :=
  let d : ℝ := 1/16
  let M := X^θ
  let a : ℂ := 1/2+α
  let b : ℂ := 1/2+β
  ∫ t in Icc (X/4) (2*X), w t * ∫ y : ℝ, ∫ z : ℝ,
    let U := vertical d y
    let V := vertical d z
    ((M:ℂ)^(U+V))*((1:ℂ)/U^(i+2))*((1:ℂ)/V^(j+2))*
      (diagonalLine (1/2+V) a (1/2+U) b t 2-diagonalResidue (1/2+V) a (1/2+U) b)

theorem perron_shift_power {θ K : ℝ} (hθ : 0<θ) (hθ' : θ<1/2) (kp : 0<K) (i j : ℕ) :
    ∃ ν C : ℝ, 0<ν ∧ 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ (α β : ℂ) (w : ℝ → ℂ),
      ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X → 1/(K*Real.log X)≤‖α+β‖ →
      (∀ t ∈ Icc (X/4) (2*X), ‖w t‖≤1) → ‖perronShiftError θ X α β w i j‖≤C*X^(1-ν) := by
  let d : ℝ := 1/16
  let ν := d*(1-2*θ)/4
  obtain ⟨ep,C,C0,bd⟩ := dyadic_shift_power hθ hθ' kp
  let A := fun (k : ℕ) y ↦ ‖(1:ℂ)/(vertical d y)^(k+2)‖
  have ai (k : ℕ) : Integrable (A k) := (invPower_integrable k (d:=d) (by norm_num [d])).norm
  let J := fun k ↦ ∫ y : ℝ, A k y
  have J0 (k : ℕ) : 0≤J k := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨ν,2*C*J i*J j,ep,by positivity,?_⟩
  filter_upwards [bd,eventually_gt_atTop (0:ℝ)] with X bound xp
  intro α β w ha hb hq win
  let M := X^θ
  have mp : 0<M := Real.rpow_pos_of_pos xp _
  let D := C*X^(1-ν)/X
  have D0 : 0≤D := by dsimp [D]; positivity
  let f := fun t y z ↦
    let U := vertical d y
    let V := vertical d z
    (M:ℂ)^(U+V)*((1:ℂ)/U^(i+2))*((1:ℂ)/V^(j+2))*
      (diagonalLine (1/2+V) (1/2+α) (1/2+U) (1/2+β) t 2-diagonalResidue (1/2+V) (1/2+α) (1/2+U) (1/2+β))
  have point (t : ℝ) (ht : t∈Icc (X/4) (2*X)) (y z : ℝ) : ‖f t y z‖≤(D*A i y)*A j z := by
    let U := vertical d y
    let V := vertical d z
    have H := bound t α β (1/2+U) (1/2+V) ht ha hb hq (by simp [V,vertical,d]) (by simp [U,vertical,d])
    have mon : ‖(M:ℂ)^(U+V)‖=M^(2*d) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos mp]
      congr 1; simp [U,V,vertical]; ring
    dsimp only [f]
    simp only [norm_mul]
    change ‖(M:ℂ)^(U+V)‖*A i y*A j z*‖_‖≤_
    rw [mon,mul_right_comm _ (A j z),mul_right_comm _ (A i y)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (le_div_iff₀ xp).mpr
    change X*(M^(2*d))*‖_‖≤ C*X^(1-ν) at H
    linarith only [H]
  have inside (t : ℝ) (ht : t∈Icc (X/4) (2*X)) :
      ‖w t*(∫ y : ℝ, ∫ z : ℝ, f t y z)‖≤D*J i*J j := by
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (win t ht)).trans
    have inner (y : ℝ) : ‖∫ z, f t y z‖≤D*A i y*J j := by
      apply (norm_integral_le_of_norm_le ((ai j).const_mul (D*A i y)) (ae_of_all _ (point t ht y))).trans_eq
      rw [integral_const_mul]
    exact (norm_integral_le_of_norm_le (((ai i).const_mul D).mul_const (J j))
      (ae_of_all _ inner)).trans_eq (by rw [integral_mul_const,integral_const_mul])
  change ‖∫ t in Icc (X/4) (2*X), w t*(∫ y : ℝ, ∫ z : ℝ, f t y z)‖≤_
  apply (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top inside).trans
  rw [Real.volume_real_Icc_of_le (by linarith : X/4≤2*X)]
  calc
    _ ≤ D*J i*J j*(2*X) := by gcongr; linarith
    _ = _ := by dsimp only [D]; field_simp

/-- Perron's kernel for a positive logarithmic monomial, including its
factorial and vertical-line normalization. -/
def logKernel (M d : ℝ) (i : ℕ) (y : ℝ) : ℂ :=
  (1/(2*(Real.pi:ℂ)))*(M:ℂ)^(vertical d y)*((i+1).factorial:ℂ)/(vertical d y)^(i+2)

def logMonomial (M : ℝ) (i h : ℕ) : ℂ :=
  if (h:ℝ)≤M then (Real.log (M/h):ℂ)^(i+1) else 0

theorem logKernel_integrable {M d : ℝ} (mp : 0<M) (dp : 0<d) (i : ℕ) :
    Integrable (logKernel M d i) := by
  let B := ‖1/(2*(Real.pi:ℂ))‖*M^d*‖((i+1).factorial:ℂ)‖
  have bound (y : ℝ) : ‖logKernel M d i y‖=B*‖(1:ℂ)/(vertical d y)^(i+2)‖ := by
    simp [logKernel,B,Complex.norm_cpow_eq_rpow_re_of_pos mp,vertical,div_eq_mul_inv]
  apply ((invPower_integrable i dp).norm.const_mul B).mono' _ (ae_of_all _ fun y ↦ (bound y).le)
  have nz (y : ℝ) : vertical d y≠0 := by intro h; have h' := congrArg Complex.re h; simp [vertical] at h'; linarith
  have cv : Continuous (vertical d) := by unfold vertical; fun_prop
  have cm : Continuous (fun y ↦ (M:ℂ)^(vertical d y)) := by fun_prop (disch := first | left; exact_mod_cast mp.ne' | exact_mod_cast mp.ne')
  exact (((continuous_const.mul cm).mul continuous_const).div (cv.pow _) (fun y ↦ pow_ne_zero _ (nz y))).aestronglyMeasurable

theorem perron_nat_weight {M d : ℝ} (mp : 0<M) (dp : 0<d) (i : ℕ) {h : ℕ} (hp : 0<h) (b : ℂ) :
    (∫ y, logKernel M d i y*dirPower (b+vertical d y) h) = dirPower b h*logMonomial M i h := by
  have hn : h≠0 := hp.ne'
  have hr : 0<(h:ℝ) := by exact_mod_cast hp
  let Y := M/(h:ℝ)
  have yp : 0<Y := div_pos mp hr
  have H := log_perron i dp yp
  have cut : logMonomial M i h = if 1≤Y then (Real.log Y:ℂ)^(i+1) else 0 := by
    simp only [logMonomial,Y,one_le_div hr]
  rw [cut,← H]
  unfold mellinInv
  simp only [Complex.real_smul,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat]
  let P : ℂ := 1/(2*(Real.pi:ℂ))
  change _=dirPower b h*(P*(∫ y : ℝ, ((Y⁻¹:ℝ):ℂ)^(-vertical d y)*(_/(vertical d y)^(i+2))))
  rw [← mul_assoc,← integral_const_mul]
  apply integral_congr_ae; filter_upwards with y
  rw [Complex.ofReal_inv,Complex.inv_cpow_ofReal_nonneg yp.le,Complex.cpow_neg,inv_inv,
    dirPower_add b _ hn,dirPower_apply _ hn,dirPower_apply _ hn]
  dsimp only [logKernel,Y,P]
  rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg mp.le hr.le]
  push_cast; ring

def mollifiedDivisor (M : ℝ) (i : ℕ) (b a : ℂ) (q : ℕ) :=
  ∑ p ∈ q.divisorsAntidiagonal, (ArithmeticFunction.moebius : ArithmeticFunction ℂ) p.1 *
    dirPower b p.1 * logMonomial M i p.1 * dirPower a p.2

private theorem one_divisor_integrable {M d : ℝ} (mp : 0<M) (dp : 0<d) (i : ℕ)
    {h : ℕ} (hp : 0<h) (b : ℂ) :
    Integrable (fun y ↦ logKernel M d i y*dirPower (b+vertical d y) h) := by
  apply ((logKernel_integrable mp dp i).norm.mul_const ((h:ℝ)^(-(b.re+d)))).mono' _ (ae_of_all _ fun y ↦ ?_)
  · have hn : (h:ℂ)≠0 := by exact_mod_cast hp.ne'
    have sm : Continuous (fun y ↦ dirPower (b+vertical d y) h) := by
      simp only [dirPower_apply _ hp.ne',one_div,← Complex.cpow_neg,vertical]
      fun_prop (disch := first | left; exact hn | exact Complex.cpow_ne_zero _ hn | exact hn)
    exact (logKernel_integrable mp dp i).aestronglyMeasurable.mul sm.aestronglyMeasurable
  · rw [norm_mul,dirPower_norm _ hp]; simp [vertical]

theorem perron_divisor {M d : ℝ} (mp : 0<M) (dp : 0<d) (i : ℕ) (b a : ℂ) (q : ℕ) :
    (∫ y, logKernel M d i y*divisorFactor (b+vertical d y) a q) = mollifiedDivisor M i b a q := by
  let F := fun (p : ℕ×ℕ) y ↦ ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) p.1*dirPower a p.2)*
    (logKernel M d i y*dirPower (b+vertical d y) p.1)
  have eq (y : ℝ) : logKernel M d i y*divisorFactor (b+vertical d y) a q = ∑ p ∈ q.divisorsAntidiagonal, F p y := by
    simp only [divisorFactor,ArithmeticFunction.mul_apply,ArithmeticFunction.pmul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _; dsimp only [F]; ring
  simp_rw [eq]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl; intro p hp
    have hh := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
    dsimp only [F]; rw [integral_const_mul,perron_nat_weight mp dp i (Nat.pos_of_ne_zero hh.1)]; ring
  · intro p hp
    exact (one_divisor_integrable mp dp i (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).1) b).const_mul _

private theorem divisor_cont (b a : ℂ) (d : ℝ) (q : ℕ) :
    Continuous (fun y ↦ divisorFactor (b+vertical d y) a q) := by
  simp only [divisorFactor,ArithmeticFunction.mul_apply,ArithmeticFunction.pmul_apply]
  apply continuous_finsetSum; intro p hp
  have hn := (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).1
  simp only [dirPower_apply _ hn,one_div,← Complex.cpow_neg,vertical]
  fun_prop (disch := first | left; exact_mod_cast hn | exact_mod_cast hn)

private theorem sum_kernel {ι : Type*} [Countable ι] {K : ℝ → ℂ} {F : ι → ℝ → ℂ} {B : ι → ℝ}
    (ki : Integrable K) (bi : Summable B) (fm : ∀ q, StronglyMeasurable (F q))
    (bd : ∀ q y, ‖F q y‖≤B q) :
    HasSum (fun q ↦ ∫ y, K y*F q y) (∫ y, K y*(∑' q, F q y)) := by
  let f := fun q y ↦ K y*F q y
  have pt (q y) : ‖f q y‖≤‖K y‖*B q := by rw [norm_mul]; gcongr; exact bd q y
  have fi (q) : Integrable (f q) := (ki.norm.mul_const (B q)).mono'
    (ki.aestronglyMeasurable.mul (fm q).aestronglyMeasurable) (ae_of_all _ (pt q))
  have tot : Summable (fun q ↦ ∫ y, ‖f q y‖) := by
    apply (bi.mul_left (∫ y, ‖K y‖)).of_nonneg_of_le (fun q ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
    rw [← integral_mul_const]; exact integral_mono (fi q).norm (ki.norm.mul_const _) (pt q)
  have H := hasSum_integral_of_summable_integral_norm fi tot
  simpa only [f,tsum_mul_left] using H

/-- The two logarithmic inversions of the full Euler diagonal, before the
s-contour shift. Both Möbius factors and both finite h,k cutoffs are retained. -/
theorem perron_diagonal {M d : ℝ} (mp : 0<M) (dp : 0<d) (i j : ℕ) {a b : ℂ}
    (da : 1<a.re-(1/2+d)) (db : 1<b.re-(1/2+d)) :
    (∫ y, logKernel M d i y * ∫ z, logKernel M d j z *
      diagonalSeries (1/2+vertical d z) a (1/2+vertical d y) b) =
    ∑' q : ℕ, mollifiedDivisor M j (1/2) a q * mollifiedDivisor M i (1/2) b q := by
  let D := 1/2+d
  let X := fun v : ℂ ↦ ∑' m : ℕ, (m:ℝ)^(D-v.re)
  let E := fun (v : ℂ) (q : ℕ) ↦ (q:ℝ)^(-D)*X v
  let V := fun y ↦ (1/2:ℂ)+vertical d y
  have vr (y) : (V y).re=D := by simp [D,V,vertical]
  have bound {v : ℂ} (vd : 1<v.re-D) (q : ℕ) (y : ℝ) : ‖divisorFactor (V y) v q‖≤E v q := by
    rcases q.eq_zero_or_pos with rfl|qp
    · rw [(divisorFactor _ _).map_zero,norm_zero]; dsimp only [E,X]; positivity
    · simpa only [E,X,vr] using divisor_bound (v:=V y) (a:=v) (by rw [vr]; exact vd) qp
  have ss : Summable (fun q ↦ E a q*E b q) := by
    have sum := (Real.summable_nat_rpow.mpr (show (-D)+(-D)< -1 by dsimp only [D]; linarith)).mul_right (X a*X b)
    apply sum.congr; intro q
    rcases q.eq_zero_or_pos with rfl|qp
    · have dn : -D≠0 := by dsimp only [D]; linarith
      have dn' : -D+-D≠0 := by dsimp only [D]; linarith
      simp [E,Real.zero_rpow dn,Real.zero_rpow dn']
    · dsimp only [E]; rw [Real.rpow_add (by exact_mod_cast qp : 0<(q:ℝ))]; ring
  let K := logKernel M d j
  let J := ∫ z, ‖K z‖
  have ki := logKernel_integrable mp dp j
  have j0 : 0≤J := integral_nonneg fun _ ↦ norm_nonneg _
  have cut (q) : ‖mollifiedDivisor M j (1/2) a q‖≤J*E a q := by
    rw [← perron_divisor mp dp]
    apply (norm_integral_le_integral_norm ..).trans
    change _≤(∫ z, ‖K z‖)*_
    rw [← integral_mul_const]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (ki.norm.mul_const _)
      (ae_of_all _ fun z ↦ by change ‖K z*divisorFactor (V z) a q‖≤‖K z‖*E a q; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bound da q z) (norm_nonneg _))
  have inner (y : ℝ) :
      (∫ z, K z*diagonalSeries (V z) a (V y) b) =
        ∑' q : ℕ, mollifiedDivisor M j (1/2) a q*divisorFactor (V y) b q := by
    let f := fun (q : ℕ) z ↦ divisorFactor (V z) a q*divisorFactor (V y) b q
    have h := sum_kernel (F:=f) ki ss (fun q ↦ (divisor_cont _ _ _ q).stronglyMeasurable.mul stronglyMeasurable_const)
      (fun q z ↦ by rw [norm_mul]; exact mul_le_mul (bound da q z) (bound db q y) (norm_nonneg _) ((norm_nonneg _).trans (bound da q z)))
    change (∫ z, K z*∑' q, f q z)=_
    rw [← h.tsum_eq]
    apply tsum_congr; intro q
    dsimp only [f]; simp_rw [← mul_assoc,integral_mul_const]
    rw [perron_divisor mp dp]
  change (∫ y, logKernel M d i y * ∫ z, K z*diagonalSeries (V z) a (V y) b)=_
  simp_rw [inner]
  let f := fun (q : ℕ) y ↦ mollifiedDivisor M j (1/2) a q*divisorFactor (V y) b q
  have h := sum_kernel (F:=f) (logKernel_integrable mp dp i) (ss.mul_left J)
    (fun q ↦ stronglyMeasurable_const.mul (divisor_cont _ _ _ q).stronglyMeasurable)
    (fun q y ↦ by
      rw [norm_mul,← mul_assoc]
      exact mul_le_mul (cut q) (bound db q y) (norm_nonneg _) ((norm_nonneg _).trans (cut q)))
  rw [← h.tsum_eq]
  apply tsum_congr; intro q
  dsimp only [f]; simp_rw [mul_left_comm (logKernel _ _ _ _) _,integral_const_mul]
  rw [perron_divisor mp dp]

private theorem divisor_joint {Y : Type*} [TopologicalSpace Y] {v a : Y → ℂ} (cv : Continuous v) (ca : Continuous a) (q : ℕ) :
    Continuous (fun y ↦ divisorFactor (v y) (a y) q) := by
  have powCont {f : Y → ℂ} (cf : Continuous f) (n : ℕ) (hn : n≠0) : Continuous (fun y ↦ dirPower (f y) n) := by
    simp only [dirPower_apply _ hn,one_div,← Complex.cpow_neg]
    fun_prop (disch := first | left; exact_mod_cast hn | exact_mod_cast hn)
  simp only [divisorFactor,ArithmeticFunction.mul_apply,ArithmeticFunction.pmul_apply]
  apply continuous_finsetSum; intro p hp
  obtain ⟨h1,h2⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
  exact (continuous_const.mul (powCont cv _ h1)).mul (powCont ca _ h2)

private theorem initial_series {d : ℝ} (dp : 0<d) {a b : ℂ}
    (da : 1<a.re+2-(1/2+d)) (db : 1<b.re+2-(1/2+d)) :
    let S := fun p : (ℝ×ℝ)×ℝ ↦ diagonalSeries (1/2+vertical d p.1.2) (a+vertical 2 p.2)
      (1/2+vertical d p.1.1) (b+vertical 2 p.2)
    Continuous S ∧ ∃ B : ℝ, ∀ p, ‖S p‖≤B := by
  intro S
  let D := 1/2+d
  let X := fun v : ℂ ↦ ∑' m : ℕ, (m:ℝ)^(D-(v.re+2))
  let E := fun q : ℕ ↦ (q:ℝ)^(-D+-D)*(X a*X b)
  have ss : Summable E := (Real.summable_nat_rpow.mpr (show -D+-D< -1 by dsimp [D]; linarith)).mul_right _
  let V := fun y ↦ (1/2:ℂ)+vertical d y
  let F := fun q (p : (ℝ×ℝ)×ℝ) ↦ diagonalCoeff (V p.1.2) (a+vertical 2 p.2) (V p.1.1) (b+vertical 2 p.2) q
  have vr (y) : (V y).re=D := by simp [V,vertical,D]
  have rr (z : ℂ) (y) : (z+vertical 2 y).re=z.re+2 := by simp [vertical]
  have bd (q : ℕ) (p : (ℝ×ℝ)×ℝ) : ‖F q p‖≤E q := by
    rcases q.eq_zero_or_pos with rfl|qp
    · change ‖diagonalCoeff _ _ _ _ 0‖≤_; rw [ArithmeticFunction.map_zero,norm_zero]
      dsimp [E,X]; positivity
    · have major {v : ℂ} (vd : 1<v.re+2-D) (y r : ℝ) :
          ‖divisorFactor (V y) (v+vertical 2 r) q‖≤(q:ℝ)^(-D)*X v := by
        simpa only [X,vr,rr] using divisor_bound (v:=V y) (a:=v+vertical 2 r) (by rw [rr,vr]; exact vd) qp
      dsimp only [F,diagonalCoeff,ArithmeticFunction.pmul_apply]
      rw [norm_mul]
      apply (mul_le_mul (major da p.1.2 p.2) (major db p.1.1 p.2) (norm_nonneg _) ((norm_nonneg _).trans (major da p.1.2 p.2))).trans_eq
      dsimp only [E]; rw [Real.rpow_add (by exact_mod_cast qp : 0<(q:ℝ))]; ring
  have cv (q : ℕ) : Continuous (F q) := by
    dsimp only [F,diagonalCoeff,ArithmeticFunction.pmul_apply]
    apply Continuous.mul <;> apply divisor_joint <;> dsimp only [V,vertical] <;> fun_prop
  exact ⟨continuous_tsum cv ss bd,∑' q, E q,fun p ↦
    have h := ss.of_nonneg_of_le (fun q ↦ norm_nonneg (F q p)) (fun q ↦ bd q p)
    (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (fun q ↦ bd q p) ss)⟩

/-- Absolute interchange of the original s line with both Perron inversions.
L may include the full gamma kernel on Re(s)=2. -/
theorem perron_diagonal_fubini {M d : ℝ} (mp : 0<M) (dp : 0<d) (i j : ℕ) {a b : ℂ}
    (da : 1<a.re+2-(1/2+d)) (db : 1<b.re+2-(1/2+d)) {L : ℝ → ℂ} (li : Integrable L) :
    (∫ y, logKernel M d i y*∫ z, logKernel M d j z*∫ r, L r*
      diagonalSeries (1/2+vertical d z) (a+vertical 2 r) (1/2+vertical d y) (b+vertical 2 r)) =
    ∫ r, L r*∑' q : ℕ, mollifiedDivisor M j (1/2) (a+vertical 2 r) q *
      mollifiedDivisor M i (1/2) (b+vertical 2 r) q := by
  let S := fun p : (ℝ×ℝ)×ℝ ↦ diagonalSeries (1/2+vertical d p.1.2) (a+vertical 2 p.2)
    (1/2+vertical d p.1.1) (b+vertical 2 p.2)
  obtain ⟨sc,B,bd⟩ := initial_series dp da db
  let U := logKernel M d i
  let V := logKernel M d j
  have ui : Integrable U := logKernel_integrable mp dp i
  have vi : Integrable V := logKernel_integrable mp dp j
  let μ : Measure (ℝ×ℝ) := volume.prod volume
  let F := fun (p : ℝ×ℝ) r ↦ U p.1*V p.2*(L r*S (p,r))
  have iuv := ui.mul_prod vi
  have i3 : Integrable (Function.uncurry F) (μ.prod volume) := by
    have G : Integrable (fun p : ℝ×ℝ ↦ ‖U p.1*V p.2‖) μ := iuv.norm
    have LM := ((G.mul_prod li.norm).mul_const B)
    have product := (iuv.mul_prod li).aestronglyMeasurable.mul sc.aestronglyMeasurable
    apply LM.mono' _ (ae_of_all _ fun p ↦ ?_)
    · apply product.congr; filter_upwards with p; change (U _*V _*L _)*S p = (U _*V _)*(L _*S p); ring
    · change ‖U p.1.1*V p.1.2*(L p.2*S p)‖≤(‖U p.1.1*V p.1.2‖*‖L p.2‖)*B
      rw [norm_mul,norm_mul (L p.2),← mul_assoc]; exact mul_le_mul_of_nonneg_left (bd p) (by positivity)
  have bring (y z : ℝ) :
      (∫ r, F (y,z) r) = U y*(V z*(∫ r, L r*S ((y,z),r))) := by
    dsimp only [F]; rw [integral_const_mul]; ring
  have ret (r : ℝ) : (∫ y, ∫ z, F (y,z) r) =
      L r*∑' q : ℕ, mollifiedDivisor M j (1/2) (a+vertical 2 r) q*mollifiedDivisor M i (1/2) (b+vertical 2 r) q := by
    have e (y z : ℝ) : F (y,z) r = L r*(U y*(V z*S ((y,z),r))) := by dsimp only [F]; ring
    simp_rw [e,integral_const_mul]
    exact congrArg (fun x ↦ L r*x) (perron_diagonal (a:=a+vertical 2 r) (b:=b+vertical 2 r) mp dp i j (by simpa [vertical] using da) (by simpa [vertical] using db))
  calc
    _ = ∫ y, ∫ z, ∫ r, F (y,z) r := by simp_rw [bring,integral_const_mul]; rfl
    _ = ∫ p, ∫ r, F p r ∂volume ∂μ := (integral_prod (fun p ↦ ∫ r, F p r) i3.integral_prod_left).symm
    _ = ∫ r, ∫ p, F p r ∂μ := integral_integral_swap i3
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [i3.prod_left_ae] with r hr
      exact (integral_prod _ hr).trans (ret r)

def logDiagonal (M : ℝ) (a b : ℂ) (t : ℝ) (i j : ℕ) :=
  (1/(2*(Real.pi:ℂ)))*(∫ r, mellinKernel (a+t*I) (b-t*I) 2 r * ∑' q : ℕ,
    mollifiedDivisor M j (1/2) (a+vertical 2 r) q * mollifiedDivisor M i (1/2) (b+vertical 2 r) q)

def projectLines (M d : ℝ) (i j : ℕ) (H : ℝ×ℝ → ℂ) :=
  ∫ y, logKernel M d i y * ∫ z, logKernel M d j z * H (y,z)

private def initialAt (a b : ℂ) (d t : ℝ) (p : ℝ×ℝ) :=
  diagonalLine (1/2+vertical d p.2) a (1/2+vertical d p.1) b t 2

def residueAt (a b : ℂ) (d : ℝ) (p : ℝ×ℝ) :=
  diagonalResidue (1/2+vertical d p.2) a (1/2+vertical d p.1) b

private theorem initial_rep {a b : ℂ} {d : ℝ} (dp : 0<d)
    (da : 1<a.re+2-(1/2+d)) (db : 1<b.re+2-(1/2+d)) (qn : a+b-1≠0)
    (q1 : ‖a+b-1‖≤1) (t : ℝ) (y z : ℝ) :
    initialAt a b d t (y,z) = ∫ r, (1/(2*(Real.pi:ℂ))*mellinKernel (a+t*I) (b-t*I) 2 r)*
      diagonalSeries (1/2+vertical d z) (a+vertical 2 r) (1/2+vertical d y) (b+vertical 2 r) := by
  have e (r) := numerator_on_initial_line (a:=a) (b:=b) (v:=1/2+vertical d z) (u:=1/2+vertical d y) (s:=vertical 2 r) t
    (by simpa [vertical] using da) (by simpa [vertical] using db) (by simp [vertical]; linarith) qn
    (by
      intro bad
      have low := (abs_le.mp ((abs_re_le_norm (a+b-1)).trans q1)).1
      have rr := congrArg Complex.re bad
      norm_num [vertical,Complex.mul_re] at rr
      simp only [sub_re,add_re,one_re] at low
      linarith)
  unfold initialAt diagonalLine
  rw [← integral_const_mul]
  apply integral_congr_ae; filter_upwards with r
  rw [e]; unfold mellinKernel gammaAtHeight
  rw [show a+t*I+(b-t*I)-1=a+b-1 by ring]; ring

theorem initial_log_diagonal {a b : ℂ} {M d : ℝ} (mp : 0<M) (dp : 0<d) (i j : ℕ)
    (ap : 0<a.re) (bp : 0<b.re) (da : 1<a.re+2-(1/2+d)) (db : 1<b.re+2-(1/2+d))
    (qn : a+b-1≠0) (q1 : ‖a+b-1‖≤1) (t : ℝ) :
    projectLines M d i j (initialAt a b d t) = logDiagonal M a b t i j := by
  let P : ℂ := 1/(2*(Real.pi:ℂ))
  have qt : a+t*I+(b-t*I)-1=a+b-1 := by ring
  have li := (mellin_two_integrable (by simpa using ap : 0<(a+t*I).re) (by simpa using bp : 0<(b-t*I).re)
    (by rw [qt]; exact norm_pos_iff.mpr qn) (by rwa [qt])).const_mul P
  unfold projectLines
  simp_rw [initial_rep dp da db qn q1]
  rw [perron_diagonal_fubini mp dp i j da db li]
  dsimp only [logDiagonal]
  simp_rw [mul_assoc,integral_const_mul]
  rfl

private theorem project_bounded {M d : ℝ} (mp : 0<M) (dp : 0<d) (i j : ℕ) {H : ℝ×ℝ → ℂ} {C : ℝ}
    (bd : ∀ p, ‖H p‖≤C) : ‖projectLines M d i j H‖ ≤
    (∫ y, ‖logKernel M d i y‖)*(∫ z, ‖logKernel M d j z‖)*C := by
  let K := logKernel M d i
  let L := logKernel M d j
  have ki := logKernel_integrable mp dp i
  have li := logKernel_integrable mp dp j
  have inner (y) : ‖∫ z, L z*H (y,z)‖≤(∫ z, ‖L z‖)*C := by
    refine (norm_integral_le_of_norm_le (li.norm.mul_const C) (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
    · simpa only [norm_mul] using mul_le_mul_of_nonneg_left (bd (y,z)) (norm_nonneg (L z))
    · rw [integral_mul_const]
  refine (norm_integral_le_of_norm_le (ki.norm.mul_const ((∫ z, ‖L z‖)*C)) (ae_of_all _ fun y ↦ ?_)).trans_eq ?_
  · exact (norm_mul ..).le.trans (mul_le_mul_of_nonneg_left (inner y) (norm_nonneg (K y)))
  · rw [integral_mul_const,mul_assoc]

private theorem initial_major {a b : ℂ} {d : ℝ} (dp : 0<d) (ap : 0<a.re) (bp : 0<b.re)
    (da : 1<a.re+2-(1/2+d)) (db : 1<b.re+2-(1/2+d)) (qn : a+b-1≠0) (q1 : ‖a+b-1‖≤1) (t : ℝ) :
    StronglyMeasurable (initialAt a b d t) ∧ ∃ C : ℝ, ∀ p, ‖initialAt a b d t p‖≤C := by
  let L := fun r ↦ (1/(2*(Real.pi:ℂ)))*mellinKernel (a+t*I) (b-t*I) 2 r
  let S := fun p : (ℝ×ℝ)×ℝ ↦ diagonalSeries (1/2+vertical d p.1.2) (a+vertical 2 p.2)
    (1/2+vertical d p.1.1) (b+vertical 2 p.2)
  obtain ⟨sc,B,bd⟩ := initial_series dp da db
  have qt : a+t*I+(b-t*I)-1=a+b-1 := by ring
  have li : Integrable L := (mellin_two_integrable (by simpa using ap) (by simpa using bp)
    (by rw [qt]; exact norm_pos_iff.mpr qn) (by rwa [qt])).const_mul _
  have lc : Continuous L := continuous_const.mul (mellin_two_cont (by simpa using ap) (by simpa using bp))
  have e : initialAt a b d t=fun p ↦ ∫ r, L r*S (p,r) := by
    ext ⟨y,z⟩; exact initial_rep dp da db qn q1 t y z
  rw [e]
  refine ⟨((lc.comp continuous_snd).mul sc).stronglyMeasurable.integral_prod_right' (ν:=volume),
    (∫ r, ‖L r‖)*B, fun p ↦ ?_⟩
  refine (norm_integral_le_of_norm_le (li.norm.mul_const B) (ae_of_all _ fun r ↦ ?_)).trans_eq ?_
  · exact (norm_mul ..).le.trans (mul_le_mul_of_nonneg_left (bd (p,r)) (norm_nonneg _))
  · rw [integral_mul_const]

private theorem residue_meas (a b : ℂ) (d : ℝ) : StronglyMeasurable (residueAt a b d) := by
  let U := fun p : ℝ×ℝ ↦ (1/2:ℂ)+vertical d p.1
  let V := fun p : ℝ×ℝ ↦ (1/2:ℂ)+vertical d p.2
  have uc : Continuous U := by unfold U vertical; fun_prop
  have vc : Continuous V := by unfold V vertical; fun_prop
  have zm : Measurable riemannZeta := measurable_of_continuousOn_compl_singleton 1
    (fun _ hz ↦ (differentiableAt_riemannZeta hz).continuousAt.continuousWithinAt)
  have af : StronglyMeasurable (fun p ↦ arithFactor (V p) a (U p) b) := by
    apply StronglyMeasurable.tprod
    intro n
    have nc : (n:ℕ)≠0 := n.prop.ne_zero
    have powC {f : ℝ×ℝ → ℂ} (fc : Continuous f) : Continuous (fun p ↦ dirPower (f p) n) := by
      simp only [dirPower_apply _ nc,one_div,← Complex.cpow_neg]
      fun_prop (disch := first | left; exact_mod_cast nc | exact_mod_cast nc)
    have mv := (powC vc).measurable
    have mu := (powC uc).measurable
    have one : Measurable (fun _ : ℝ×ℝ ↦ (1:ℂ)) := measurable_const
    have hk := mv.mul mu
    have hn := mv.mul (measurable_const (a:=dirPower b n))
    have km := mu.mul (measurable_const (a:=dirPower a n))
    exact (((((one.add hk).sub hn).sub km).mul (one.sub hk)).div ((one.sub hn).mul (one.sub km))).stronglyMeasurable
  unfold residueAt diagonalResidue
  apply StronglyMeasurable.mul _ af
  apply Measurable.stronglyMeasurable
  change Measurable (fun p ↦ riemannZeta (V p+U p)*riemannZeta (a+b)/(riemannZeta (V p+b)*riemannZeta (U p+a)))
  exact ((zm.comp (vc.add uc).measurable).mul measurable_const).div
    ((zm.comp (vc.add continuous_const).measurable).mul (zm.comp (uc.add continuous_const).measurable))

private theorem project_integrable {M d : ℝ} (mp : 0<M) (dp : 0<d) (i j : ℕ) {F : ℝ×ℝ → ℂ}
    (fm : StronglyMeasurable F) {B : ℝ} (fb : ∀ p, ‖F p‖≤B) :
    Integrable (fun p : ℝ×ℝ ↦ logKernel M d i p.1*logKernel M d j p.2*F p) (volume.prod volume) := by
  have uv := (logKernel_integrable mp dp i).mul_prod (logKernel_integrable mp dp j)
  apply (uv.norm.mul_const B).mono' (uv.aestronglyMeasurable.mul fm.aestronglyMeasurable)
  filter_upwards with p
  exact (norm_mul ..).le.trans (mul_le_mul_of_nonneg_left (fb p) (norm_nonneg _))

private theorem project_prod {M d : ℝ} {i j : ℕ} {F : ℝ×ℝ → ℂ}
    (h : Integrable (fun p : ℝ×ℝ ↦ logKernel M d i p.1*logKernel M d j p.2*F p) (volume.prod volume)) :
    projectLines M d i j F = ∫ p : ℝ×ℝ, logKernel M d i p.1*logKernel M d j p.2*F p ∂volume.prod volume := by
  rw [integral_prod _ h]
  simp only [projectLines,mul_assoc,integral_const_mul]

private theorem projected_error {M d D : ℝ} (mp : 0<M) (dp : 0<d) (i j : ℕ) {a b : ℂ} (t : ℝ)
    (ap : 0<a.re) (bp : 0<b.re) (da : 1<a.re+2-(1/2+d)) (db : 1<b.re+2-(1/2+d))
    (qn : a+b-1≠0) (q1 : ‖a+b-1‖≤1) (bd : ∀ p, ‖initialAt a b d t p-residueAt a b d p‖≤D) :
    ‖logDiagonal M a b t i j-projectLines M d i j (residueAt a b d)‖ ≤
      (∫ y, ‖logKernel M d i y‖)*(∫ z, ‖logKernel M d j z‖)*D := by
  let F := initialAt a b d t
  let G := residueAt a b d
  obtain ⟨fm,B,fb⟩ := initial_major dp ap bp da db qn q1 t
  have gm := residue_meas a b d
  have fi := project_integrable mp dp i j fm fb
  have gb (p) : ‖G p‖≤D+B := by
    rw [show G p=F p-(F p-G p) by ring]
    linarith [norm_sub_le (F p) (F p-G p),fb p,bd p]
  have gi := project_integrable mp dp i j gm gb
  have di := project_integrable mp dp i j (fm.sub gm) bd
  rw [← initial_log_diagonal mp dp i j ap bp da db qn q1 t,project_prod fi,project_prod gi,← integral_sub fi gi]
  have eq : (∫ p : ℝ×ℝ, logKernel M d i p.1*logKernel M d j p.2*F p-logKernel M d i p.1*logKernel M d j p.2*G p ∂volume.prod volume) =
      projectLines M d i j (F-G) := by rw [project_prod di]; simp only [Pi.sub_apply,mul_sub,F,G]
  rw [eq]; exact project_bounded mp dp i j bd

private def kernelMass (d : ℝ) (i : ℕ) := ‖(1/(2*(Real.pi:ℂ)))*((i+1).factorial:ℂ)‖ *
  (∫ y, ‖(1:ℂ)/(vertical d y)^(i+2)‖)

private theorem kernel_mass {M : ℝ} (mp : 0<M) (d : ℝ) (i : ℕ) :
    (∫ y, ‖logKernel M d i y‖)=kernelMass d i*M^d := by
  have eq (y : ℝ) : ‖logKernel M d i y‖ =
      (‖(1/(2*(Real.pi:ℂ)))*((i+1).factorial:ℂ)‖*M^d)*‖(1:ℂ)/(vertical d y)^(i+2)‖ := by
    simp only [logKernel,norm_div,norm_mul,norm_one,Complex.norm_cpow_eq_rpow_re_of_pos mp,show (vertical d y).re=d by simp [vertical]]; ring
  simp_rw [eq,integral_const_mul]; unfold kernelMass; ring

/-- Residue error for the actual log-cut diagonal, using normalized Mellin
and Perron integrals (including both factorials). -/
def logDiagonalRemainder (θ X : ℝ) (α β : ℂ) (w : ℝ → ℂ) (i j : ℕ) :=
  let a : ℂ := 1/2+α
  let b : ℂ := 1/2+β
  ∫ t in Icc (X/4) (2*X), w t*(logDiagonal (X^θ) a b t i j-
    projectLines (X^θ) (1/16) i j (residueAt a b (1/16)))

theorem log_diagonal_residue_power {θ K : ℝ} (hθ : 0<θ) (hθ' : θ<1/2) (kp : 0<K) (i j : ℕ) :
    let ν := (1-2*θ)/64
    0<ν ∧ ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ (α β : ℂ) (w : ℝ → ℂ) (W : ℝ),
      ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X → 1/(K*Real.log X)≤‖α+β‖ → 0≤W →
      (∀ t ∈ Icc (X/4) (2*X), ‖w t‖≤W) → ‖logDiagonalRemainder θ X α β w i j‖≤C*W*X^(1-ν) := by
  intro ν
  let d : ℝ := 1/16
  obtain ⟨ep,C,C0,dy⟩ := dyadic_shift_power hθ hθ' kp
  have conv : (1/16:ℝ)*(1-2*θ)/4=ν := by dsimp only [ν]; ring
  rw [conv] at ep dy
  let J := kernelMass d i*kernelMass d j
  have non (k : ℕ) : 0≤kernelMass d k := mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
  have J0 : 0≤J := mul_nonneg (non i) (non j)
  refine ⟨ep,2*J*C,by positivity,?_⟩
  filter_upwards [dy,Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (16*K)),eventually_ge_atTop (32:ℝ)] with X dy lg big
  intro α β w W ha hb hq W0 win
  let M := X^θ
  let a : ℂ := 1/2+α
  let b : ℂ := 1/2+β
  have xp : 0<X := by linarith
  have mp : 0<M := Real.rpow_pos_of_pos xp _
  have lp : 0<Real.log X := by linarith [le_max_left 1 (16*K)]
  have cut : K/Real.log X≤1/16 := (div_le_iff₀ lp).mpr (by linarith [le_max_right 1 (16*K)])
  have an := abs_le.mp ((abs_re_le_norm α).trans (ha.trans cut))
  have bn := abs_le.mp ((abs_re_le_norm β).trans (hb.trans cut))
  have ar : a.re=1/2+α.re := by simp [a]
  have br : b.re=1/2+β.re := by simp [b]
  have qeq : a+b-1=α+β := by dsimp only [a,b]; ring
  have qn : a+b-1≠0 := by rw [qeq,← norm_pos_iff]; exact (by positivity : 0<1/(K*Real.log X)).trans_le hq
  have q1 : ‖a+b-1‖≤1 := by rw [qeq]; linarith [norm_add_le α β,ha.trans cut,hb.trans cut]
  let D := C*X^(1-ν)/(X*M^(2*d))
  have bd (t : ℝ) (ht : t∈Icc (X/4) (2*X)) (p : ℝ×ℝ) : ‖initialAt a b d t p-residueAt a b d p‖≤D := by
    have e := dy t α β (1/2+vertical d p.1) (1/2+vertical d p.2) ht ha hb hq
      (by simp [vertical,d]) (by simp [vertical,d])
    apply (le_div_iff₀ (mul_pos xp (Real.rpow_pos_of_pos mp _))).mpr
    change _*(X*M^(2*d))≤_; rw [mul_comm]; exact e
  have point (t : ℝ) (ht : t∈Icc (X/4) (2*X)) :
      ‖w t*(logDiagonal M a b t i j-projectLines M d i j (residueAt a b d))‖ ≤ W*J*C*X^(1-ν)/X := by
    have e := projected_error mp (by norm_num [d] : 0<d) i j t (by linarith [an.1]) (by linarith [bn.1])
      (by dsimp only [d]; linarith [an.1]) (by dsimp only [d]; linarith [bn.1]) qn q1 (bd t ht)
    rw [norm_mul]
    apply (mul_le_mul (win t ht) e (norm_nonneg _) W0).trans_eq
    rw [kernel_mass mp,kernel_mass mp]
    have pow : M^(2*d)=M^d*M^d := by rw [two_mul,Real.rpow_add mp]
    dsimp only [D,J]; rw [pow]; field_simp [ne_of_gt (Real.rpow_pos_of_pos mp d)]
  apply (norm_setIntegral_le_of_norm_le_const (μ:=volume) isCompact_Icc.measure_lt_top point).trans
  rw [Real.volume_real_Icc_of_le (by linarith)]
  calc
    _ ≤ (W*J*C*X^(1-ν)/X)*(2*X) := by gcongr; linarith
    _ = _ := by field_simp

def dualAt (α β : ℂ) (t : ℝ) := dualRatio (1/2+α+t*I) (1/2+β-t*I)

/-- Uniform bound for retaining the exact dual gamma factor in the dyadic
weight, throughout the logarithmic shift range. -/
theorem dual_block_bound {K : ℝ} (kp : 0<K) : ∃ J : ℝ, 0<J ∧ ∀ᶠ X : ℝ in atTop,
    ∀ {t : ℝ} {α β : ℂ}, t∈Icc (X/4) (2*X) → ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X → ‖dualAt α β t‖≤J := by
  let C := 100+|Real.eulerMascheroniConstant|+‖Complex.log (Real.pi:ℂ)‖
  have c0 : 0≤C := by dsimp [C]; positivity
  refine ⟨(Real.exp K*Real.exp C)^2,by positivity,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (16*K)),eventually_ge_atTop (32:ℝ)] with X lg big
  intro t α β ht ha hb
  let a : ℂ := 1/2+α
  let b : ℂ := 1/2+β
  let c := 1-a-b
  let T := t/3
  have lp : 0<Real.log X := by linarith [le_max_left 1 (16*K)]
  have xp : 0<X := by linarith
  have cut : K/Real.log X≤1/16 := (div_le_iff₀ lp).mpr (by linarith [le_max_right 1 (16*K)])
  have an := abs_le.mp ((abs_re_le_norm α).trans (ha.trans cut))
  have bn := abs_le.mp ((abs_re_le_norm β).trans (hb.trans cut))
  have ar : a.re=1/2+α.re := by simp [a]
  have br : b.re=1/2+β.re := by simp [b]
  have ah : ‖a‖≤1 := by dsimp only [a]; linarith [norm_add_le (1/2:ℂ) α,ha.trans cut,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  have bh : ‖b‖≤1 := by dsimp only [b]; linarith [norm_add_le (1/2:ℂ) β,hb.trans cut,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  obtain ⟨large,oa,ob⟩ := block_height big ht ah bh (by linarith [an.1]) (by linarith [an.2]) (by linarith [bn.1]) (by linarith [bn.2])
  have cr : c= -(α+β) := by dsimp only [c,a,b]; ring
  have cn : ‖c‖≤2*(K/Real.log X) := by rw [cr,norm_neg]; linarith [norm_add_le α β]
  have cu : ‖c‖≤1 := by linarith
  have ts : 2≤T := large
  have tx : T≤X := by dsimp only [T]; linarith [ht.2]
  have a' : a+c=1-b := by dsimp only [c]; ring
  have b' : b+c=1-a := by dsimp only [c]; ring
  have est := real_height_derivative (t:=t) (s:=c) large
    (by linarith [an.1] : 0<a.re) (by linarith [bn.1] : 0<b.re)
    (by rw [a']; simp; linarith [bn.2]) (by rw [b']; simp; linarith [an.2])
    oa.im_lo ob.im_lo (oa.norm_le large) (ob.norm_le large) (by linarith) 0
  simp only [iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero,div_one] at est
  have val : dualAt α β t=heightRatio a b c t := by
    unfold dualAt dualRatio heightRatio gammaRatio
    change gammaPair (1-(b-t*I)) (1-(a+t*I))/_=gammaPair (a+t*I+c) (b-t*I+c)/_
    rw [show a+t*I+c=1-(b-t*I) by dsimp only [c]; ring,show b-t*I+c=1-(a+t*I) by dsimp only [c]; ring]
  rw [val]; apply est.trans
  have tb : T^(c.re/2)≤Real.exp K := by
    rw [Real.rpow_def_of_pos (by linarith : 0<T)]; apply Real.exp_le_exp.mpr
    have lT : 0≤Real.log T := Real.log_nonneg (by linarith)
    have lX := Real.log_le_log (by linarith : 0<T) tx
    calc
      _ ≤ Real.log T*(K/Real.log X) := mul_le_mul_of_nonneg_left (by linarith [Complex.re_le_norm c]) lT
      _ ≤ Real.log X*(K/Real.log X) := mul_le_mul_of_nonneg_right lX (by positivity)
      _ = _ := by field_simp
  have eb : Real.exp (C*‖c‖)≤Real.exp C := Real.exp_le_exp.mpr (mul_le_of_le_one_right c0 cu)
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul tb eb (Real.exp_pos _).le (Real.exp_pos _).le) _

/-- The second diagonal has shifts (-β,-α) and its exact functional-equation
multiplier is inside the t integral. -/
theorem dual_log_diagonal_residue_power {θ K : ℝ} (hθ : 0<θ) (hθ' : θ<1/2) (kp : 0<K) (i j : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ (α β : ℂ) (w : ℝ → ℂ),
      ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X → 1/(K*Real.log X)≤‖α+β‖ →
      (∀ t ∈ Icc (X/4) (2*X), ‖w t‖≤1) →
      ‖logDiagonalRemainder θ X (-β) (-α) (fun t ↦ w t*dualAt α β t) i j‖≤C*X^(1-(1-2*θ)/64) := by
  obtain ⟨_,C,C0,bd⟩ := log_diagonal_residue_power hθ hθ' kp i j
  obtain ⟨J,J0,dual⟩ := dual_block_bound kp
  refine ⟨C*J,by positivity,?_⟩
  filter_upwards [bd,dual] with X bd dual
  intro α β w ha hb hq win
  apply bd _ _ _ J (by rwa [norm_neg]) (by rwa [norm_neg]) (by rwa [← neg_add,norm_neg,add_comm]) J0.le
  intro t ht
  exact (norm_mul ..).le.trans ((mul_le_of_le_one_left (norm_nonneg _) (win t ht)).trans (dual ht ha hb))

def mollifierSupport (M : ℝ) := Finset.Icc 1 ⌊M⌋₊

def cutCoeff (M : ℝ) (i h : ℕ) : ℂ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℂ) h * dirPower (1/2) h * logMonomial M i h

private def fiberTerm (a : ℂ) (h q : ℕ) : ℂ := if h∣q ∧ q≠0 then dirPower a (q/h) else 0

private theorem divisor_cut_sum {M : ℝ} (mp : 0<M) (i : ℕ) (a : ℂ) (q : ℕ) :
    mollifiedDivisor M i (1/2) a q = ∑ h ∈ mollifierSupport M, cutCoeff M i h * fiberTerm a h q := by
  let S := mollifierSupport M
  let f := fun h ↦ cutCoeff M i h*dirPower a (q/h)
  change (∑ p ∈ q.divisorsAntidiagonal, cutCoeff M i p.1*dirPower a p.2)=_
  rw [Nat.sum_divisorsAntidiagonal (fun h m ↦ cutCoeff M i h*dirPower a m)]
  change ∑ h ∈ q.divisors, f h=_
  have l : ∑ h ∈ q.divisors, f h= ∑ h ∈ q.divisors.filter (·∈S), f h := by
    apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro h hq nmem
    have hn : h∉S := fun e ↦ nmem (Finset.mem_filter.mpr ⟨hq,e⟩)
    have hh := Nat.pos_of_mem_divisors hq
    have hi : ¬(h:ℝ)≤M := by
      intro e; exact hn (Finset.mem_Icc.mpr ⟨hh,(Nat.le_floor_iff mp.le).mpr e⟩)
    simp [f,cutCoeff,logMonomial,hi]
  rw [l]
  have eq : q.divisors.filter (·∈S)=S.filter (·∈q.divisors) := by ext; simp [and_comm]
  rw [eq,Finset.sum_filter]
  apply Finset.sum_congr rfl; intro h _
  by_cases hq : h∣q ∧ q≠0
  · simp [fiberTerm,f,hq,Nat.mem_divisors]
  · simp [fiberTerm,hq,Nat.mem_divisors]

private def fiberEquiv (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    {q : ℕ // (h∣q ∧ q≠0) ∧ (k∣q ∧ q≠0)} ≃ {p : ℕ×ℕ // h*(p.1+1)=k*(p.2+1)} where
  toFun q := by
    let m := q.1/h
    let n := q.1/k
    have qp := Nat.pos_of_ne_zero q.2.1.2
    have m0 : 0 < m := Nat.div_pos (Nat.le_of_dvd qp q.2.1.1) hh
    have n0 : 0 < n := Nat.div_pos (Nat.le_of_dvd qp q.2.2.1) hk
    exact ⟨(m-1,n-1),by simp only [Nat.sub_add_cancel m0,Nat.sub_add_cancel n0];
                         exact (Nat.mul_div_cancel' q.2.1.1).trans (Nat.mul_div_cancel' q.2.2.1).symm⟩
  invFun p := ⟨h*(p.1.1+1),⟨dvd_mul_right _ _,(Nat.mul_pos hh (Nat.succ_pos _)).ne'⟩,
    ⟨p.2 ▸ dvd_mul_right _ _,(Nat.mul_pos hh (Nat.succ_pos _)).ne'⟩⟩
  left_inv := by
    intro q; apply Subtype.ext
    have qp := Nat.pos_of_ne_zero q.2.1.2
    have mp := Nat.div_pos (Nat.le_of_dvd qp q.2.1.1) hh
    change h*(q.1/h-1+1)=q.1
    rw [Nat.sub_add_cancel mp,Nat.mul_div_cancel' q.2.1.1]
  right_inv := by
    intro p; apply Subtype.ext
    change ((h*(p.1.1+1)/h-1),(h*(p.1.1+1)/k-1))=p.1
    rw [Nat.mul_div_cancel_left _ hh,p.2,Nat.mul_div_cancel_left _ hk]; simp

private theorem fiber_reindex (a b : ℂ) {h k : ℕ} (hh : 0<h) (hk : 0<k) :
    (∑' q : ℕ, fiberTerm a h q*fiberTerm b k q) =
      ∑' p : ℕ×ℕ, if h*(p.1+1)=k*(p.2+1) then dirCoeff a b (p.1+1) (p.2+1) else 0 := by
  classical
  let Q := {q : ℕ | (h∣q ∧ q≠0) ∧ (k∣q ∧ q≠0)}
  let P := {p : ℕ×ℕ | h*(p.1+1)=k*(p.2+1)}
  let f := fun q ↦ dirPower a (q/h)*dirPower b (q/k)
  let g := fun p : ℕ×ℕ ↦ dirCoeff a b (p.1+1) (p.2+1)
  have eq (q : ℕ) : fiberTerm a h q*fiberTerm b k q = Q.indicator f q := by
    by_cases hq : h∣q ∧ q≠0 <;> by_cases kq : k∣q ∧ q≠0 <;> simp [fiberTerm,Q,f,Set.indicator,hq,kq]
  simp_rw [eq]
  have eg (p : ℕ×ℕ) : (if h*(p.1+1)=k*(p.2+1) then dirCoeff a b (p.1+1) (p.2+1) else 0) = P.indicator g p := by
    by_cases e : h*(p.1+1)=k*(p.2+1) <;> simp [P,g,Set.indicator,e]
  simp_rw [eg]
  rw [← tsum_subtype,← tsum_subtype]
  let e : Q ≃ P := fiberEquiv h k hh hk
  apply Eq.trans _ (e.tsum_eq (fun p ↦ g p.val))
  apply tsum_congr; intro q
  have qp := Nat.pos_of_ne_zero q.2.1.2
  have mp := Nat.div_pos (Nat.le_of_dvd qp q.2.1.1) hh
  have np := Nat.div_pos (Nat.le_of_dvd qp q.2.2.1) hk
  change dirPower a (q.1/h)*dirPower b (q.1/k)=dirCoeff a b (q.1/h-1+1) (q.1/k-1+1)
  simp only [Nat.sub_add_cancel mp,Nat.sub_add_cancel np,dirPower_apply _ mp.ne',dirPower_apply _ np.ne',
    dirCoeff,Complex.cpow_neg,one_div]

private theorem fiber_bound (a : ℂ) (h q : ℕ) (hp : 0<h) :
    ‖fiberTerm a h q‖≤(h:ℝ)^a.re*(q:ℝ)^(-a.re) := by
  by_cases e : h∣q ∧ q≠0
  · have qp := Nat.pos_of_ne_zero e.2
    have np := Nat.div_pos (Nat.le_of_dvd qp e.1) hp
    rw [fiberTerm,ite_eq_left e,dirPower_norm _ np]
    have rq : (q:ℝ)=(h:ℝ)*(q/h:ℕ) := by exact_mod_cast (Nat.mul_div_cancel' e.1).symm
    conv_rhs => rhs; lhs; rw [rq]
    rw [Real.mul_rpow (by positivity) (by positivity),← mul_assoc,← Real.rpow_add (by exact_mod_cast hp : 0<(h:ℝ))]
    simp
  · rw [fiberTerm,ite_eq_right e,norm_zero]; positivity

/-- Reindex the two Möbius-weighted finite sums of the twisted diagonal by
their common product q. All four indices are positive; M may be nonintegral. -/
theorem log_cut_regroup {M : ℝ} (mp : 0<M) (i j : ℕ) {a b : ℂ} (ab : 1<a.re+b.re) :
    (∑' q : ℕ, mollifiedDivisor M j (1/2) a q*mollifiedDivisor M i (1/2) b q) =
    ∑ h ∈ mollifierSupport M, ∑ k ∈ mollifierSupport M, cutCoeff M j h*cutCoeff M i k*
      (∑' p : ℕ×ℕ, if h*(p.1+1)=k*(p.2+1) then dirCoeff a b (p.1+1) (p.2+1) else 0) := by
  let S := mollifierSupport M
  let F := fun h k q ↦ cutCoeff M j h*cutCoeff M i k*(fiberTerm a h q*fiberTerm b k q)
  have form (q : ℕ) : mollifiedDivisor M j (1/2) a q*mollifiedDivisor M i (1/2) b q =
      ∑ h ∈ S, ∑ k ∈ S, F h k q := by
    rw [divisor_cut_sum mp,divisor_cut_sum mp,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro h _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; dsimp only [F]; ring
  have hsum {h k : ℕ} (hp : 0<h) (kp : 0<k) : Summable (F h k) := by
    apply Summable.mul_left
    let C := (h:ℝ)^a.re*(k:ℝ)^b.re
    have major := (Real.summable_nat_rpow.mpr (show -a.re+-b.re< -1 by linarith)).mul_left C
    apply major.of_norm_bounded; intro q
    rw [norm_mul]
    apply (mul_le_mul (fiber_bound a h q hp) (fiber_bound b k q kp) (norm_nonneg _) (by positivity)).trans
    rcases q.eq_zero_or_pos with rfl|qp
    · simp [Real.zero_rpow (by linarith : -a.re+-b.re≠0)]
      by_cases za : a.re=0
      · have zb : b.re≠0 := by linarith
        simp [za,Real.zero_rpow (neg_ne_zero.mpr zb)]
      · simp [Real.zero_rpow (neg_ne_zero.mpr za)]
    · rw [Real.rpow_add (by exact_mod_cast qp : 0<(q:ℝ))]; dsimp only [C]; exact le_of_eq (by ring)
  simp_rw [form]
  have hp {h : ℕ} (mem : h∈S) : 0<h := (Finset.mem_Icc.mp mem).1
  rw [Summable.tsum_finsetSum (fun h mem ↦ summable_sum (fun k mk ↦ hsum (hp mem) (hp mk)))]
  apply Finset.sum_congr rfl; intro h hm
  rw [Summable.tsum_finsetSum (fun k mk ↦ hsum (hp hm) (hp mk))]
  apply Finset.sum_congr rfl; intro k km
  dsimp only [F]; rw [tsum_mul_left,fiber_reindex a b (hp hm) (hp km)]

private def shiftedFiber (a b : ℂ) (h k : ℕ) (r : ℝ) := ∑' p : ℕ×ℕ,
  if h*(p.1+1)=k*(p.2+1) then dirCoeff (a+vertical 2 r) (b+vertical 2 r) (p.1+1) (p.2+1) else 0

private theorem fiber_mellin {a b : ℂ} (ap : 0<a.re) (bp : 0<b.re) (qp : 0<‖a+b-1‖) (q1 : ‖a+b-1‖≤1)
    (h k : ℕ) (t : ℝ) :
    let L := fun r ↦ 1/(2*(Real.pi:ℂ))*mellinKernel (a+t*I) (b-t*I) 2 r
    Integrable (fun r ↦ L r*shiftedFiber a b h k r) ∧
    diagonalFiber a b h k t=∫ r, L r*shiftedFiber a b h k r := by
  intro L
  let F := fun (p : ℕ×ℕ) r ↦ if h*(p.1+1)=k*(p.2+1) then
    dirCoeff (a+vertical 2 r) (b+vertical 2 r) (p.1+1) (p.2+1) else 0
  let major := fun (z : ℂ) (n : ℕ) ↦ ((n:ℝ)+1)^(-(z.re+2))
  have summ {z : ℂ} (z0 : 0<z.re) : Summable (major z) := by
    have H := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (show -(z.re+2)< -1 by linarith))
    simpa [major] using H
  let B := fun p : ℕ×ℕ ↦ major a p.1*major b p.2
  have sb : Summable B := (summ ap).mul_of_nonneg (summ bp) (fun n ↦ by dsimp [major]; positivity)
    (fun n ↦ by dsimp [major]; positivity)
  have n0 (n : ℕ) : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have fc (p : ℕ×ℕ) : Continuous (F p) := by
    dsimp only [F]; split_ifs
    · unfold dirCoeff vertical
      fun_prop (disch := first | left; apply n0 | apply n0)
    · exact continuous_const
  have bd (p : ℕ×ℕ) (r) : ‖F p r‖≤B p := by
    dsimp only [F]; split_ifs
    · unfold dirCoeff
      simp only [norm_mul,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0<((p.1+1:ℕ):ℝ)),
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0<((p.2+1:ℕ):ℝ)),neg_re]
      simp [B,major,vertical]
    · rw [norm_zero]; dsimp only [B,major]; positivity
  have qt : a+t*I+(b-t*I)-1=a+b-1 := by ring
  have li : Integrable L := (mellin_two_integrable (by simpa using ap) (by simpa using bp) (by rwa [qt]) (by rwa [qt])).const_mul _
  have H := sum_kernel li sb (fun p ↦ (fc p).stronglyMeasurable) bd
  have vc : Continuous (shiftedFiber a b h k) := continuous_tsum fc sb bd
  have sup (r) : ‖shiftedFiber a b h k r‖≤∑' p, B p := by
    have abs := sb.of_nonneg_of_le (fun p ↦ norm_nonneg (F p r)) (fun p ↦ bd p r)
    exact (norm_tsum_le_tsum_norm abs).trans (abs.tsum_le_tsum (fun p ↦ bd p r) sb)
  refine ⟨(li.norm.mul_const _).mono' (li.aestronglyMeasurable.mul vc.aestronglyMeasurable)
    (ae_of_all _ fun r ↦ (norm_mul ..).le.trans (mul_le_mul_of_nonneg_left (sup r) (norm_nonneg _))),?_⟩
  apply Eq.trans _ H.tsum_eq
  apply tsum_congr; intro p
  dsimp only [F]
  split_ifs with hh
  · let m := p.1+1
    let n := p.2+1
    let x := (m:ℝ)*n
    have x1 : 1≤x := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos p.1) (by exact_mod_cast Nat.succ_pos p.2)
    change dirCoeff a b m n*weight (a+t*I) (b-t*I) x = _
    rw [weight_one,weight_move_right (d:=2) _ _ x1 (by norm_num) (by simp; linarith) (by simp; linarith)]
    unfold weightOn
    rw [← mul_assoc,← integral_const_mul]
    apply integral_congr_ae; filter_upwards with r
    let s := vertical 2 r
    have term (z : ℂ) (l : ℕ) (hn : 0<l) : (l:ℂ)^(-(z+s))=(l:ℂ)^(-z)*(l:ℂ)^(-s) := by
      rw [neg_add,Complex.cpow_add _ _ (by exact_mod_cast hn.ne')]
    have xx : (x:ℂ)^(-s)=(m:ℂ)^(-s)*(n:ℂ)^(-s) := by
      simpa only [x,Complex.ofReal_mul,Complex.ofReal_natCast] using Complex.mul_cpow_ofReal_nonneg (m.cast_nonneg (α:=ℝ)) (n.cast_nonneg (α:=ℝ)) (-s)
    change _*((smoothing _ s/s*gammaRatio _ _ (s+0))*(x:ℂ)^(-s))=(_*mellinKernel _ _ 2 r)*dirCoeff (a+s) (b+s) m n
    rw [xx,add_zero]; unfold dirCoeff mellinKernel; change _=(_*(smoothing _ s/s*gammaRatio _ _ s))*_
    rw [term a m (Nat.succ_pos _),term b n (Nat.succ_pos _)]; ring
  · simp

theorem log_diagonal_fibers {M : ℝ} (mp : 0<M) (i j : ℕ) {a b : ℂ} (ap : 0<a.re) (bp : 0<b.re)
    (qp : 0<‖a+b-1‖) (q1 : ‖a+b-1‖≤1) (t : ℝ) :
    logDiagonal M a b t i j=∑ h ∈ mollifierSupport M, ∑ k ∈ mollifierSupport M,
      cutCoeff M j h*cutCoeff M i k*diagonalFiber a b h k t := by
  let S := mollifierSupport M
  let L := fun r ↦ (1/(2*(Real.pi:ℂ)))*mellinKernel (a+t*I) (b-t*I) 2 r
  let F := fun h k r ↦ (cutCoeff M j h*cutCoeff M i k)*(L r*shiftedFiber a b h k r)
  have reg (h k : ℕ) : Integrable (F h k) := (fiber_mellin ap bp qp q1 h k t).1.const_mul _
  have expand (r : ℝ) : L r*(∑' q : ℕ, mollifiedDivisor M j (1/2) (a+vertical 2 r) q*
      mollifiedDivisor M i (1/2) (b+vertical 2 r) q)=∑ h ∈ S, ∑ k ∈ S, F h k r := by
    rw [log_cut_regroup mp i j (by simp [vertical]; linarith)]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro h _; apply Finset.sum_congr rfl; intro k _
    dsimp only [F,shiftedFiber]; ring
  unfold logDiagonal
  rw [← integral_const_mul]
  simp_rw [← mul_assoc (1/(2*(Real.pi:ℂ)))]
  change (∫ r, L r*(∑' q : ℕ, mollifiedDivisor M j (1/2) (a+vertical 2 r) q*mollifiedDivisor M i (1/2) (b+vertical 2 r) q))=_
  simp_rw [expand]
  rw [integral_finsetSum S (fun h _ ↦ integrable_finsetSum S fun k _ ↦ reg h k)]
  apply Finset.sum_congr rfl; intro h _
  rw [integral_finsetSum S (fun k _ ↦ reg h k)]
  apply Finset.sum_congr rfl; intro k _
  dsimp only [F]; rw [integral_const_mul,(fiber_mellin ap bp qp q1 h k t).2]

/-- This identifies the finite mollifier sum of the diagonals in Lemma 5
with the logarithmically cut object whose residue is estimated above. -/
theorem finite_diagonal_integral (dual : Bool) {M T W : ℝ} (mp : 0<M) (i j : ℕ) {w : ℝ → ℂ} {k₀ : ℕ}
    (big : 32≤T) (win : Window T W k₀ w) (W0 : 0≤W) {a b : ℂ} (base : BaseShifts a b (1-a-b))
    (qp : 0<‖a+b-1‖) :
    (∑ h ∈ mollifierSupport M, ∑ k ∈ mollifierSupport M, cutCoeff M j h*cutCoeff M i k*
      diagonalPart dual a b h k w) =
    ∫ t, w t*(if dual then dualRatio (a+t*I) (b-t*I)*logDiagonal M (1-b) (1-a) t i j
      else logDiagonal M a b t i j) := by
  let S := mollifierSupport M
  let u := if dual then 1-b else a
  let v := if dual then 1-a else b
  let D := fun (t : ℝ) ↦ if dual then dualRatio (a+t*I) (b-t*I) else 1
  let c := fun h k ↦ cutCoeff M j h*cutCoeff M i k
  let F := fun h k (t : ℝ) ↦ w t*(D t*diagonalFiber u v h k t)
  have q1 : ‖a+b-1‖≤1 := by rw [show a+b-1= -(1-a-b) by ring,norm_neg]; linarith [base.nc]
  have rp : ‖u+v-1‖=‖a+b-1‖ := by
    cases dual <;> dsimp [u,v]
    rw [show 1-b+(1-a)-1= -(a+b-1) by ring,norm_neg]
  have uv : 0<u.re ∧ 0<v.re := by
    cases dual <;> simp [u,v] <;> constructor <;> linarith [base.al,base.ah,base.bl,base.bh]
  have data (h k : ℕ) : Integrable (F h k) ∧ (∫ t, F h k t)=diagonalPart dual a b h k w := by
    have e := diagonal_fiber_exchange (h:=h) (k:=k) dual big win W0 base qp
    cases dual <;> simpa [F,u,v,D] using e
  have point (t : ℝ) :
      w t*(if dual then dualRatio (a+t*I) (b-t*I)*logDiagonal M (1-b) (1-a) t i j else logDiagonal M a b t i j) =
      ∑ h ∈ S, ∑ k ∈ S, c h k*F h k t := by
    have v0 : (if dual then dualRatio (a+t*I) (b-t*I)*logDiagonal M (1-b) (1-a) t i j else logDiagonal M a b t i j) =
        D t*logDiagonal M u v t i j := by cases dual <;> simp [D,u,v]
    rw [v0,log_diagonal_fibers mp i j uv.1 uv.2 (by rwa [rp]) (by rwa [rp])]
    simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _; apply Finset.sum_congr rfl; intro k _
    dsimp only [c,F]; ring
  have ints (h k : ℕ) := (data h k).1.const_mul (c h k)
  simp_rw [point]
  rw [integral_finsetSum S (fun h _ ↦ integrable_finsetSum S fun k _ ↦ ints h k)]
  apply Finset.sum_congr rfl; intro h _
  rw [integral_finsetSum S (fun k _ ↦ ints h k)]
  apply Finset.sum_congr rfl; intro k _
  rw [integral_const_mul,(data h k).2]
end Levinson.Young
