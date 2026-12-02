import ProductAFE
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
noncomputable section
open Complex Real MeasureTheory Set Filter FourierTransform
open scoped Topology ContDiff
namespace Levinson.Young

def twist (freq : ℝ) (f : ℝ → ℂ) := ∫ t : ℝ, Complex.exp (-(freq*t:ℝ)*I)*f t

theorem twist_ibp (j : ℕ) {f : ℝ → ℂ} (reg : ContDiff ℝ j f)
    (ints : ∀ i ≤ j, Integrable (iteratedDeriv i f)) (freq : ℝ) :
    |freq|^j * ‖twist freq f‖ ≤ ∫ t : ℝ, ‖iteratedDeriv j f t‖ := by
  let ν := freq/(2*Real.pi)
  have tr : twist freq f = 𝓕 f ν := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with t
    simp only [smul_eq_mul,RCLike.inner_apply', conj_trivial]
    congr 2
    push_cast
    dsimp only [ν]
    push_cast
    field_simp
  have H := Real.fourier_iteratedDeriv (N := j) reg (fun i hi ↦ ints i (by exact_mod_cast hi)) (n := j) le_rfl
  have norm := Real.norm_fourier_le_integral_norm (iteratedDeriv j f) ν
  rw [H] at norm
  rw [tr]
  simp only [norm_smul,norm_pow,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,Complex.norm_ofNat] at norm
  have co : (2:ℝ)*Real.pi*|ν|=|freq| := by dsimp [ν]; rw [abs_div,abs_of_pos (by positivity : 0<2*Real.pi)]; field_simp
  simpa only [co] using norm

private theorem log_gap_lt {a b : ℕ} (ha : 0<a) (hlt : a<b) :
    1/(2*(a:ℝ)) ≤ Real.log ((b:ℝ)/a) := by
  have pos : 0 < (a:ℝ) := by exact_mod_cast ha
  have hab : (a:ℝ)+1 ≤ b := by exact_mod_cast hlt
  have inc := Real.log_le_log (div_pos (by linarith : 0<(a:ℝ)+1) pos) (div_le_div_of_nonneg_right hab pos.le)
  apply le_trans _ inc
  have z := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith : 0<(a:ℝ)+1) pos)
  apply le_trans _ z
  rw [inv_div]
  field_simp
  linarith [show (1:ℝ) ≤ a by exact_mod_cast ha]

theorem phase_gap {a b : ℕ} (ha : 0<a) (hb : 0<b) (hne : a≠b) :
    1 ≤ 2*Real.sqrt ((a:ℝ)*b)*|Real.log ((a:ℝ)/b)| := by
  have direction {u v : ℕ} (hu : 0<u) (h : u<v) :
      1 ≤ 2*Real.sqrt ((u:ℝ)*v)*|Real.log ((v:ℝ)/u)| := by
    have up : 0<(u:ℝ) := by exact_mod_cast hu
    have uv : (u:ℝ) ≤ v := by exact_mod_cast h.le
    have small : (u:ℝ) ≤ Real.sqrt ((u:ℝ)*v) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left uv up.le]
    have l := log_gap_lt hu h
    have H := (div_le_iff₀ (by positivity : 0<2*(u:ℝ))).mp l
    have absL := le_abs_self (Real.log ((v:ℝ)/u))
    nlinarith [mul_le_mul_of_nonneg_left absL up.le,
      mul_le_mul_of_nonneg_right small (abs_nonneg (Real.log ((v:ℝ)/u)))]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [← inv_div (b:ℝ) (a:ℝ),Real.log_inv,abs_neg]
    exact direction ha h
  · simpa only [mul_comm (b:ℝ) (a:ℝ)] using direction hb h

/-- An even number of integrations by parts trades the frequency gap for
(hk mn)^r. A Mellin decay exponent r+3 absorbs (mn)^r before summation. -/
theorem twisted_term_bound {h k m n : ℕ} (hh : 0<h) (hk : 0<k) (hm : 0 < m) (hn : 0 < n)
    (off : h*m≠k*n) (r : ℕ) {T D B : ℝ} (hT : 0<T) (hD : 0<D) (_hB : 0≤B)
    {f : ℝ → ℂ} (reg : ContDiff ℝ (2*r) f) (ints : ∀ i ≤ 2*r, Integrable (iteratedDeriv i f))
    (bound : (∫ t : ℝ, ‖iteratedDeriv (2*r) f t‖) ≤ B*T/D^(2*r)*(T/((m:ℝ)*n))^(r+3)) :
    ‖twist (Real.log (((h*m:ℕ):ℝ)/(k*n:ℕ))) f‖ ≤
      B*T^(r+4)*(4*(h:ℝ)*k)^r/D^(2*r)/((m:ℝ)*n)^3 := by
  let freq := Real.log (((h*m:ℕ):ℝ)/(k*n:ℕ))
  let q := ((h*m:ℕ):ℝ)*(k*n:ℕ)
  have pos : 0 < q := by dsimp only [q]; positivity
  have gap : 1 ≤ 2*Real.sqrt q*|freq| := phase_gap (Nat.mul_pos hh hm) (Nat.mul_pos hk hn) off
  have ib := (twist_ibp (2*r) reg ints freq).trans bound
  have grow := pow_le_pow_left₀ zero_le_one gap (2*r)
  rw [one_pow,mul_pow] at grow
  have factor : (2*Real.sqrt q)^(2*r)=(4*q)^r := by
    rw [pow_mul,mul_pow,Real.sq_sqrt pos.le]; norm_num
  rw [factor] at grow
  calc
    _ ≤ ((4*q)^r*|freq|^(2*r))*‖twist freq f‖ := le_mul_of_one_le_left (norm_nonneg _) grow
    _ ≤ (4*q)^r*(B*T/D^(2*r)*(T/((m:ℝ)*n))^(r+3)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ib (by positivity)
    _ = _ := by
      dsimp only [q]; push_cast
      rw [pow_add T r 4,pow_add _ r 3]
      simp only [div_pow,mul_pow]
      field_simp

private def invSquare (n : ℕ) : ℝ := (1/((n:ℝ)+1))^2
private theorem invSquare_summable : Summable invSquare := by
  have H := (summable_one_div_nat_pow.mpr (by decide : 1<2))
  change Summable (fun n : ℕ ↦ (1/((n:ℝ)+1))^2)
  simpa [div_pow] using (summable_nat_add_iff 1).mpr H

/-- Absolute sum over all off-diagonal pairs. The coefficient envelope mn
also covers complex shifts with real parts in a fixed neighborhood of zero. -/
theorem offDiagonal_sum {h k : ℕ} (hh : 0<h) (hk : 0<k) (r : ℕ) {T D B : ℝ}
    (hT : 0<T) (hD : 0<D) (hB : 0≤B) (f : ℕ → ℕ → ℝ → ℂ) (c : ℕ → ℕ → ℂ)
    (coeff : ∀ m n, 0 < m → 0 < n → ‖c m n‖ ≤ (m:ℝ)*n)
    (reg : ∀ m n, ContDiff ℝ (2*r) (f m n))
    (ints : ∀ m n i, i ≤ 2*r → Integrable (iteratedDeriv i (f m n)))
    (bound : ∀ m n : ℕ, 0 < m → 0 < n →
      (∫ t : ℝ, ‖iteratedDeriv (2*r) (f m n) t‖) ≤ B*T/D^(2*r)*(T/((m:ℝ)*n))^(r+3)) :
    let term := fun p : ℕ×ℕ ↦
      let m := p.1+1
      let n := p.2+1
      if h*m=k*n then (0:ℂ) else c m n*twist (Real.log (((h*m:ℕ):ℝ)/(k*n:ℕ))) (f m n)
    Summable (fun p ↦ ‖term p‖) ∧
      ‖∑' p, term p‖ ≤ (∑' n, invSquare n)^2 * (B*T^(r+4)*(4*(h:ℝ)*k)^r/D^(2*r)) := by
  let C := B*T^(r+4)*(4*(h:ℝ)*k)^r/D^(2*r)
  have C₀ : 0 ≤ C := by dsimp only [C]; positivity
  have H := invSquare_summable.mul_of_nonneg invSquare_summable
    (fun n ↦ sq_nonneg _) (fun n ↦ sq_nonneg _)
  intro term
  have maj (p : ℕ×ℕ) : ‖term p‖ ≤ C*(invSquare p.1 * invSquare p.2) := by
    dsimp only [term]
    split_ifs with eq
    · rw [norm_zero]; dsimp only [invSquare]; positivity
    · let m := p.1+1
      let n := p.2+1
      have mp : 0 < m := Nat.succ_pos _
      have np : 0 < n := Nat.succ_pos _
      have H := twisted_term_bound hh hk mp np eq r hT hD hB (reg m n) (ints m n) (bound m n mp np)
      rw [norm_mul]
      apply (mul_le_mul (coeff m n mp np) H (norm_nonneg _) (by positivity)).trans_eq
      change (m:ℝ)*n*(C/((m:ℝ)*n)^3) = _
      dsimp only [m,n,invSquare]
      push_cast
      field_simp
  have sum := (H.mul_left C).of_nonneg_of_le (fun p ↦ norm_nonneg (term p)) maj
  refine ⟨sum,(norm_tsum_le_tsum_norm sum).trans ((sum.tsum_le_tsum maj (H.mul_left C)).trans_eq ?_)⟩
  rw [tsum_mul_left,← invSquare_summable.tsum_mul_tsum invSquare_summable H,pow_two,mul_comm]

/-- Uniform in h,k with hk ≤ T^(2θ). Any fixed logarithmic loss on top of
the derivatives at scale Δ = T/log T is absorbed in choosing the IBP order. -/
theorem offDiagonal_power {θ : ℝ} (hθ : θ<1/2) (A : ℝ) (L : ℕ) :
    ∃ r : ℕ, ∀ᶠ T : ℝ in atTop, ∀ h k : ℕ, (h:ℝ)*k≤T^(2*θ) →
      (Real.log T)^L*T^(r+4)*(4*(h:ℝ)*k)^r/(T/Real.log T)^(2*r) ≤
        (4:ℝ)^r*T^(-A) := by
  have pos : 0<1-2*θ := by linarith
  obtain ⟨r,hr⟩ := exists_nat_gt ((A+5)/(1-2*θ))
  have expGap := (div_lt_iff₀ pos).mp hr
  refine ⟨r,?_⟩
  have tiny := (isLittleO_log_rpow_rpow_atTop (s:=1) ((L+2*r:ℕ):ℝ) zero_lt_one).bound zero_lt_one
  filter_upwards [tiny,eventually_gt_atTop (1:ℝ)] with T tiny hT
  intro h k hk
  have t := zero_lt_one.trans hT
  have lg := Real.log_pos hT
  have logs : (Real.log T)^(L+2*r)≤T := by
    simpa only [Real.rpow_natCast,Real.rpow_one,one_mul,Real.norm_of_nonneg t.le,
      Real.norm_of_nonneg (pow_nonneg lg.le _)] using tiny
  have ep : (r:ℝ)+4+(2*θ)*r-(2*r)+1 ≤ -A := by linarith
  calc
    _ ≤ (Real.log T)^L*T^(r+4)*(4*T^(2*θ))^r/(T/Real.log T)^(2*r) := by
      rw [mul_assoc 4]
      gcongr
    _ = 4^r*((Real.log T)^(L+2*r)*T^((r:ℝ)+4+(2*θ)*r-(2*r))) := by
      rw [Real.rpow_sub t,Real.rpow_add t,Real.rpow_add t,Real.rpow_mul_natCast t.le]
      simp only [Real.rpow_natCast,show (4:ℝ)=(4:ℕ) by norm_num,
        ← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_mul,Real.rpow_natCast]
      rw [div_pow,mul_pow,pow_add,pow_add]
      field_simp
    _ ≤ 4^r*(T*T^((r:ℝ)+4+(2*θ)*r-(2*r))) := by gcongr
    _ = 4^r*T^((r:ℝ)+4+(2*θ)*r-(2*r)+1) := by rw [Real.rpow_add t,Real.rpow_one]; ring
    _ ≤ _ := by gcongr; exact hT.le

/-- Smooth dyadic cutoff with the derivative scale Δ=T/log T. -/
structure Window (T W : ℝ) (j : ℕ) (w : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ w
  supported : Function.support w ⊆ Icc (T/4) (2*T)
  jets : ∀ i≤j, ∀ t, ‖iteratedDeriv i w t‖ ≤ W/(T/Real.log T)^i

theorem block_height {T t : ℝ} (large : 32≤T) (ht : t∈Icc (T/4) (2*T))
    {a b : ℂ} (an : ‖a‖≤1) (bn : ‖b‖≤1) (al : 1/4≤a.re) (ah : a.re≤3/4)
    (bl : 1/4≤b.re) (bh : b.re≤3/4) :
    2≤t/3 ∧ OnBlock (t/3) (a+t*I) ∧ OnBlock (t/3) (b-t*I) := by
  have aI := abs_le.mp ((abs_im_le_norm a).trans an)
  have bI := abs_le.mp ((abs_im_le_norm b).trans bn)
  have t8 : 8≤t := by linarith [ht.1]
  refine ⟨by linarith,⟨by simpa using al,by simpa using ah,?_,?_⟩,
    ⟨by simpa using bl,by simpa using bh,?_,?_⟩⟩
  all_goals simp only [add_im,sub_im,mul_I_im,ofReal_re]
  · linarith [le_abs_self (a.im+t),aI.1]
  · rw [abs_le]; constructor <;> linarith [aI.1,aI.2]
  · linarith [neg_le_abs (b.im-t),bI.2]
  · rw [abs_le]; constructor <;> linarith [bI.1,bI.2]

private theorem compact_jet {f : ℝ → ℂ} {S : Set ℝ} (hs : IsClosed S)
    (supp : Function.support f ⊆ S) (j : ℕ) : tsupport (iteratedDeriv j f) ⊆ S := by
  induction j with
  | zero => exact closure_minimal supp hs
  | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

private theorem real_height_smooth {a b s : ℂ} (a₀ : 0<a.re) (b₀ : 0<b.re)
    (as₀ : 0<(a+s).re) (bs₀ : 0<(b+s).re) :
    ContDiff ℝ ∞ (fun y : ℝ ↦ heightRatio a b s y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have reg := (height_regular (t:=t) a₀ b₀ as₀ bs₀).contDiffAt (n:=∞)
  exact (reg.restrict_scalars ℝ).comp t Complex.ofRealCLM.contDiff.contDiffAt

/-- Integral derivative budget for the actual gamma amplitude, at each
central Mellin ordinate. The cutoff and both shifted gamma factors are
differentiated by Leibniz and Cauchy, including the dual shift. -/
theorem central_jet {T W : ℝ} {j : ℕ} {w : ℝ → ℂ} (win : Window T W j w)
    (large : 32≤T) (lg : 1≤Real.log T) (W₀ : 0≤W) {a b z : ℂ} (an : ‖a‖≤1) (bn : ‖b‖≤1)
    (al : 1/4≤a.re) (ah : a.re≤3/4) (bl : 1/4≤b.re) (bh : b.re≤3/4)
    (zr : 0≤z.re) (zn : ‖z‖≤T/24) :
    let f := fun t : ℝ ↦ w t*heightRatio a b z t
    let C := 100+|Real.eulerMascheroniConstant|+‖Complex.log (Real.pi:ℂ)‖
    let B := ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)*(j-i).factorial*24^(j-i)
    ContDiff ℝ j f ∧ (∀ i≤j, Integrable (iteratedDeriv i f)) ∧
      (∫ t : ℝ, ‖iteratedDeriv j f t‖) ≤ (2*T)*W*B*T^z.re*Real.exp (2*C*‖z‖)/(T/Real.log T)^j := by
  intro f C B
  let S := Icc (T/4) (2*T)
  let D := T/Real.log T
  have T0 : 0<T := by linarith
  have log0 : 0<Real.log T := by linarith
  have D0 : 0<D := div_pos T0 log0
  have Dle : D≤T := div_le_self T0.le lg
  have as₀ : 0<(a+z).re := by simp only [add_re]; linarith
  have bs₀ : 0<(b+z).re := by simp only [add_re]; linarith
  have smooth := real_height_smooth (by linarith : 0<a.re) (by linarith : 0<b.re) as₀ bs₀
  have sf : ContDiff ℝ ∞ f := win.smooth.mul smooth
  have su : Function.support f ⊆ S := by
    intro t ht
    apply win.supported
    exact left_ne_zero_of_mul (by simpa only [Function.mem_support,f] using ht)
  have ints (i : ℕ) : Integrable (iteratedDeriv i f) :=
    (sf.continuous_iteratedDeriv i (by simp)).integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset isClosed_closure (compact_jet isClosed_Icc su i))
  refine ⟨sf.of_le (by simp),fun i _ ↦ ints i,?_⟩
  let V := T^z.re*Real.exp (2*C*‖z‖)
  have V0 : 0≤V := by dsimp [V]; positivity
  have B0 : 0≤B := by dsimp [B]; positivity
  have point (t : ℝ) (ht : t∈S) : ‖iteratedDeriv j f t‖ ≤ W*B*V/D^j := by
    obtain ⟨th,ab,bb⟩ := block_height large ht an bn al ah bl bh
    have hb (k : ℕ) : ‖iteratedDeriv k (fun t : ℝ ↦ heightRatio a b z t) t‖ ≤
        (k.factorial:ℝ)*24^k*V/D^k := by
      have tr := real_height_derivative th (by linarith : 0<a.re) (by linarith : 0<b.re) as₀ bs₀
        ab.im_lo bb.im_lo (ab.norm_le th) (bb.norm_le th) (by linarith [ht.1] : ‖z‖≤t/3/2) k
      rw [mul_pow,← Real.rpow_mul_natCast (by linarith : 0≤t/3),← Real.exp_nat_mul] at tr
      norm_num only [Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at tr
      apply tr.trans
      have inc := Real.rpow_le_rpow (by linarith : 0≤t/3) (by linarith [ht.2] : t/3≤T) zr
      have sc : D/24≤t/3/2 := by linarith [ht.1]
      calc
        _ ≤ k.factorial*V/(D/24)^k := by
          apply div_le_div₀ (by positivity) _ (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) sc _)
          dsimp only [V,C]
          rw [mul_assoc (2:ℝ)]; gcongr
        _ = _ := by rw [div_pow,div_div_eq_mul_div]; ring
    rw [show f=(fun t ↦ w t*heightRatio a b z t) by rfl,iteratedDeriv_fun_mul
      (win.smooth.of_le (m:=j) (by simp)).contDiffAt (smooth.of_le (m:=j) (by simp)).contDiffAt]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ i ∈ Finset.range (j+1), W*((j.choose i:ℝ)*(j-i).factorial*24^(j-i))*V/D^j := by
        apply Finset.sum_le_sum
        intro i hi
        have ij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [norm_mul,norm_mul,Complex.norm_natCast]
        apply (mul_le_mul (mul_le_mul_of_nonneg_left (win.jets i ij t) (by positivity)) (hb (j-i)) (norm_nonneg _) (by positivity)).trans_eq
        change (_*(W/D^i))*(_*24^(j-i)*V/D^(j-i))=_
        rw [show D^j=D^i*D^(j-i) by rw [← pow_add,Nat.add_sub_of_le ij]]
        ring
      _ = _ := by rw [← Finset.sum_div,← Finset.sum_mul,← Finset.mul_sum]
  have out (t : ℝ) (h : t∉S) : ‖iteratedDeriv j f t‖=0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ h (compact_jet isClosed_Icc su j ht)),norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero out]
  have H := norm_setIntegral_le_of_norm_le_const (f:=fun t ↦ ‖iteratedDeriv j f t‖)
    (s:=S) (C:=W*B*V/D^j) (μ:=volume) isCompact_Icc.measure_lt_top (fun t ht ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using point t ht)
  dsimp only [S] at H
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),Real.volume_real_Icc_of_le (by linarith : T/4≤2*T)] at H
  apply H.trans
  dsimp only [V,D]
  calc
    _ ≤ W*B*(T^z.re*Real.exp (2*C*‖z‖))/(T/Real.log T)^j*(2*T) := by gcongr; linarith
    _ = _ := by ring

private def shape (q : ℂ) (d x y : ℝ) :=
  smoothing q (vertical d y)/vertical d y * (x:ℂ)^(-vertical d y)

private theorem shape_bound {d : ℝ} (d1 : 1≤d) :
    ∃ E : ℝ, 0<E ∧ ∀ {q : ℂ} {x y : ℝ}, 0<‖q‖ → ‖q‖≤1 → 1≤x →
    ‖shape q d x y‖ ≤ E/‖q‖^2*x^(-d)*Real.exp (-(3/4)*y^2) := by
  let P := 1+4*(d+1)^2
  refine ⟨P*Real.exp (d^2+4),by dsimp [P]; positivity,?_⟩
  intro q x y q0 q1 x1
  let Y := |y|
  let s := vertical d y
  have yp : 0≤Y := abs_nonneg _
  have sr : s.re=d := by simp [s,vertical]
  have si : s.im=y := by simp [s,vertical]
  have ns : ‖s‖≤(d+1)*(1+Y) := by
    have n := norm_le_abs_re_add_abs_im s
    rw [sr,si,abs_of_nonneg (by linarith : 0≤d)] at n
    nlinarith [mul_nonneg (by linarith : 0≤d) yp]
  have den : 1≤‖s‖ := d1.trans (sr ▸ Complex.re_le_norm s)
  have poly : 1+4*‖s‖^2/‖q‖^2 ≤ P*(1+Y)^2/‖q‖^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos q0),add_mul,div_mul_cancel₀ _ (pow_ne_zero _ q0.ne')]
    have mp := pow_le_pow_left₀ (norm_nonneg s) ns 2
    rw [mul_pow] at mp
    dsimp only [P]; rw [add_mul]
    nlinarith [pow_le_pow_left₀ q0.le q1 2,sq_nonneg Y]
  have qp := smoothing_norm q s
  rw [sr,si] at qp
  have ey : (1+Y)^2≤ Real.exp (2*Y) := by
    rw [show 2*Y=Y+Y by ring,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp Y]) _
  change ‖smoothing q s/s*(x:ℂ)^(-s)‖≤_
  rw [norm_mul,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0<x),neg_re,sr]
  calc
    _ ≤ (Real.exp (d^2-y^2)*(P*(1+Y)^2/‖q‖^2))*x^(-d) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (div_le_self (norm_nonneg _) den).trans (qp.trans (mul_le_mul_of_nonneg_left poly (Real.exp_pos _).le))
    _ = (P/‖q‖^2*x^(-d))*(Real.exp (d^2-y^2)*(1+Y)^2) := by ring
    _ ≤ (P/‖q‖^2*x^(-d))*(Real.exp (d^2-y^2)*Real.exp (2*Y)) := by gcongr
    _ ≤ (P/‖q‖^2*x^(-d))*(Real.exp (d^2+4)*Real.exp (-(3/4)*y^2)) := by
      rw [← Real.exp_add,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [P]; positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (Y/2-2),sq_abs y]
    _ = _ := by ring

private def osc (freq t : ℝ) := Complex.exp (-(freq*t:ℝ)*I)
private theorem osc_norm (freq t : ℝ) : ‖osc freq t‖=1 := by rw [osc,Complex.norm_exp]; simp [Complex.mul_re]

private theorem gamma_weighted_crude {d : ℝ} (d1 : 1≤d) :
    ∃ G : ℝ, 1≤G ∧ ∀ {T t : ℝ} {a b c : ℂ} (y : ℝ),
    32≤T → t∈Icc (T/4) (2*T) → ‖a‖≤1 → ‖b‖≤1 → 1/4≤a.re → a.re≤3/4 →
    1/4≤b.re → b.re≤3/4 → ‖c‖≤1/8 →
    ‖heightRatio a b (vertical d y+c) t‖ ≤ G*T^(d+1)*Real.exp (y^2/4) := by
  obtain ⟨G,g1,bd⟩ := gamma_gaussian (d+1)
  refine ⟨G,g1,?_⟩
  intro T t a b c y big ht an bn al ah bl bh cn
  obtain ⟨th,ab,bb⟩ := block_height big ht an bn al ah bl bh
  have cre := abs_le.mp ((abs_re_le_norm c).trans cn)
  let z := vertical d y+c
  have zr : z.re=d+c.re := by simp [z,vertical]
  have z0 : 0≤z.re := by linarith [cre.1]
  have ns := norm_le_abs_re_add_abs_im (vertical d y)
  simp [vertical,abs_of_nonneg (by linarith : 0≤d)] at ns
  have nz : ‖z‖≤d+1+|y| := by
    have H := norm_add_le (vertical d y) c
    dsimp only [z,vertical] at H ⊢; linarith
  have H := bd (w:=z) (y:=y) th ab bb (by linarith) (by linarith [cre.2]) nz
    (by simp; linarith) (by simp; linarith)
  apply H.trans
  have pow1 := Real.rpow_le_rpow (by linarith : 0≤t/3) (by linarith [ht.2] : t/3≤T) z0
  have pow2 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤T) (by linarith [cre.2] : z.re≤d+1)
  gcongr; exact pow1.trans pow2

private theorem joint_cont {a b c q : ℂ} {x d freq : ℝ} {w : ℝ → ℂ} (wc : Continuous w)
    (x1 : 1≤x) (d1 : 1≤d) (al : 1/4≤a.re) (bl : 1/4≤b.re) (cn : ‖c‖≤1/8) :
    Continuous (fun p : ℝ×ℝ ↦ osc freq p.1*w p.1*shape q d x p.2*heightRatio a b (vertical d p.2+c) p.1) := by
  have cp := (abs_le.mp ((abs_re_le_norm c).trans cn)).1
  have cv : Continuous (vertical d) := by unfold vertical; fun_prop
  have sp : Continuous (shape q d x) := by
    unfold shape smoothing
    have nz (y : ℝ) : vertical d y≠0 := fun e ↦ by have H := congrArg Complex.re e; simp [vertical] at H; linarith
    fun_prop (disch := first | apply nz | left; exact_mod_cast (by linarith : x≠0) | exact_mod_cast (by linarith : x≠0))
  apply continuous_iff_continuousAt.mpr
  intro p
  have ga : ContinuousAt (fun p : ℝ×ℝ ↦ Gammaℝ (a+p.1*I+(vertical d p.2+c))) p :=
    ContinuousAt.comp (g:=Gammaℝ) (f:=fun p : ℝ×ℝ ↦ a+p.1*I+(vertical d p.2+c))
      (gammaR_regular (by simp [vertical]; linarith)).continuousAt (by fun_prop)
  have gb : ContinuousAt (fun p : ℝ×ℝ ↦ Gammaℝ (b-p.1*I+(vertical d p.2+c))) p :=
    ContinuousAt.comp (g:=Gammaℝ) (f:=fun p : ℝ×ℝ ↦ b-p.1*I+(vertical d p.2+c))
      (gammaR_regular (by simp [vertical]; linarith)).continuousAt (by fun_prop)
  have ea : ContinuousAt (fun p : ℝ×ℝ ↦ Gammaℝ (a+p.1*I)) p :=
    ContinuousAt.comp (g:=Gammaℝ) (f:=fun p : ℝ×ℝ ↦ a+p.1*I)
      (gammaR_regular (by simp; linarith)).continuousAt (by fun_prop)
  have eb : ContinuousAt (fun p : ℝ×ℝ ↦ Gammaℝ (b-p.1*I)) p :=
    ContinuousAt.comp (g:=Gammaℝ) (f:=fun p : ℝ×ℝ ↦ b-p.1*I)
      (gammaR_regular (by simp; linarith)).continuousAt (by fun_prop)
  have gg : ContinuousAt (fun p : ℝ×ℝ ↦ heightRatio a b (vertical d p.2+c) p.1) p :=
    (ga.mul gb).div (ea.mul eb) (pair_ne (by simp; linarith) (by simp; linarith))
  unfold osc
  fun_prop

structure BaseShifts (a b c : ℂ) : Prop where
  na : ‖a‖≤1
  nb : ‖b‖≤1
  al : 1/4≤a.re
  ah : a.re≤3/4
  bl : 1/4≤b.re
  bh : b.re≤3/4
  nc : ‖c‖≤1/8

def twistedWeight (q a b c : ℂ) (d x freq : ℝ) (w : ℝ → ℂ) :=
  twist freq (fun t ↦ w t*weightOn q (a+t*I) (b-t*I) c x d)

private theorem twist_gauss_product {d : ℝ} (d1 : 1≤d) : ∃ C : ℝ, 0<C ∧
    ∀ {T W x y t : ℝ} {q a b c : ℂ} {j : ℕ} {w : ℝ → ℂ}, 32≤T → Window T W j w →
    0≤W → BaseShifts a b c → 0<‖q‖ → ‖q‖≤1 → 1≤x → t∈Icc (T/4) (2*T) →
    ‖w t‖*‖shape q d x y‖*‖heightRatio a b (vertical d y+c) t‖ ≤
      C*W/‖q‖^2*x^(-d)*T^(d+1)*Real.exp (-(1/2)*y^2) := by
  obtain ⟨E,ep,se⟩ := shape_bound d1
  obtain ⟨G,gp,ge⟩ := gamma_weighted_crude d1
  refine ⟨E*G,by positivity,?_⟩
  intro T W x y t q a b c j w large win W0 base qp q1 x1 ht
  have wt : ‖w t‖≤W := by simpa using win.jets 0 (Nat.zero_le _) t
  have k := se (y:=y) qp q1 x1
  have g := ge y large ht base.na base.nb base.al base.ah base.bl base.bh base.nc
  have ex : Real.exp (-(3/4)*y^2)*Real.exp (y^2/4)=Real.exp (-(1/2)*y^2) := by rw [← Real.exp_add]; congr 1; ring
  rw [← ex]
  apply (mul_le_mul (mul_le_mul wt k (norm_nonneg _) W0) g (norm_nonneg _) (by positivity)).trans_eq
  ring

private theorem twist_weight_swap {T W d x freq : ℝ} {q a b c : ℂ} {j : ℕ} {w : ℝ → ℂ}
    (d1 : 1≤d) (large : 32≤T) (win : Window T W j w) (W0 : 0≤W) (base : BaseShifts a b c)
    (qp : 0<‖q‖) (q1 : ‖q‖≤1) (x1 : 1≤x) :
    twistedWeight q a b c d x freq w = (1/(2*(Real.pi:ℂ)))*(∫ y : ℝ,
      shape q d x y * twist freq (fun t ↦ w t*heightRatio a b (vertical d y+c) t)) := by
  obtain ⟨C,_,bd⟩ := twist_gauss_product d1
  let S := Icc (T/4) (2*T)
  let B := C*W/‖q‖^2*x^(-d)*T^(d+1)
  let F := fun t y ↦ osc freq t*w t*shape q d x y*heightRatio a b (vertical d y+c) t
  have sI : Integrable (S.indicator (fun _ ↦ B)) volume := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have gy := integrable_exp_neg_mul_sq (b:=1/2) (by norm_num)
  have intF : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (sI.mul_prod gy).mono' (joint_cont (q:=q) (freq:=freq) win.smooth.continuous x1 d1 base.al base.bl base.nc).aestronglyMeasurable
    filter_upwards with p
    simp only [norm_mul,osc_norm,one_mul]
    by_cases inside : p.1∈S
    · rw [indicator_of_mem inside]
      exact bd large win W0 base qp q1 x1 inside
    · rw [indicator_of_notMem inside,show w p.1=0 from Function.notMem_support.mp (fun hs ↦ inside (win.supported hs))]
      simp
  let P : ℂ := 1/(2*(Real.pi:ℂ))
  have left (t : ℝ) : osc freq t*(w t*weightOn q (a+t*I) (b-t*I) c x d) = P*(∫ y, F t y) := by
    unfold weightOn
    have form (y : ℝ) : F t y=(osc freq t*w t)*kernelAt q (a+t*I) (b-t*I) c x (vertical d y) := by
      dsimp only [F,shape,kernelAt,heightRatio]; ring
    simp_rw [form,integral_const_mul]; dsimp only [P]; ring
  have right (y : ℝ) : (∫ t, F t y)=shape q d x y*twist freq (fun t ↦ w t*heightRatio a b (vertical d y+c) t) := by
    unfold twist
    rw [← integral_const_mul]
    apply integral_congr_ae; filter_upwards with t
    dsimp only [F,osc]; ring
  change (∫ t, osc freq t*(w t*weightOn q (a+t*I) (b-t*I) c x d))=_
  simp_rw [left]
  rw [integral_const_mul,integral_integral_swap intF]
  simp_rw [right]
  rfl

private theorem gauss_twist_bound {T W d x freq y : ℝ} {q a b c : ℂ} {j : ℕ} {w : ℝ → ℂ}
    (_d1 : 1≤d) {C : ℝ} (C0 : 0<C) (bd : ∀ t ∈ Icc (T/4) (2*T),
      ‖w t‖*‖shape q d x y‖*‖heightRatio a b (vertical d y+c) t‖ ≤
        C*W/‖q‖^2*x^(-d)*T^(d+1)*Real.exp (-(1/2)*y^2))
    (large : 32≤T) (win : Window T W j w) (W0 : 0≤W) (x1 : 1≤x) :
    ‖shape q d x y*twist freq (fun t ↦ w t*heightRatio a b (vertical d y+c) t)‖ ≤
        (2*T)*(C*W/‖q‖^2*x^(-d)*T^(d+1))*Real.exp (-(1/2)*y^2) := by
  let S := Icc (T/4) (2*T)
  let f := fun t ↦ shape q d x y*(osc freq t*(w t*heightRatio a b (vertical d y+c) t))
  change ‖shape _ _ _ _*(∫ t, osc freq t*_)‖≤_
  rw [← integral_const_mul]
  change ‖∫ t, f t‖≤_
  have out (t) (h : t∉S) : f t=0 := by
    have zero : w t=0 := Function.notMem_support.mp fun hs ↦ h (win.supported hs)
    simp [f,zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero out]
  have H := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=S) (f:=f) isCompact_Icc.measure_lt_top
    (C:=C*W/‖q‖^2*x^(-d)*T^(d+1)*Real.exp (-(1/2)*y^2)) (fun t ht ↦ by
      dsimp [f]; simp only [norm_mul,osc_norm,one_mul]; convert bd t ht using 1; ring)
  rw [show S=Icc (T/4) (2*T) by rfl,Real.volume_real_Icc_of_le (by linarith)] at H
  apply H.trans
  calc
    _ ≤ (C*W/‖q‖^2*x^(-d)*T^(d+1)*Real.exp (-(1/2)*y^2))*(2*T) := by gcongr; linarith
    _ = _ := by ring

/-- Fourier bound for the complete kernel, including the remote Mellin
ordinates. gain*|freq|^j ≥ 1 encodes the arithmetic phase gap. -/
theorem twisted_mellin_bound {d : ℝ} (d1 : 1≤d) (j : ℕ) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ T : ℝ in atTop, ∀ {W x freq gain : ℝ} {q a b c : ℂ} {w : ℝ → ℂ},
      Window T W j w → 0≤W → BaseShifts a b c → 0<‖q‖ → ‖q‖≤1 → 1≤x →
      1≤gain → 1≤gain*|freq|^j →
      ‖twistedWeight q a b c d x freq w‖ ≤ K*W*T^(d+2)*x^(-d)*gain/(‖q‖^2*(T/Real.log T)^j) := by
  let C := 100+|Real.eulerMascheroniConstant|+‖Complex.log (Real.pi:ℂ)‖
  let S := ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)*(j-i).factorial*24^(j-i)
  have c0 : 0≤C := by dsimp [C]; positivity
  have s0 : 0≤S := by dsimp [S]; positivity
  obtain ⟨E,e0,shapeBd⟩ := shape_bound d1
  obtain ⟨F,f0,raw⟩ := twist_gauss_product d1
  let H := Real.exp (2*C*(d+1)+4*C^2)
  let B := max (2*E*S*H) (2*F*48^j)
  let P : ℂ := 1/(2*(Real.pi:ℂ))
  let J := ∫ y : ℝ, Real.exp (-(1/4)*y^2)
  have H0 : 0<H := Real.exp_pos _
  have B0 : 0≤B := (by positivity : 0≤2*E*S*H).trans (le_max_left _ _)
  have J0 : 0≤J := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨‖P‖*B*J,by positivity,?_⟩
  obtain ⟨Y₀,far⟩ := eventually_atTop.mp (gaussian_power 1 0 0 j (1/2) (by norm_num))
  filter_upwards [eventually_ge_atTop (32:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (48*(d+1)),eventually_ge_atTop (48*Y₀)] with T big lg td ty
  intro W x freq gain q a b c w win W0 base qp q1 x1 gain1 gap
  let D := T/Real.log T
  have t0 : 0<T := by linarith
  have xp : 0<x := by linarith
  have dp : 0<D := div_pos t0 (by linarith)
  have dT : D≤T := div_le_self t0.le lg
  let M := W*T^(d+2)*x^(-d)*gain/(‖q‖^2*D^j)
  have M0 : 0≤M := by dsimp [M]; positivity
  have tpow : T^(d+2)=T*T^(d+1) := by rw [show d+2=1+(d+1) by ring,Real.rpow_add t0,Real.rpow_one]
  have point (y : ℝ) : ‖shape q d x y*twist freq (fun t ↦ w t*heightRatio a b (vertical d y+c) t)‖ ≤
      B*M*Real.exp (-(1/4)*y^2) := by
    let z := vertical d y+c
    have zz := abs_le.mp ((abs_re_le_norm c).trans base.nc)
    have zr : z.re=d+c.re := by simp [z,vertical]
    have z0 : 0≤z.re := by linarith [zz.1]
    have z1 : z.re≤d+1 := by linarith [zz.2]
    have ns : ‖vertical d y‖≤d+|y| := by
      simpa [vertical,abs_of_nonneg (by linarith : 0≤d)] using norm_le_abs_re_add_abs_im (vertical d y)
    have zsize : ‖z‖≤d+1+|y| := by dsimp only [z]; linarith [norm_add_le (vertical d y) c,base.nc]
    by_cases central : ‖z‖≤T/24
    · obtain ⟨reg,ints,jet⟩ := central_jet win big lg W0 base.na base.nb base.al base.ah base.bl base.bh z0 central
      have ib := (twist_ibp j reg ints freq).trans jet
      let V := ‖twist freq (fun t ↦ w t*heightRatio a b z t)‖
      have vv : V≤gain*((2*T)*W*S*T^z.re*Real.exp (2*C*‖z‖)/D^j) :=
        calc
          _ ≤ (gain*|freq|^j)*V := le_mul_of_one_le_left (norm_nonneg _) gap
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ib (by linarith)
      have ge : Real.exp (2*C*‖z‖) ≤ H*Real.exp (y^2/4) := by
        dsimp only [H]; rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left zsize (mul_nonneg (by norm_num : 0≤(2:ℝ)) c0),
          sq_nonneg (|y|/2-2*C),sq_abs y]
      have tz : T^z.re≤T^(d+1) := Real.rpow_le_rpow_of_exponent_le (by linarith) z1
      have ex : Real.exp (-(3/4)*y^2)*Real.exp (y^2/4) ≤ Real.exp (-(1/4)*y^2) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg y]
      rw [norm_mul]
      apply (mul_le_mul (shapeBd (y:=y) qp q1 x1) vv (norm_nonneg _) (by positivity)).trans
      calc
        _ ≤ E/‖q‖^2*x^(-d)*Real.exp (-(3/4)*y^2)*
            (gain*((2*T)*W*S*T^(d+1)*(H*Real.exp (y^2/4))/D^j)) := by gcongr
        _ = (2*E*S*H)*M*(Real.exp (-(3/4)*y^2)*Real.exp (y^2/4)) := by dsimp only [M]; rw [tpow]; ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) M0) ex (by positivity) (by positivity)
    · have yy : T/48≤|y| := by linarith [not_le.mp central]
      have yp : 0 < |y| := by linarith
      have far' := far |y| (by linarith)
      simp only [pow_zero,one_mul,zero_mul,add_zero,sq_abs] at far'
      have small : Real.exp (-(1/2)*y^2) ≤ (48^j/D^j)*Real.exp (-(1/4)*y^2) := by
        refine le_trans (b:=Real.exp (1-1/2*y^2)) (Real.exp_le_exp.mpr (by linarith)) (far'.trans ?_)
        norm_num only [show (1/2/2:ℝ)=1/4 by norm_num]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [le_div_iff₀ (pow_pos dp j),one_div,inv_mul_eq_div,div_le_iff₀ (pow_pos yp j),← mul_pow]
        apply pow_le_pow_left₀ dp.le; linarith
      have cr := gauss_twist_bound (freq:=freq) d1 f0 (fun t ht ↦ raw (y:=y) big win W0 base qp q1 x1 ht) big win W0 x1
      apply cr.trans
      calc
        _ ≤ 2*T*(F*W/‖q‖^2*x^(-d)*T^(d+1))*((48^j/D^j)*Real.exp (-(1/4)*y^2)) := by gcongr
        _ ≤ (2*T*(F*W/‖q‖^2*x^(-d)*T^(d+1))*((48^j/D^j)*Real.exp (-(1/4)*y^2)))*gain :=
          le_mul_of_one_le_right (by positivity) gain1
        _ = (2*F*48^j)*M*Real.exp (-(1/4)*y^2) := by dsimp only [M]; rw [tpow]; ring
        _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le; exact mul_le_mul_of_nonneg_right (le_max_right _ _) M0
  rw [twist_weight_swap d1 big win W0 base qp q1 x1,norm_mul]
  have gi := (integrable_exp_neg_mul_sq (b:=1/4) (by norm_num)).const_mul (B*M)
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le gi (ae_of_all _ point)) (norm_nonneg _)).trans_eq
  rw [integral_const_mul]
  dsimp only [P,J,M,D]; ring

def pairFrequency (h k m n : ℕ) := Real.log (((h*m:ℕ):ℝ)/((k*n:ℕ):ℝ))

def weightedPair (q a b c : ℂ) (h k : ℕ) (w : ℝ → ℂ) (coeff : ℕ → ℕ → ℂ) (p : ℕ×ℕ) :=
  let m := p.1+1
  let n := p.2+1
  coeff m n * twistedWeight q a b c 1 ((m:ℝ)*n) (pairFrequency h k m n) w

/-- The entire off-diagonal sum, for the actual Mellin weight with the
original gamma denominator. This includes the dual branch with c=1-a-b. -/
theorem offDiagonal_rapid {θ : ℝ} (hθ : θ<1/2) (A : ℝ) :
    ∃ j : ℕ, ∃ K : ℝ, 0≤K ∧ ∀ᶠ T : ℝ in atTop,
    ∀ {W : ℝ} {q a b c : ℂ} {w : ℝ → ℂ} {h k : ℕ} (coeff : ℕ → ℕ → ℂ),
    Window T W j w → 0≤W → BaseShifts a b c → 1/T≤‖q‖ → ‖q‖≤1 → 0<h → 0<k →
    (h:ℝ)*k≤T^(2*θ) → (∀ m n : ℕ, 0 < m → 0 < n → ‖coeff m n‖≤(m:ℝ)*n) →
    let term := fun p : ℕ×ℕ ↦ if h*(p.1+1)=k*(p.2+1) then (0:ℂ) else weightedPair q a b c h k w coeff p
    Summable (fun p ↦ ‖term p‖) ∧ ‖∑' p, term p‖≤K*W*T^(-A) := by
  obtain ⟨r,power⟩ := offDiagonal_power hθ (A+3) 0
  let d : ℝ := (r+3:ℕ)
  have d1 : 1≤d := by dsimp [d]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) r]
  obtain ⟨K,K0,ceil⟩ := twisted_mellin_bound d1 (2*r)
  let J := (∑' n : ℕ, invSquare n)^2
  have J0 : 0≤J := sq_nonneg _
  refine ⟨2*r,J*K*4^r,by positivity,?_⟩
  filter_upwards [power,ceil,eventually_gt_atTop (1:ℝ)] with T powT ceilT large
  intro W q a b c w h k coeff win W0 base sep q1 h0 k0 len co term
  have T0 := zero_lt_one.trans large
  let D := T/Real.log T
  have D0 : 0<D := div_pos T0 (Real.log_pos large)
  have qp : 0<‖q‖ := lt_of_lt_of_le (by positivity) sep
  have qi : 1/‖q‖≤T := by rw [div_le_iff₀ qp]; linarith [(div_le_iff₀ T0).mp sep]
  let L := K*W*T^(r+7)*(4*(h:ℝ)*k)^r/D^(2*r)
  have L0 : 0≤L := by dsimp [L]; positivity
  have point (p : ℕ×ℕ) : ‖term p‖≤L*(invSquare p.1*invSquare p.2) := by
    dsimp only [term]
    split_ifs with eq
    · rw [norm_zero]; dsimp [invSquare]; positivity
    · let m := p.1+1
      let n := p.2+1
      have mp : 0 < m := Nat.succ_pos _
      have np : 0 < n := Nat.succ_pos _
      let x := (m:ℝ)*n
      have x1 : 1≤x := one_le_mul_of_one_le_of_one_le (by exact_mod_cast mp) (by exact_mod_cast np)
      let g := (4*(h:ℝ)*k*x)^r
      have g1 : 1≤g := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast h0)) (by exact_mod_cast k0)) x1)
      have ph := phase_gap (Nat.mul_pos h0 mp) (Nat.mul_pos k0 np) eq
      have gap := pow_le_pow_left₀ zero_le_one ph (2*r)
      rw [one_pow,mul_pow,pow_mul,mul_pow,Real.sq_sqrt (by positivity)] at gap
      have normgain : ((2:ℝ)^2*(((h*m:ℕ):ℝ)*((k*n:ℕ):ℝ)))^r=g := by dsimp [g,x]; push_cast; ring
      rw [normgain] at gap
      have bound := ceilT (x:=x) (freq:=pairFrequency h k m n) (gain:=g) win W0 base qp q1 x1 g1 gap
      have cre := (abs_le.mp ((abs_re_le_norm c).trans base.nc)).1
      have wt : twistedWeight q a b c 1 x (pairFrequency h k m n) w =
          twistedWeight q a b c d x (pairFrequency h k m n) w := by
        unfold twistedWeight twist
        apply integral_congr_ae
        filter_upwards with t
        rw [weight_move_right q c x1 d1 (by simp; linarith [base.al]) (by simp; linarith [base.bl])]
      change ‖coeff m n*twistedWeight q a b c 1 x _ w‖ ≤ _
      rw [wt,norm_mul]
      apply (mul_le_mul (co m n mp np) bound (norm_nonneg _) (by positivity)).trans
      have dx : x^(-d)=1/x^(r+3) := by rw [Real.rpow_neg (by linarith : 0≤x),one_div, show d=((r+3:ℕ):ℝ) by rfl, Real.rpow_natCast]
      have dt : T^(d+2)=T^(r+5) := by rw [show d+2=((r+5:ℕ):ℝ) by dsimp [d]; push_cast; ring,Real.rpow_natCast]
      rw [dx,dt]
      calc
        _ = (K*W*T^(r+5)*(4*(h:ℝ)*k)^r/D^(2*r)/x^2)*(1/‖q‖)^2 := by
          change x*(_*_*_*_*_/(_*_)) = _
          dsimp only [g]
          rw [mul_pow (4*(h:ℝ)*k) x, pow_add x r 3]
          dsimp only [D]; field_simp [ne_of_gt (by linarith : 0<x)]
        _ ≤ (K*W*T^(r+5)*(4*(h:ℝ)*k)^r/D^(2*r)/x^2)*T^2 := by gcongr
        _ = _ := by
          dsimp only [L,x,invSquare,m,n]
          rw [show r+7=r+5+2 by omega,pow_add T (r+5) 2]
          push_cast; field_simp
  have H := invSquare_summable.mul_of_nonneg invSquare_summable (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
  have sum := (H.mul_left L).of_nonneg_of_le (fun p ↦ norm_nonneg (term p)) point
  refine ⟨sum,(norm_tsum_le_tsum_norm sum).trans ((sum.tsum_le_tsum point (H.mul_left L)).trans ?_)⟩
  rw [tsum_mul_left,← invSquare_summable.tsum_mul_tsum invSquare_summable H,← pow_two]
  have main := powT h k len
  simp only [pow_zero,one_mul] at main
  calc
    _ = J*K*W*T^3*(T^(r+4)*(4*(h:ℝ)*k)^r/(T/Real.log T)^(2*r)) := by
      dsimp only [L,D,J]; rw [show r+7=r+4+3 by omega,pow_add T (r+4) 3]; ring
    _ ≤ J*K*W*T^3*(4^r*T^(-(A+3))) := by gcongr
    _ = _ := by rw [neg_add,Real.rpow_add T0,Real.rpow_neg T0.le,Real.rpow_neg T0.le,Real.rpow_ofNat]; field_simp

private def wave (q a b c : ℂ) (x freq : ℝ) (w : ℝ → ℂ) (t : ℝ) :=
  osc freq t*(w t*weightOn q (a+t*I) (b-t*I) c x 1)

private theorem wave_major {T W : ℝ} {a b c q : ℂ} {w : ℝ → ℂ} {j : ℕ}
    (big : 32≤T) (win : Window T W j w) (W0 : 0≤W) (base : BaseShifts a b c)
    (qp : 0<‖q‖) (q1 : ‖q‖≤1) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ {x : ℝ} (freq : ℝ), 1≤x →
      StronglyMeasurable (wave q a b c x freq w) ∧
      ∀ t, ‖wave q a b c x freq w t‖ ≤ B t/x^2 := by
  obtain ⟨C,cp,bd⟩ := twist_gauss_product (d:=2) (by norm_num)
  let P : ℂ := 1/(2*(Real.pi:ℂ))
  let J := ∫ y : ℝ, Real.exp (-(1/2)*y^2)
  let E := C*W/‖q‖^2*T^((2:ℝ)+1)
  let S := Icc (T/4) (2*T)
  refine ⟨S.indicator (fun _ ↦ ‖P‖*E*J),(integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne),?_⟩
  intro x freq x1
  let F := fun (p : ℝ×ℝ) ↦ osc freq p.1*w p.1*shape q 2 x p.2*heightRatio a b (vertical 2 p.2+c) p.1
  have eq (t : ℝ) : wave q a b c x freq w t=P*(∫ y : ℝ, F (t,y)) := by
    unfold wave
    have cre := (abs_le.mp ((abs_re_le_norm c).trans base.nc)).1
    rw [weight_move_right (d:=2) q c x1 (by norm_num) (by simp; linarith [base.al]) (by simp; linarith [base.bl])]
    have form (y : ℝ) : F (t,y)=(osc freq t*w t)*kernelAt q (a+t*I) (b-t*I) c x (vertical 2 y) := by
      dsimp only [F,shape,kernelAt,heightRatio]; ring
    simp_rw [form,integral_const_mul]
    unfold weightOn; dsimp only [P]; ring
  refine ⟨?_,?_⟩
  · simp_rw [funext eq]
    exact stronglyMeasurable_const.mul
      ((joint_cont win.smooth.continuous x1 (by norm_num : (1:ℝ)≤2) base.al base.bl base.nc).stronglyMeasurable.integral_prod_right' (ν:=volume))
  intro t
  by_cases ht : t∈S
  · rw [indicator_of_mem ht,eq,norm_mul]
    have env := (integrable_exp_neg_mul_sq (b:=1/2) (by norm_num)).const_mul (E/x^2)
    have point (y : ℝ) : ‖F (t,y)‖≤E/x^2*Real.exp (-(1/2)*y^2) := by
      dsimp only [F]; simp only [norm_mul,osc_norm,one_mul]
      apply (bd (y:=y) big win W0 base qp q1 x1 ht).trans_eq
      rw [Real.rpow_neg (by linarith : 0≤x),Real.rpow_ofNat]; dsimp only [E]; ring
    apply (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le env (ae_of_all _ point)) (norm_nonneg _)).trans_eq
    rw [integral_const_mul]; dsimp only [J]; ring
  · have z : w t=0 := Function.notMem_support.mp fun hs ↦ ht (win.supported hs)
    simp [wave,z,indicator_of_notMem ht]

private def pairWave (q a b c : ℂ) (h k : ℕ) (w : ℝ → ℂ) (coeff : ℕ → ℕ → ℂ)
    (p : ℕ×ℕ) (t : ℝ) :=
  let m := p.1+1
  let n := p.2+1
  coeff m n * wave q a b c ((m:ℝ)*n) (pairFrequency h k m n) w t

theorem pair_exchange {T W : ℝ} {a b c q : ℂ} {w : ℝ → ℂ} {j h k : ℕ} (coeff : ℕ → ℕ → ℂ)
    (big : 32≤T) (win : Window T W j w) (W0 : 0≤W) (base : BaseShifts a b c)
    (qp : 0<‖q‖) (q1 : ‖q‖≤1) (co : ∀ m n : ℕ, 0 < m → 0 < n → ‖coeff m n‖≤1) :
    Integrable (fun t ↦ ∑' p, pairWave q a b c h k w coeff p t) ∧
    HasSum (weightedPair q a b c h k w coeff) (∫ t, ∑' p, pairWave q a b c h k w coeff p t) := by
  obtain ⟨B,bi,bd⟩ := wave_major big win W0 base qp q1
  let J := fun p : ℕ×ℕ ↦ invSquare p.1*invSquare p.2
  let F := pairWave q a b c h k w coeff
  have sj : Summable J := invSquare_summable.mul_of_nonneg invSquare_summable (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
  have data (p : ℕ×ℕ) : StronglyMeasurable (F p) ∧ ∀ t, ‖F p t‖≤B t*J p := by
    let m := p.1+1
    let n := p.2+1
    let x := (m:ℝ)*n
    have m1 : 0 < m := Nat.succ_pos _
    have n1 : 0 < n := Nat.succ_pos _
    have x1 : 1≤x := one_le_mul_of_one_le_of_one_le (by exact_mod_cast m1) (by exact_mod_cast n1)
    obtain ⟨sm,sub⟩ := bd (pairFrequency h k m n) x1
    refine ⟨stronglyMeasurable_const.mul sm,fun t ↦ ?_⟩
    change ‖coeff m n*wave q a b c x _ w t‖≤_
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (co m n m1 n1)).trans ((sub t).trans_eq ?_)
    dsimp only [J,invSquare,x,m,n]; push_cast; field_simp
  have si (p) := (bi.mul_const (J p)).mono' (data p).1.aestronglyMeasurable (ae_of_all _ (data p).2)
  have isum : Summable (fun p ↦ ∫ t, ‖F p t‖) := by
    apply (sj.mul_left (∫ t, B t)).of_nonneg_of_le (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    rw [← integral_mul_const]
    exact integral_mono (si p).norm (bi.mul_const _) (data p).2
  have st (t) : Summable (fun p ↦ ‖F p t‖) := (sj.mul_left (B t)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ (data p).2 t)
  constructor
  · apply (bi.mul_const (∑' p, J p)).mono' _ (ae_of_all _ fun t ↦ ?_)
    · apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (ℕ×ℕ))) (f:=fun s t ↦ ∑ p ∈ s, F p t)
      · intro s; exact Finset.aestronglyMeasurable_fun_sum s fun p _ ↦ (data p).1.aestronglyMeasurable
      · exact ae_of_all _ fun t ↦ (st t).of_norm.hasSum
    · rw [← tsum_mul_left]
      exact (norm_tsum_le_tsum_norm (st t)).trans ((st t).tsum_le_tsum (fun p ↦ (data p).2 t) (sj.mul_left _))
  · apply (hasSum_integral_of_summable_integral_norm si isum).congr_fun
    intro p
    change _=∫ t, coeff _ _*_
    rw [integral_const_mul]
    rfl

def dirCoeff (a b : ℂ) (m n : ℕ) := (m:ℂ)^(-a)*(n:ℂ)^(-b)

private theorem coeff_one {a b : ℂ} (a0 : 0≤a.re) (b0 : 0≤b.re) {m n : ℕ} (mp : 0 < m) (np : 0 < n) :
    ‖dirCoeff a b m n‖≤1 := by
  have bd (z : ℂ) (z0 : 0≤z.re) (k : ℕ) (kp : 0 < k) : ‖(k:ℂ)^(-z)‖≤1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast kp),neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast kp) (by linarith)
  exact (norm_mul ..).le.trans ((mul_le_of_le_one_left (norm_nonneg _) (bd a a0 m mp)).trans (bd b b0 n np))

private theorem phase_match (u v : ℂ) (h k m n : ℕ) (hh : 0<h) (hk : 0<k) (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    osc (pairFrequency h k m n) t*dirCoeff u v m n =
    osc (Real.log ((h:ℝ)/k)) t*dirCoeff (u+t*I) (v-t*I) m n := by
  have nz (l : ℕ) (hl : 0<l) : (l:ℂ)≠0 := by exact_mod_cast hl.ne'
  have rn (l : ℕ) (hl : 0<l) : (l:ℝ)≠0 := by exact_mod_cast hl.ne'
  unfold osc pairFrequency dirCoeff
  simp only [Nat.cast_mul,Real.log_div (mul_ne_zero (rn h hh) (rn m hm)) (mul_ne_zero (rn k hk) (rn n hn)),
    Real.log_div (rn h hh) (rn k hk),Real.log_mul (rn h hh) (rn m hm),Real.log_mul (rn k hk) (rn n hn),
    Complex.cpow_def_of_ne_zero (nz m hm),Complex.cpow_def_of_ne_zero (nz n hn),← Complex.exp_add,
    ← Complex.natCast_log]
  congr 1; push_cast; ring

private theorem wave_sum (a b u v q c : ℂ) {h k : ℕ} (hh : 0<h) (hk : 0<k) (w : ℝ → ℂ) (t : ℝ) :
    (∑' p, pairWave q a b c h k w (dirCoeff u v) p t) =
    osc (Real.log ((h:ℝ)/k)) t*w t * ∑' p : ℕ×ℕ,
      dsTerm (u+t*I) p.1*dsTerm (v-t*I) p.2*weightOn q (a+t*I) (b-t*I) c (((p.1:ℝ)+1)*((p.2:ℝ)+1)) 1 := by
  rw [← tsum_mul_left]; apply tsum_congr; intro p
  let m := p.1+1
  let n := p.2+1
  let V := weightOn q (a+t*I) (b-t*I) c ((m:ℝ)*n) 1
  change dirCoeff u v m n*(osc (pairFrequency h k m n) t*(w t*V))=_
  rw [show dirCoeff u v m n*(osc (pairFrequency h k m n) t*(w t*V))=(osc (pairFrequency h k m n) t*dirCoeff u v m n)*(w t*V) by ring,
    phase_match u v h k m n hh hk (Nat.succ_pos _) (Nat.succ_pos _)]
  dsimp only [dirCoeff,dsTerm,V,m,n]; push_cast; ring

def branchWave (dual : Bool) (a b : ℂ) (h k : ℕ) (w : ℝ → ℂ) (t : ℝ) :=
  let z := a+t*I
  let z' := b-t*I
  let val := if dual then dualRatio z z'*weightedSeries (1-z') (1-z) else weightedSeries z z'
  osc (Real.log ((h:ℝ)/k)) t*w t*val

def branchPair (dual : Bool) (a b : ℂ) (h k : ℕ) (w : ℝ → ℂ) :=
  if dual then weightedPair (a+b-1) a b (1-a-b) h k w (dirCoeff (1-b) (1-a))
  else weightedPair (a+b-1) a b 0 h k w (dirCoeff a b)

private theorem branch_id (dual : Bool) {a b : ℂ} {h k : ℕ} (hh : 0<h) (hk : 0<k) (ah : a.re<1) (bh : b.re<1)
    (w : ℝ → ℂ) (t : ℝ) :
    branchWave dual a b h k w t = ∑' p, (if dual then
      pairWave (a+b-1) a b (1-a-b) h k w (dirCoeff (1-b) (1-a)) p t else
      pairWave (a+b-1) a b 0 h k w (dirCoeff a b) p t) := by
  have qt : a+t*I+(b-t*I)-1=a+b-1 := by ring
  cases dual
  · simp only [branchWave,Bool.false_eq_true,ite_false,wave_sum a b a b _ _ hh hk,weightedSeries,weight_one,qt]
  · simp only [branchWave,ite_true,wave_sum a b (1-b) (1-a) _ _ hh hk,weightedSeries]
    congr 1; rw [← tsum_mul_left]; apply tsum_congr; intro p
    rw [show 1-(b-t*I)=1-b+t*I by ring, show 1-(a+t*I)=1-a-t*I by ring]
    rw [mul_left_comm (dualRatio _ _),← show 1-(b-t*I)=1-b+t*I by ring,← show 1-(a+t*I)=1-a-t*I by ring,
      dual_weight_one (by simpa using ah) (by simpa using bh),qt,show 1-(a+t*I)-(b-t*I)=1-a-b by ring]

theorem branch_exchange (dual : Bool) {T W : ℝ} {a b : ℂ} {w : ℝ → ℂ} {j h k : ℕ}
    (big : 32≤T) (win : Window T W j w) (W0 : 0≤W) (base : BaseShifts a b (1-a-b))
    (qp : 0<‖a+b-1‖) (hh : 0<h) (hk : 0<k) :
    Integrable (branchWave dual a b h k w) ∧ HasSum (branchPair dual a b h k w) (∫ t, branchWave dual a b h k w t) := by
  have q1 : ‖a+b-1‖≤1 := by rw [show a+b-1= -(1-a-b) by ring,norm_neg]; linarith [base.nc]
  have eq := funext (branch_id dual hh hk (by linarith [base.ah]) (by linarith [base.bh]) w)
  rw [eq]
  cases dual
  · simp only [Bool.false_eq_true,ite_false,branchPair]
    exact pair_exchange (dirCoeff a b) big win W0 {base with nc := by norm_num} qp q1
      (fun _ _ m n ↦ coeff_one (by linarith [base.al]) (by linarith [base.bl]) m n)
  · simp only [ite_true,branchPair]
    exact pair_exchange _ big win W0 base qp q1 (fun _ _ m n ↦ coeff_one
      (by simp; linarith [base.bh]) (by simp; linarith [base.ah]) m n)

def diagonalPart (dual : Bool) (a b : ℂ) (h k : ℕ) (w : ℝ → ℂ) :=
  ∑' p : ℕ×ℕ, if h*(p.1+1)=k*(p.2+1) then branchPair dual a b h k w p else 0

def zetaWave (a b : ℂ) (h k : ℕ) (w : ℝ → ℂ) (t : ℝ) :=
  osc (Real.log ((h:ℝ)/k)) t*w t*(riemannZeta (a+t*I)*riemannZeta (b-t*I))

/-- Young's twisted dyadic moment (Lemma 5), with both actual diagonal sums,
uniform for hk ≤ T^(2θ). The explicit 12/T separation includes the usual
annulus |α+β| ≍ 1/log T. -/
theorem twisted_diagonal {θ : ℝ} (hθ : θ<1/2) (A : ℕ) :
    ∃ j : ℕ, ∃ K : ℝ, 0≤K ∧ ∀ᶠ T : ℝ in atTop, ∀ {W : ℝ} {a b : ℂ} {w : ℝ → ℂ} {h k : ℕ},
      Window T W j w → 0≤W → BaseShifts a b (1-a-b) → 12/T≤‖a+b-1‖ → 0<h → 0<k →
      (h:ℝ)*k≤T^(2*θ) →
      ‖(∫ t, zetaWave a b h k w t)-diagonalPart false a b h k w-diagonalPart true a b h k w‖ ≤ K*W/T^A := by
  obtain ⟨j,K,k0,off⟩ := offDiagonal_rapid hθ A
  obtain ⟨C,afe⟩ := product_afe (A+1)
  obtain ⟨t₀,afe⟩ := eventually_atTop.mp afe
  refine ⟨j,2*|C| *12^(A+1)+2*K,by positivity,?_⟩
  filter_upwards [off,eventually_ge_atTop (32:ℝ),eventually_ge_atTop (12*t₀)] with T off big gt
  intro W a b w h k win W0 base sep hh hk len
  have tp : 0<T := by linarith
  have weak : 1/T≤‖a+b-1‖ := (div_le_div_of_nonneg_right (by norm_num) tp.le).trans sep
  have qp : 0<‖a+b-1‖ := lt_of_lt_of_le (by positivity) weak
  have q1 : ‖a+b-1‖≤1 := by rw [show a+b-1= -(1-a-b) by ring,norm_neg]; linarith [base.nc]
  let Z := zetaWave a b h k w
  let B := fun d ↦ branchWave d a b h k w
  let H := fun d ↦ diagonalPart d a b h k w
  have bz (d) := branch_exchange d (h:=h) (k:=k) big win W0 base qp hh hk
  have branch (d : Bool) : ‖(∫ t, B d t)-H d‖≤K*W/T^A := by
    let F := branchPair d a b h k w
    let O := fun p : ℕ×ℕ ↦ if h*(p.1+1)=k*(p.2+1) then 0 else F p
    have env {u v : ℂ} (ua : 0≤u.re) (vb : 0≤v.re) (m n : ℕ) (mp : 0 < m) (np : 0 < n) : ‖dirCoeff u v m n‖≤(m:ℝ)*n :=
      (coeff_one ua vb mp np).trans (one_le_mul_of_one_le_of_one_le (by exact_mod_cast mp) (by exact_mod_cast np))
    have od : Summable (fun p ↦ ‖O p‖) ∧ ‖∑' p, O p‖≤K*W*T^(-(A:ℝ)) := by
      cases d
      · exact off _ win W0 {base with nc := by norm_num} weak q1 hh hk len (env (by linarith [base.al]) (by linarith [base.bl]))
      · exact off _ win W0 base weak q1 hh hk len (env (by simp; linarith [base.bh]) (by simp; linarith [base.ah]))
    have dif := (bz d).2.sub od.1.of_norm.hasSum
    have e : H d=(∫ t, B d t)-(∑' p, O p) := by
      apply HasSum.tsum_eq (dif.congr_fun ?_)
      intro p
      dsimp only [Pi.sub_apply,O,F]
      split_ifs <;> simp
    rw [e,sub_sub_cancel,← Real.rpow_natCast T A,← one_div_mul_eq_div,one_div,← Real.rpow_neg tp.le]
    simpa [mul_comm] using od.2
  have cont : Continuous Z := by
    apply continuous_iff_continuousAt.mpr; intro t
    have ra : a+t*I≠1 := fun e ↦ by have e' := congrArg Complex.re e; simp at e'; linarith [base.ah]
    have rb : b-t*I≠1 := fun e ↦ by have e' := congrArg Complex.re e; simp at e'; linarith [base.bh]
    have ca : ContinuousAt (fun x : ℝ ↦ a+x*I) t := by fun_prop
    have cb : ContinuousAt (fun x : ℝ ↦ b-x*I) t := by fun_prop
    have cc : ContinuousAt (osc (Real.log ((h:ℝ)/k))) t := by unfold osc; fun_prop
    have za := ContinuousAt.comp (g:=riemannZeta) (f:=fun x : ℝ ↦ a+x*I) (differentiableAt_riemannZeta ra).continuousAt ca
    have zb := ContinuousAt.comp (g:=riemannZeta) (f:=fun x : ℝ ↦ b-x*I) (differentiableAt_riemannZeta rb).continuousAt cb
    exact (cc.mul win.smooth.continuous.continuousAt).mul (za.mul zb)
  have outZ (t : ℝ) (ht : t∉Icc (T/4) (2*T)) : Z t=0 := by
    have z : w t=0 := Function.notMem_support.mp fun hs ↦ ht (win.supported hs)
    simp [Z,zetaWave,z]
  have iz : Integrable Z := cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun t ht ↦ by by_contra ho; exact ht (outZ t ho)))
  let f := fun t ↦ Z t-B false t-B true t
  have out (t : ℝ) (ht : t∉Icc (T/4) (2*T)) : f t=0 := by
    have z : w t=0 := Function.notMem_support.mp fun hs ↦ ht (win.supported hs)
    simp [f,B,branchWave,outZ t ht,z]
  have err : ‖∫ t, f t‖≤2*|C| *12^(A+1)*W/T^A := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero out]
    have bd (t : ℝ) (ht : t∈Icc (T/4) (2*T)) : ‖f t‖ ≤ W*|C| *12^(A+1)/T^(A+1) := by
      obtain ⟨ht',ra,rb⟩ := block_height big ht base.na base.nb base.al base.ah base.bl base.bh
      have zq : a+t*I+(b-t*I)-1=a+b-1 := by ring
      have sep' : 1/(t/3)≤‖a+t*I+(b-t*I)-1‖ := by
        rw [zq]; apply le_trans _ sep
        rw [div_le_div_iff₀ (by linarith) tp]; linarith [ht.1]
      have hafe := afe (t/3) (by linarith [ht.1]) _ _ ra rb sep'
      have scale : C/(t/3)^(A+1) ≤ |C| *12^(A+1)/T^(A+1) := by
        calc
          _ ≤ |C| /(T/12)^(A+1) := div_le_div₀ (abs_nonneg C) (le_abs_self _) (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith [ht.1]) _)
          _ = _ := by rw [div_pow]; field_simp
      have wt : ‖w t‖≤W := by simpa using win.jets 0 (Nat.zero_le _) t
      dsimp only [f,Z,B,zetaWave,branchWave,Bool.false_eq_true,ite_false,ite_true]
      rw [← mul_sub,← mul_sub,norm_mul,norm_mul,osc_norm,one_mul]
      apply (mul_le_mul wt (hafe.trans scale) (norm_nonneg _) W0).trans_eq; ring
    have H' := norm_setIntegral_le_of_norm_le_const (μ:=volume) isCompact_Icc.measure_lt_top bd
    rw [Real.volume_real_Icc_of_le (by linarith)] at H'
    apply H'.trans
    calc
      _ ≤ (W*|C| *12^(A+1)/T^(A+1))*(2*T) := by gcongr; linarith
      _ = _ := by rw [pow_succ T]; field_simp
  have ef : (∫ t, f t)=(∫ t, Z t)-(∫ t, B false t)-(∫ t, B true t) := by
    have i1 : Integrable (fun t ↦ Z t-B false t) := iz.sub (bz false).1
    exact (integral_sub i1 (bz true).1).trans (congrArg (fun z ↦ z-(∫ t, B true t)) (integral_sub iz (bz false).1))
  change ‖(∫ t, Z t)-H false-H true‖≤_
  rw [show (∫ t, Z t)-H false-H true=(∫ t, f t)+((∫ t, B false t)-H false)+((∫ t, B true t)-H true) by rw [ef]; ring]
  calc
    _ ≤ (‖∫ t, f t‖+‖(∫ t, B false t)-H false‖)+‖(∫ t, B true t)-H true‖ := (norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)
    _ ≤ (2*|C| *12^(A+1)*W/T^A+K*W/T^A)+K*W/T^A := add_le_add (add_le_add err (branch false)) (branch true)
    _ = _ := by ring

theorem mellin_two_cont {a b : ℂ} (ha : 0<a.re) (hb : 0<b.re) : Continuous (mellinKernel a b 2) := by
  have cv : Continuous (vertical 2) := by unfold vertical; fun_prop
  have nz (y) : vertical 2 y≠0 := fun h ↦ by have H := congrArg Complex.re h; norm_num [vertical] at H
  apply continuous_iff_continuousAt.mpr; intro y
  apply ContinuousAt.mul
  · apply ContinuousAt.div _ cv.continuousAt (nz y); unfold smoothing; fun_prop
  · exact ContinuousAt.comp (g:=gammaRatio a b) (f:=vertical 2)
      (gammaRatio_regular (by simp [vertical]; linarith) (by simp [vertical]; linarith)).continuousAt cv.continuousAt

theorem mellin_two_integrable {a b : ℂ} (ha : 0<a.re) (hb : 0<b.re) (qp : 0<‖a+b-1‖) (q1 : ‖a+b-1‖≤1) :
    Integrable (mellinKernel a b 2) := by
  obtain ⟨E,ep,bd⟩ := shape_bound (d:=2) (by norm_num)
  obtain ⟨U,up,gu⟩ := gammaR_strip_bound (d:=a.re+2) (e:=a.re+2) (by linarith)
  obtain ⟨V,vp,gv⟩ := gammaR_strip_bound (d:=b.re+2) (e:=b.re+2) (by linarith)
  let D := U*V/‖gammaPair a b‖
  let C := E/‖a+b-1‖^2*D
  have cont := mellin_two_cont ha hb
  apply ((integrable_exp_neg_mul_sq (b:=3/4) (by norm_num)).const_mul C).mono' cont.aestronglyMeasurable
  filter_upwards with y
  have s := bd (y:=y) qp q1 (le_refl (1:ℝ))
  simp only [shape,Complex.ofReal_one,Complex.one_cpow,mul_one,Real.one_rpow] at s
  have g : ‖gammaRatio a b (vertical 2 y)‖≤D := by
    rw [gammaRatio,norm_div,gammaPair,norm_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul (gu _ (by simp [vertical]) (by simp [vertical]))
      (gv _ (by simp [vertical]) (by simp [vertical])) (norm_nonneg _) (by linarith)) (norm_nonneg _)
  change ‖smoothing _ _/_*gammaRatio _ _ _‖≤_
  rw [norm_mul]
  apply (mul_le_mul s g (norm_nonneg _) (by positivity)).trans_eq; dsimp only [C]; ring

/-- An untwisted integral over a single diagonal fibre after the oscillation
vanishes. The positive integer indices are p.1+1 and p.2+1. -/
def diagonalFiber (a b : ℂ) (h k : ℕ) (t : ℝ) := ∑' p : ℕ×ℕ,
  let m := p.1+1
  let n := p.2+1
  if h*m=k*n then dirCoeff a b m n*weight (a+t*I) (b-t*I) ((m:ℝ)*n) else 0

private theorem diagonal_kernel_exchange {T W : ℝ} {a b c q u v : ℂ} {w : ℝ → ℂ} {j h k : ℕ}
    (big : 32≤T) (win : Window T W j w) (W0 : 0≤W) (base : BaseShifts a b c)
    (qp : 0<‖q‖) (q1 : ‖q‖≤1) (u0 : 0≤u.re) (v0 : 0≤v.re) :
    let f := fun t ↦ w t*∑' p : ℕ×ℕ, if h*(p.1+1)=k*(p.2+1) then
      dirCoeff u v (p.1+1) (p.2+1)*weightOn q (a+t*I) (b-t*I) c (((p.1+1:ℕ):ℝ)*(p.2+1:ℕ)) 1 else 0
    Integrable f ∧ (∫ t, f t)=∑' p : ℕ×ℕ, if h*(p.1+1)=k*(p.2+1) then
      weightedPair q a b c h k w (dirCoeff u v) p else 0 := by
  intro f
  let co := fun m n ↦ if h*m=k*n then dirCoeff u v m n else 0
  have bd (m n : ℕ) (mp : 0 < m) (np : 0 < n) : ‖co m n‖≤1 := by
    dsimp only [co]; split_ifs; exact coeff_one u0 v0 mp np; simp
  have e := pair_exchange (h:=h) (k:=k) co big win W0 base qp q1 bd
  have phase (m n : ℕ) (eq : h*m=k*n) : pairFrequency h k m n=0 := by
    simp [pairFrequency,eq]
  have eq : f=fun t ↦ ∑' p, pairWave q a b c h k w co p t := by
    ext t
    dsimp only [f]; rw [← tsum_mul_left]; apply tsum_congr; intro p
    dsimp only [pairWave,wave,co]
    split_ifs with hh
    · rw [phase _ _ hh]; simp only [osc,zero_mul,neg_zero,Complex.ofReal_zero,Complex.exp_zero,one_mul]; ring
    · simp
  rw [eq]
  refine ⟨e.1,e.2.tsum_eq.symm.trans (tsum_congr fun p ↦ ?_)⟩
  dsimp only [weightedPair,co]; split_ifs <;> simp

theorem diagonal_fiber_exchange (dual : Bool) {T W : ℝ} {a b : ℂ} {w : ℝ → ℂ} {j h k : ℕ}
    (big : 32≤T) (win : Window T W j w) (W0 : 0≤W) (base : BaseShifts a b (1-a-b))
    (qp : 0<‖a+b-1‖) :
    let f := fun t : ℝ ↦ w t * (if dual then dualRatio (a+t*I) (b-t*I)*diagonalFiber (1-b) (1-a) h k t
      else diagonalFiber a b h k t)
    Integrable f ∧ (∫ t, f t)=diagonalPart dual a b h k w := by
  have q1 : ‖a+b-1‖≤1 := by rw [show a+b-1= -(1-a-b) by ring,norm_neg]; linarith [base.nc]
  have qt (t : ℝ) : a+t*I+(b-t*I)-1=a+b-1 := by ring
  cases dual
  · simp only [Bool.false_eq_true,ite_false,diagonalPart,branchPair,diagonalFiber,weight_one,qt]
    exact diagonal_kernel_exchange big win W0 {base with nc := by simp} qp q1 (by linarith [base.al]) (by linarith [base.bl])
  · let g := fun t ↦ w t*∑' p : ℕ×ℕ, if h*(p.1+1)=k*(p.2+1) then
        dirCoeff (1-b) (1-a) (p.1+1) (p.2+1)*weightOn (a+b-1) (a+t*I) (b-t*I) (1-a-b) (((p.1+1:ℕ):ℝ)*(p.2+1:ℕ)) 1 else 0
    have eq (t : ℝ) : w t*(dualRatio (a+t*I) (b-t*I)*diagonalFiber (1-b) (1-a) h k t)=g t := by
      dsimp only [g,diagonalFiber]
      congr 1; rw [← tsum_mul_left]; apply tsum_congr; intro p
      split_ifs with hh
      · rw [mul_left_comm,← show 1-(b-t*I)=1-b+t*I by ring,← show 1-(a+t*I)=1-a-t*I by ring,
            dual_weight_one (by simp; linarith [base.ah]) (by simp; linarith [base.bh]),qt,
            show 1-(a+t*I)-(b-t*I)=1-a-b by ring]
      · simp
    simp only [ite_true,eq,diagonalPart,branchPair]
    exact diagonal_kernel_exchange big win W0 base qp q1 (by simp; linarith [base.bh]) (by simp; linarith [base.ah])
end Levinson.Young
