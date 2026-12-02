import Harmonic

noncomputable section
set_option autoImplicit false
open Real Filter
open scoped Topology
namespace MR2016

def height (k L : ℝ) := exp (k*L)-4
def widthPower : ℝ := 97/128

private lemma pow_absorb (c : ℝ) {p q : ℝ} (hpq : p<q) :
    ∀ᶠ L : ℝ in atTop, c*L^p ≤ L^q := by
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop (sub_pos.mpr hpq)).eventually_ge_atTop c]
    with L hL h
  have pos : 0<L := by linarith
  rw [show q=(q-p)+p by ring,Real.rpow_add pos]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg pos.le _)

private lemma log_absorb (p c : ℝ) (hp : 0<p) (hc : 0<c) :
    ∀ᶠ L : ℝ in atTop, Real.log L ≤ c*L^p := by
  filter_upwards [isLittleO_log_rpow_atTop hp |>.bound hc,eventually_ge_atTop (1:ℝ)] with L hL h
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg h),abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤L) p)] using hL

lemma height_lower {k L : ℝ} (hk : 16≤k) (hL : 1≤L) : 8*L ≤ height k L := by
  have := Real.add_one_le_exp (k*L); unfold height
  nlinarith [mul_le_mul_of_nonneg_right hk (by linarith : 0≤L)]

lemma width_asymptotic (k : ℝ) (hk : 16≤k) :
    ∀ᶠ L : ℝ in atTop, vkDen (height k L)≤L^widthPower ∧ 1+Real.log (height k L+2)≤L^2 := by
  let r : ℝ := 1/1024
  filter_upwards [eventually_ge_atTop (1:ℝ),pow_absorb (1+k) (p := 1) (q := 1+r) (by dsimp [r]; norm_num),
    (tendsto_rpow_atTop (by norm_num [r] : 0<r)).eventually_ge_atTop 2,log_absorb r (1/4) (by norm_num [r]) (by norm_num)]
    with L hL hp h2 hl
  have pos : 0<L := by linarith
  rw [Real.rpow_one] at hp
  have h1 : 1+k*L ≤ L^(1+r) := by linarith
  have hsq : L^(1+r)≤L^2 := by rw [←Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num [r])
  have lk : 0<1+k*L := by nlinarith [mul_nonneg (by linarith : 0≤k) pos.le]
  have lh : 1+Real.log (1+k*L)≤L^r := by
    have h := Real.log_le_log lk (h1.trans hsq)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have H := height_lower hk hL
  have eu : height k L+4=exp (k*L) := by unfold height; ring
  constructor
  · rw [vkDen,eu,Real.log_exp]
    calc
      _ ≤ (L^(1+r))^((3:ℝ)/4)*(L^r)^3 := by
        have hlog := Real.log_nonneg (by nlinarith [mul_nonneg (by linarith : 0≤k) pos.le] : 1≤1+k*L)
        gcongr
      _ = L^((1+r)*(3/4)+r*3) := by
        rw [Real.rpow_add pos ((1+r)*(3/4)) (r*3),Real.rpow_mul pos.le (1+r) (3/4),Real.rpow_mul pos.le r 3]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num [r,widthPower])
  · have h := Real.log_le_log (by linarith : 0<height k L+2) (by linarith : height k L+2≤height k L+4)
    rw [eu,Real.log_exp] at h
    linarith [h1.trans hsq]

private lemma exp_absorb {δ θ a K : ℝ} (hd : 0<δ) (ht : θ<δ) (ha : 0<a) (hK : 0<K) :
    ∀ᶠ L : ℝ in atTop, K*L^4*Real.exp (L^θ-a*L^δ) ≤ 1 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),pow_absorb (3/a) ht,
    pow_absorb (3*Real.log K/a) (p := 0) (q := δ) hd,
    log_absorb δ (a/12) hd (by positivity)] with L hL hθ hconst hlog
  have pos : 0<L := by linarith
  have heq : K*L^4*Real.exp (L^θ-a*L^δ) = Real.exp (Real.log K+4*Real.log L+L^θ-a*L^δ) := by
    rw [show Real.log K+4*Real.log L+L^θ-a*L^δ=Real.log K+Real.log (L^4)+(L^θ-a*L^δ) by
      rw [Real.log_pow]; ring,Real.exp_add,Real.exp_add,Real.exp_log hK,Real.exp_log (by positivity)]
  rw [heq,Real.exp_le_one_iff]
  rw [Real.rpow_zero,mul_one,div_le_iff₀ ha] at hconst
  have hθ' : 3*L^θ≤a*L^δ := by
    calc _ = a*((3/a)*L^θ) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left hθ ha.le
  linarith

/-- One choice of truncation height works simultaneously for both MR parameter ranges. -/
theorem scale_absorb (a C k ζ θ : ℝ) (ha : 0<a) (h8 : a≤1/8) (hc : 0<C) (hk : 16≤k)
    (hζ : widthPower<ζ) (hz1 : ζ≤1) (hθ : θ<ζ-widthPower) :
    ∀ᶠ L : ℝ in atTop, L*Real.exp (L^θ)*localError a C (height k L) (L^ζ) L ≤ 1 := by
  let δ := ζ-widthPower
  let J := a⁻¹+C
  let T := Real.sqrt (Real.pi/(1/2))
  let K := (Real.exp 1*J*Real.sqrt Real.pi+4*J+mass*T+1)/‖gaussConst‖
  have hm : 0 ≤ mass := tsum_nonneg fun _ => norm_nonneg _
  have jp : 0<J := by dsimp [J]; positivity
  have kg : 0<K := by dsimp [K,T]; exact div_pos (by positivity) (norm_pos_iff.mpr gauss_ne)
  filter_upwards [eventually_ge_atTop (1:ℝ),width_asymptotic k hk,
    exp_absorb (δ := δ) (sub_pos.mpr hζ) hθ ha kg] with L hL hW he
  have pos : 0<L := by linarith
  let U := height k L
  let D := vkDen U
  let d := a/D
  let M := d⁻¹+stripBound C U
  have hu : 8*L≤U := height_lower hk hL
  have den : 1≤D := one_le_vkDen (by linarith : 0≤U)
  have dp : 0<d := div_pos ha (by linarith)
  have d8 : d≤1/8 := (div_le_self ha.le den).trans h8
  have hD : D≤L := hW.1.trans ((Real.rpow_le_rpow_of_exponent_le hL (by norm_num [widthPower] : widthPower≤1)).trans_eq (Real.rpow_one L))
  have mu : M≤J*L^3 := by
    have hi : d⁻¹≤a⁻¹*L^3 := by
      rw [show d⁻¹=a⁻¹*D by dsimp [d]; rw [inv_div,mul_comm,div_eq_mul_inv]]
      gcongr
      exact hD.trans (by nlinarith [sq_nonneg (L-1),mul_nonneg (sub_nonneg.mpr hL) (mul_nonneg pos.le pos.le)])
    have hb : stripBound C U ≤ C*L^2*L := by unfold stripBound; gcongr; exact hW.2
    dsimp [M,J]; linarith [show C*L^2*L=C*L^3 by ring]
  have mp : 0≤M := by
    have hl := Real.log_nonneg (by linarith : 1≤U+2)
    dsimp [M,stripBound]; positivity
  have hdL : a*L^δ≤d*L^ζ := by
    rw [show ζ=δ+widthPower by dsimp [δ]; ring,Real.rpow_add pos]
    calc
      _ = (d*D)*L^δ := by dsimp [d]; field_simp [show D≠0 by linarith]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hW.1 (mul_nonneg dp.le (Real.rpow_nonneg pos.le δ))]
  have δ1 : δ≤1 := by dsimp [δ,widthPower]; linarith
  have hpL : L^δ≤L := (Real.rpow_le_rpow_of_exponent_le hL δ1).trans_eq (Real.rpow_one L)
  have horiz : 4+L-U^2/8≤ -(a*L^δ) := by
    have hsq : (8*L)^2≤U^2 := sq_le_sq' (by linarith) hu
    nlinarith [mul_le_mul_of_nonneg_left hpL ha.le,mul_le_mul_of_nonneg_right h8 pos.le,sq_nonneg (L-1)]
  let E := Real.exp (-(a*L^δ))
  have hhor : Real.exp (4+L-U^2/4)≤E := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg U])
  have hlft : Real.exp ((1-d)^2-d*L^ζ)≤Real.exp 1*E := by
    rw [←Real.exp_add]; apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg dp.le (show 0≤1-d by linarith)]
  have h :
      localError a C U (L^ζ) L ≤ K*L^3*E := by
    dsimp only [localError]
    rw [div_le_iff₀ (norm_pos_iff.mpr gauss_ne)]
    have eL := mul_le_mul_of_nonneg_right (mul_le_mul hlft mu mp (by dsimp [E]; positivity)) (Real.sqrt_nonneg Real.pi)
    have eH := mul_le_mul (mul_le_mul hhor mu mp (Real.exp_pos _).le) (by linarith : 1+d≤2) (by positivity) (by dsimp [E]; positivity)
    have eT := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr horiz) hm) (Real.sqrt_nonneg (Real.pi/(1/2)))
    have t3 : 1≤L^3 := one_le_pow₀ hL
    have eqR : K*L^3*E*‖gaussConst‖=(Real.exp 1*J*Real.sqrt Real.pi+4*J+mass*T+1)*L^3*E := by
      dsimp [K]; field_simp [norm_ne_zero_iff.mpr gauss_ne]
    rw [eqR]
    change Real.exp ((1-d)^2-d*L^ζ)*M*Real.sqrt Real.pi + 2*(Real.exp (4+L-U^2/4)*M)*(1+d) +
      Real.exp (4+L-U^2/8)*mass*T ≤ _
    change Real.exp (4+L-U^2/8)*mass*T≤E*mass*T at eT
    have etc : E*mass*T≤E*mass*T*L^3 := by exact le_mul_of_one_le_right (by dsimp [E,T]; positivity) t3
    nlinarith only [eL,eH,eT.trans etc,mul_nonneg (pow_nonneg pos.le 3) (Real.exp_pos (-(a*L^δ))).le]
  apply (mul_le_mul_of_nonneg_left h (mul_nonneg pos.le (Real.exp_pos _).le)).trans
  convert he using 1
  dsimp [E]; rw [sub_eq_add_neg,Real.exp_add]; ring

end MR2016
