import MR5BlockChoice
import MR5RelativeMain

noncomputable section
set_option autoImplicit false
open Filter
namespace MR2016

def chosenQLog (L v : ℝ) := min ((19/20:ℝ)*v) (Real.sqrt L)
def chosenPLog (u δ : ℝ) := max ((7/25:ℝ)*δ*u) (6000*Real.log u+1)

lemma power_absorption {p q : ℝ} (pq : p<q) (c : ℝ) : ∀ᶠ L : ℝ in atTop,c*L^p≤L^q := by
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop (sub_pos.mpr pq)).eventually_ge_atTop c] with L h v
  have lp : 0<L := by linarith
  rw [show q=(q-p)+p by ring,Real.rpow_add lp]
  exact mul_le_mul_of_nonneg_right v (Real.rpow_nonneg lp.le _)

lemma log_absorption {p : ℝ} (pp : 0<p) {c : ℝ} (cp : 0<c) :
    ∀ᶠ L : ℝ in atTop,Real.log L≤c*L^p := by
  have b := (isLittleO_log_rpow_atTop pp).bound cp
  filter_upwards [b,eventually_ge_atTop (1:ℝ)] with L h L1
  simpa only [Real.norm_of_nonneg (Real.log_nonneg L1),Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans L1) p)] using h

/-- A single upper bound for the omitted density, whether the first block
is capped by h^(19/20) or by exp(sqrt(log X)). -/
lemma capped_parameter_bounds (l₀ : ℝ) :
    ∃ H₀ : ℝ, 4≤H₀ ∧ ∀ᶠ X : ℝ in atTop,∀ h δ : ℝ, H₀≤h →
      (Real.log X)^(-(1/100):ℝ)≤δ → δ≤3 →
      let L := Real.log X
      let v := Real.log h
      let u := chosenQLog L v
      let l := chosenPLog u δ
      64≤u ∧ max 60000 l₀≤l ∧ l≤u ∧ 6000*Real.log u+1≤l ∧
      Real.exp u/h≤1/v^2 ∧ 1/h≤1/v^2 ∧ 1≤Real.log v ∧
      l/u≤(7/25:ℝ)*δ+6500*Real.log v/v ∧
      u^((1:ℝ)/3)/(Real.exp l)^((4:ℝ)/25) ≤
        v^((1:ℝ)/3)/h^(δ/25)+L^(-(1/50):ℝ) := by
  have upper : ∀ᶠ u : ℝ in atTop, 6000*Real.log u+1≤u := by
    filter_upwards [log_absorption (p := 1) (by norm_num) (c := 1/12000) (by norm_num),
      eventually_ge_atTop (2:ℝ)] with u b u2
    rw [Real.rpow_one] at b; linarith
  obtain ⟨U,hU⟩ := eventually_atTop.mp upper
  let M := max (max U 64) (Real.exp (max 60000 l₀))
  have vlim : Tendsto (fun v : ℝ => (19/20:ℝ)*v) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have vh : ∀ᶠ v : ℝ in atTop, M≤(19/20:ℝ)*v ∧ 1≤Real.log v ∧ 2*Real.log v≤v/20 ∧ 1≤v := by
    filter_upwards [vlim.eventually_ge_atTop M,Real.tendsto_log_atTop.eventually_ge_atTop 1,
      log_absorption (p := 1) (by norm_num) (c := 1/40) (by norm_num),eventually_ge_atTop (1:ℝ)] with v m a b c
    rw [Real.rpow_one] at b; exact ⟨m,a,by linarith,c⟩
  obtain ⟨H,hH⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually vh)
  refine ⟨max 4 H,le_max_left ..,?_⟩
  have low := log_absorption (p := (49:ℝ)/100) (by norm_num) (c := 1/60000) (by norm_num)
  filter_upwards [(Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop M,
    Real.tendsto_log_atTop.eventually low,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<49/100)).comp Real.tendsto_log_atTop).eventually_ge_atTop 10]
    with X cap lg big power
  intro h δ hb ds du L v u l
  obtain ⟨hm,l1,ln,v1⟩ := hH h ((le_max_right _ _).trans hb)
  have hp : 0<h := by linarith [le_max_left 4 H]
  change M≤19/20*v at hm; change M≤Real.sqrt L at cap
  change 1≤Real.log v at l1; change 2*Real.log v≤v/20 at ln; change 1≤v at v1
  change 1≤L at big; change Real.log L≤1/60000*L^((49:ℝ)/100) at lg
  change 10≤L^((49:ℝ)/100) at power
  have vp : 0<v := by linarith
  have lp : 0<L := by linarith
  have dp : 0<δ := (Real.rpow_pos_of_pos lp _).trans_le ds
  have um : M≤u := le_min hm cap
  have uu : 64≤u := ((le_max_right U 64).trans (le_max_left _ _)).trans um
  have up : 0<u := by linarith
  have uv : u≤v := (min_le_left ..).trans (by linarith)
  have ak : max 60000 l₀≤Real.log u := (Real.le_log_iff_exp_le up).mpr ((le_max_right _ _).trans um)
  have mx := le_max_left (7/25*δ*u) (6000*Real.log u+1)
  have ml := le_max_right (7/25*δ*u) (6000*Real.log u+1)
  change _≤l at mx ml
  have pu : l≤u := max_le (by nlinarith only [mul_le_mul_of_nonneg_right du up.le,up]) (hU _ (((le_max_left _ _).trans (le_max_left _ _)).trans um))
  have he : Real.exp u/h≤1/v^2 := by
    have ue := min_le_left ((19/20:ℝ)*v) (Real.sqrt L)
    have e : u+2*Real.log v≤v := by change u≤_ at ue; linarith
    have b := Real.exp_le_exp.mpr e
    rw [Real.exp_add,show 2*Real.log v=Real.log (v^2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (sq_pos_of_pos vp)] at b
    change _≤Real.exp (Real.log h) at b; rw [Real.exp_log hp] at b
    exact (div_le_div_iff₀ hp (sq_pos_of_pos vp)).mpr (by linarith)
  have first : 1/h≤1/v^2 := (div_le_div_of_nonneg_right (Real.one_le_exp up.le) hp.le).trans he
  have g := Real.log_nonneg (by linarith : 1≤u)
  have ll : max 60000 l₀≤l := by linarith
  refine ⟨uu,ll,pu,ml,he,first,l1,?_,?_⟩
  · dsimp only [l,chosenPLog]; rw [←max_div_div_right up.le]
    apply max_le
    · rw [mul_div_cancel_right₀ _ up.ne']; linarith [show 0≤6500*Real.log v/v by positivity]
    · by_cases active : (19/20:ℝ)*v≤Real.sqrt L
      · have e : u=(19/20:ℝ)*v := min_eq_left active
        have b := Real.log_le_log up uv
        rw [e] at b
        have cmp : (6000*Real.log u+1)/u≤6500*Real.log v/v := by rw [div_le_div_iff₀ up vp,e]; nlinarith [mul_le_mul_of_nonneg_right b vp.le,mul_le_mul_of_nonneg_right l1 vp.le]
        linarith
      · have e : u=Real.sqrt L := min_eq_right (le_of_not_ge active)
        have lu : Real.log u≤Real.log L := Real.log_le_log up (e ▸ (by nlinarith only [Real.sq_sqrt lp.le,big,Real.sqrt_nonneg L] : Real.sqrt L≤L))
        have id : L^(-(1/100):ℝ)*Real.sqrt L=L^((49:ℝ)/100) := by rw [Real.sqrt_eq_rpow,←Real.rpow_add lp]; norm_num
        have p := mul_le_mul_of_nonneg_right ds up.le
        change L^(-(1/100):ℝ)*u≤δ*u at p; rw [e,id] at p
        have b : (6000*Real.log u+1)/u≤7/25*δ := by rw [div_le_iff₀ up]; rw [e] at lu ⊢; linarith only [lu,lg,power,p]
        linarith [show 0≤6500*Real.log v/v by positivity]
  · have id : (Real.exp l)^((4:ℝ)/25)=Real.exp (4/25*l) := by rw [Real.rpow_def_of_pos (Real.exp_pos l),Real.log_exp]; congr 1; ring
    rw [id]
    by_cases active : (19/20:ℝ)*v≤Real.sqrt L
    · have e : u=(19/20:ℝ)*v := min_eq_left active
      have comp : h^(δ/25)≤Real.exp (4/25*l) := by
        rw [Real.rpow_def_of_pos hp]; apply Real.exp_le_exp.mpr; change v*(δ/25)≤_
        rw [e] at mx; nlinarith only [mx,mul_nonneg dp.le vp.le]
      exact (div_le_div₀ (Real.rpow_nonneg vp.le _) (Real.rpow_le_rpow up.le uv (by norm_num)) (Real.rpow_pos_of_pos hp _) comp).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg lp.le _))
    · have e : u=Real.sqrt L := min_eq_right (le_of_not_ge active)
      have id : L^(-(1/100):ℝ)*Real.sqrt L=L^((49:ℝ)/100) := by rw [Real.sqrt_eq_rpow,←Real.rpow_add lp]; norm_num
      have p := mul_le_mul_of_nonneg_right ds up.le
      change L^(-(1/100):ℝ)*u≤δ*u at p; rw [e,id] at p
      have low : L^((1:ℝ)/6+1/50)≤Real.exp (4/25*l) := by
        rw [Real.rpow_def_of_pos lp]; apply Real.exp_le_exp.mpr
        rw [e] at mx; linarith only [mx,p,lg,power]
      have ratio : u^((1:ℝ)/3)/Real.exp (4/25*l)≤L^(-(1/50):ℝ) := by
        rw [e,Real.sqrt_eq_rpow,←Real.rpow_mul lp.le,show (1/2:ℝ)*(1/3)=1/6 by norm_num]
        rw [Real.rpow_neg lp.le,←one_div,div_le_div_iff₀ (Real.exp_pos _) (Real.rpow_pos_of_pos lp _),one_mul,←Real.rpow_add lp]
        exact low
      linarith only [ratio,show 0≤v^((1:ℝ)/3)/h^(δ/25) by positivity]
end MR2016
