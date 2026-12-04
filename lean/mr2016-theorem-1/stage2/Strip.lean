import DiscBound
import VkGrowthPow
import ClassicalRegion
noncomputable section
set_option autoImplicit false
open Complex Metric Set
open ShortPrimes
namespace MR2016

/-- Euclidean separation variant of control-storage's ZetaDisc.completed_disc_bound.
The proof below adapts the archived disc normalization; horizontal separation suffices,
including at height zero, since the pole is removed in riemannZeta₁. -/
private theorem disc_estimate (b : ℝ) (hb : 27/20≤b) (ub : b≤3) :
    ∃ C : ℝ, 0<C ∧ ∀ (t d : ℝ) (s : ℂ), 0<d → d≤1 →
    s.im=t → |s.re-b|≤(3/4)*(23/20) →
    (∀ p : ℂ, riemannZeta p=0 → d≤‖s-p‖) →
    ‖logDeriv riemannZeta₁ s‖ ≤ C*(1+Real.log (|t|+2))/d := by
  obtain ⟨B,hB,base⟩ := inverse_series_lower b (by linarith)
  let A := 42*(B+1)
  let L := Real.log (4*A*9)
  let Q := 120+1/Real.log (7/6)
  have ap : 1≤A := by dsimp [A]; linarith
  have lp : 0≤L := Real.log_nonneg (by dsimp [A]; nlinarith)
  have qp : 0<Q := by dsimp [Q]; positivity
  refine ⟨2*Q*(L+2),by positivity,?_⟩
  intro t d s hd ud si sr gap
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
    have z := le_trans (le_abs_self (c-1).re) (abs_re_le_norm (c-1))
    simp only [sub_re,cr,one_re] at z
    simp only [F,g,mul_zero,add_zero,gc,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0≤B+1)]
    calc
      (1:ℝ)/4 ≤ (1/4)*(B*‖riemannZeta c‖) := by linarith
      _ ≤ ‖c-1‖ * (B*‖riemannZeta c‖) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (B+1)*(‖c-1‖*‖riemannZeta c‖) := by nlinarith [mul_nonneg (norm_nonneg (c-1)) (norm_nonneg (riemannZeta c))]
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
    have a := gap _ zh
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
  have pos : 0 < |t|+2 := by linarith [abs_nonneg t]
  have L2 := Real.log_nonneg (by linarith [abs_nonneg t] : 1≤|t|+2)
  have mono : Real.log (4*M)≤L+2*Real.log (|t|+2) := by
    have z := Real.log_le_log (by dsimp [M]; positivity : 0<4*M)
      (show 4*M≤(4*A*9)*(|t|+2)^2 by dsimp [M]; nlinarith [mul_nonneg (by linarith : 0≤A) (by nlinarith [abs_nonneg t,sq_nonneg |t|] : 0≤9*(|t|+2)^2-(6+|t|)^2)])
    rwa [Real.log_mul (x := 4*A*9) (by positivity) (by positivity),Real.log_pow] at z
  have mulQ := mul_le_mul q (mono.trans (show L+2*Real.log (|t|+2)≤(L+2)*(1+Real.log (|t|+2)) by nlinarith [mul_nonneg lp L2]))
    (Real.log_nonneg (by linarith : 1≤4*M)) qp.le
  rw [le_div_iff₀ hd]
  nlinarith [mul_le_mul_of_nonneg_right actual hd.le, mul_nonneg (norm_nonneg (logDeriv riemannZeta₁ s)) hd.le]
/-- Regularized reciprocal VK width, monotone in the height budget. -/
def vkDen (U : ℝ) : ℝ :=
  (1 + Real.log (U+4))^((3:ℝ)/4) * (1 + Real.log (1 + Real.log (U+4)))^3

lemma one_le_vkDen {U : ℝ} (hU : 0 ≤ U) : 1 ≤ vkDen U := by
  have h := Real.log_nonneg (by linarith : 1 ≤ U+4)
  have h' := Real.log_nonneg (by linarith : 1 ≤ 1+Real.log (U+4))
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by linarith) (by norm_num))
    (one_le_pow₀ (by linarith) : 1 ≤ (1+Real.log (1+Real.log (U+4)))^3)

theorem vk_zero_gap : ∃ a : ℝ, 0 < a ∧ a ≤ 1/8 ∧
    ∀ U : ℝ, 0 ≤ U → ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≤ U+1 →
      ρ.re ≤ 1 - 2*a/vkDen U := by
  obtain ⟨c,T,hc,hT,vk⟩ := Salt.Vk.zeta_zero_free_region_pow
  obtain ⟨b,hb,old⟩ := ShortPrimes.ClassicalRegion.zeta_zero_free_region
  have hL := Real.log_pos (by linarith : 1 < T+2)
  let a := min (1/8 : ℝ) (min (c/2) (b/(2*Real.log (T+2))))
  have ha : 0 < a := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ha8 : a ≤ 1/8 := min_le_left _ _
  refine ⟨a,ha,ha8,?_⟩
  intro U hU ρ hz hγ
  have hden := one_le_vkDen hU
  have hs : 2*a/vkDen U ≤ 2*a := div_le_self (by positivity) hden
  by_cases hβ : 1/2 ≤ ρ.re
  · by_cases high : T ≤ |ρ.im|
    · have hg : 1 < Real.log |ρ.im| :=
        (Real.lt_log_iff_exp_lt (by linarith : 0 < |ρ.im|)).mpr
          (by linarith [Real.exp_one_lt_d9])
      have h1 := Real.log_le_log (by linarith : 0 < |ρ.im|) (by linarith : |ρ.im| ≤ U+4)
      have h2 := Real.log_le_log (by linarith : 0 < Real.log |ρ.im|)
        (by linarith : Real.log |ρ.im| ≤ 1+Real.log (U+4))
      have hcmp : Real.log |ρ.im| ^ ((3:ℝ)/4) * Real.log (Real.log |ρ.im|)^3 ≤ vkDen U := by
        unfold vkDen
        have hg0 := (Real.log_pos hg).le
        have hU0 := Real.log_nonneg (by linarith : 1 ≤ U+4)
        exact mul_le_mul (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
          (pow_le_pow_left₀ hg0 (by linarith) 3) (pow_nonneg hg0 _)
          (Real.rpow_nonneg (by linarith) _)
      have hdr : 0 < Real.log |ρ.im| ^ ((3:ℝ)/4) * Real.log (Real.log |ρ.im|)^3 :=
        mul_pos (Real.rpow_pos_of_pos (by linarith) _) (pow_pos (Real.log_pos hg) _)
      have hca : a ≤ c/2 := (min_le_right _ _).trans (min_le_left _ _)
      exact (vk ρ hz high).trans (sub_le_sub_left (div_le_div₀ hc.le (by linarith) hdr hcmp) 1)
    · have hγlog := Real.log_le_log (by positivity : 0 < |ρ.im|+2) (by linarith : |ρ.im|+2 ≤ T+2)
      have hba : a ≤ b/(2*Real.log (T+2)) := (min_le_right _ _).trans (min_le_right _ _)
      have hba' := (le_div_iff₀ (by positivity)).mp hba
      have hd : 2*a ≤ b/Real.log (|ρ.im|+2) := by
        apply (le_div_iff₀ (Real.log_pos (by linarith [abs_nonneg ρ.im]))).mpr
        nlinarith [mul_le_mul_of_nonneg_left hγlog ha.le]
      exact (old hz hβ).trans (sub_le_sub_left (hs.trans hd) 1)
  · linarith

theorem vk_regular_strip : ∃ a C : ℝ, 0 < a ∧ a ≤ 1/8 ∧ 0 < C ∧
    ∀ U : ℝ, 0 ≤ U → ∀ s : ℂ, |s.im| ≤ U →
      1-a/vkDen U ≤ s.re → s.re ≤ 2 →
      riemannZeta₁ s ≠ 0 ∧ ‖logDeriv riemannZeta₁ s‖ ≤
        C * (1+Real.log (U+2)) * vkDen U := by
  obtain ⟨a,ha,ha8,zeros⟩ := vk_zero_gap
  obtain ⟨K,hK,disc⟩ := disc_estimate (3/2) (by norm_num) (by norm_num)
  refine ⟨a,K/a,ha,ha8,by positivity,?_⟩
  intro U hU s him hlo hhi
  let d := a/vkDen U
  have hd0 : 0 < vkDen U := lt_of_lt_of_le zero_lt_one (one_le_vkDen hU)
  have hd : 0 < d := div_pos ha hd0
  have hda : d ≤ a := div_le_self ha.le (one_le_vkDen hU)
  have sep (p : ℂ) (hp : riemannZeta p = 0) : d ≤ ‖s-p‖ := by
    by_contra! h
    have hi := (abs_im_le_norm (s-p)).trans_lt h
    rw [sub_im,abs_lt] at hi
    have hpU : |p.im| ≤ U+1 := abs_le.mpr (by
      obtain ⟨lo,up⟩ := abs_le.mp him
      constructor <;> linarith)
    have hi' := zeros U hU p hp hpU
    have hr := (le_abs_self (s-p).re).trans_lt ((abs_re_le_norm _).trans_lt h)
    rw [sub_re] at hr
    dsimp [d] at hr
    linarith [show 2*a/vkDen U = 2*(a/vkDen U) by ring]
  constructor
  · intro hz
    have hn : s ≠ 1 := by intro he; simp [he,riemannZeta₁_one] at hz
    have h := sep s (by rw [riemannZeta_eq_inv_sub_mul hn,hz,mul_zero])
    simp at h
    linarith
  · have he := disc s.im d s hd (by linarith) rfl
          (abs_le.mpr (by change 1-d ≤ s.re at hlo; constructor <;> linarith)) sep
    have hl := Real.log_le_log (by positivity : 0 < |s.im|+2) (by linarith : |s.im|+2 ≤ U+2)
    calc
      _ ≤ K*(1+Real.log (|s.im|+2))/d := he
      _ ≤ K*(1+Real.log (U+2))/d := by gcongr
      _ = _ := by dsimp [d]; field_simp

end MR2016
