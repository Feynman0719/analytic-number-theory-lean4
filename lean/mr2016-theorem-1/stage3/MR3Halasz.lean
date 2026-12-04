import MR3Convolution
import MR3BoundedDistance

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
namespace MR2016

lemma minDistance_nonneg (X t T : ℝ) (hT : 0≤T) (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) :
    0 ≤ minDistance X f t T := by
  obtain ⟨v,_,h⟩ := minDistance_attained X f t T hT
  rw [h]; exact primeDistance_nonneg _ _ _ (fun p _ => hf p)

private lemma min_mono_cutoff {X Y : ℝ} (xp : 0<X) (xy : X≤Y) (t T : ℝ) (hT : 0≤T) (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) :
    minDistance X f t T ≤ minDistance Y f t T := by
  obtain ⟨v,hv,eq⟩ := minDistance_attained Y f t T hT
  rw [eq]
  apply le_trans (csInf_le (s := (fun w => primeDistance X f (t+w)) '' Icc (-T) T)
    ⟨0,fun _ ⟨w,_,e⟩ => e ▸ primeDistance_nonneg _ _ _ (fun p _ => hf p)⟩ ⟨v,hv,rfl⟩)
  unfold primeDistance
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp; obtain ⟨pp,px⟩ := (distance_primes xp).mp hp
    exact (distance_primes (xp.trans_le xy)).mpr ⟨pp,px.trans xy⟩
  · intro p _ _
    apply mul_nonneg (by positivity)
    have e := mul_le_mul (hf p) (Real.abs_cos_le_one ((t+v)*Real.log p)) (abs_nonneg _) (by norm_num)
    rw [←abs_mul,one_mul] at e
    linarith [le_abs_self (f p*Real.cos ((t+v)*Real.log p))]

lemma decay_anti {a b : ℝ} (ha : 0≤a) (h : a≤b) :
    (1+b)*Real.exp (-b) ≤ (1+a)*Real.exp (-a) := by
  have e := Real.add_one_le_exp (b-a)
  have p : 1+b ≤ (1+a)*Real.exp (b-a) := by
    nlinarith only [mul_le_mul_of_nonneg_left e (show 0≤1+a by linarith),mul_nonneg ha (sub_nonneg.mpr h)]
  apply (mul_le_mul_of_nonneg_right p (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,←Real.exp_add]; congr 2; ring

private lemma range_vs_closed (N : ℕ) (t : ℝ) (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) :
    ‖prefixAt f t N‖ ≤ ‖positiveSum f t N‖+2 := by
  let g := twistedTerm f t
  have eq : prefixAt f t N+g N=g 0+positiveSum f t N := by
    unfold prefixAt positiveSum; rw [Nat.floor_natCast,←Finset.sum_range_succ]
    rw [Finset.range_eq_Ico,Finset.Ico_add_one_right_eq_Icc,←Finset.add_sum_Ioc_eq_sum_Icc (f := g) (Nat.zero_le N)]
  have e : prefixAt f t N=g 0+positiveSum f t N-g N := by rw [←eq]; ring
  have b (n : ℕ) : ‖g n‖≤1 := by simpa [g,twistedTerm,norm_mul,phase_norm,Real.norm_eq_abs] using hf n
  rw [e]; linarith [norm_sub_le (g 0+positiveSum f t N) (g N),norm_add_le (g 0) (positiveSum f t N),b 0,b N]

/-- Pointwise Halász estimate for the original sharp cumulative sum including the index convention of Abel summation. -/
theorem halasz_prefix : ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ), 1≤N → 2≤Real.log N → ∀ (t T : ℝ), 1≤T →
    ∀ f : ℕ → ℝ, RealMultiplicative f → (∀ n, |f n|≤1) →
    let L := Real.log N
    let M := minDistance N f t (2*T)
    L*‖prefixAt f t N‖ ≤ C*N*(L*(1+M)*Real.exp (-M)+L/T+1+Real.log L) := by
  obtain ⟨A,ap,conv⟩ := multiplicative_prefix_convolution
  obtain ⟨B,D,bp,dp,avg⟩ := mangoldt_prefix_average
  obtain ⟨E,ep,mean⟩ := halasz_log_mean
  refine ⟨B*E+B+D+A+2,by positivity,?_⟩
  intro N hN hL t T ht f fm hf
  have nr : 1≤(N:ℝ) := by exact_mod_cast hN
  have np : 0<(N:ℝ) := by linarith
  let L := Real.log N
  let M := minDistance N f t (2*T)
  let Z := L*(1+M)*Real.exp (-M)+L/T+1+Real.log L
  have lp : 0<L := by dsimp [L]; linarith
  have mp : 0≤M := minDistance_nonneg _ _ _ (by linarith) _ hf
  have z1 : 1≤Z := by
    dsimp [Z]; linarith [mul_nonneg (mul_nonneg lp.le (show 0≤1+M by linarith)) (Real.exp_pos (-M)).le,
      div_nonneg lp.le (show 0≤T by linarith),Real.log_nonneg (show 1≤L by dsimp [L]; linarith)]
  have d := conv N hN t f fm hf
  have u := avg N hN t f hf
  have v := hyperbolic_integral N t nr f hf
  have m := mean N hL np f fm hf t T ht
  change _≤E*Z at m
  have w := range_vs_closed N t f hf
  have ln : L≤N := Real.log_le_self np.le
  have z := mul_le_mul_of_nonneg_left z1 np.le
  have c := mul_le_mul_of_nonneg_left (add_le_add m (le_refl (1:ℝ))) np.le
  have k := mul_le_mul_of_nonneg_left (v.trans c) bp.le
  change L*‖prefixAt f t N‖≤(B*E+B+D+A+2)*N*Z
  nlinarith only [d,u,k,mul_le_mul_of_nonneg_left w lp.le,ln,z,
    mul_le_mul_of_nonneg_left z bp.le,mul_le_mul_of_nonneg_left z dp.le,mul_le_mul_of_nonneg_left z ap.le]

/-- Corrected MR §3 Lemma 1 at σ = 1; the implicit constant is independent of the height and of f. -/
theorem corrected_lemma_one : correctedLemmaOne := by
  obtain ⟨C,cp,core⟩ := halasz_prefix
  refine ⟨18*C+6,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 3,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with X hx hL hl
  intro f fm hf t T hT
  let L := Real.log X
  let M := minDistance X f t T
  let F := halaszFactor L M T
  have xp : 0<X := by linarith
  have lp : 0<L := by dsimp [L]; linarith
  have l1 : 1≤Real.log L := hl
  have tp : 0<T := by linarith
  have mp : 0≤M := minDistance_nonneg X t T tp.le f hf
  have w0 : 0≤(1+M)*Real.exp (-M) := mul_nonneg (by linarith) (Real.exp_pos _).le
  have err := div_nonneg (by linarith : 0≤Real.log L) lp.le
  have ti : 0≤1/T := by positivity
  have fp : 0≤F := by dsimp [F,halaszFactor]; linarith
  by_cases large : 2≤T
  · obtain ⟨N,hN,ab⟩ := dyadic_prefix_reduction X t (by linarith) f
    have xn : X≤(N:ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast (Finset.mem_Icc.mp hN).1)
    have nx : (N:ℝ)≤3*X := by
      have i : (N:ℝ) ≤ (⌊2*X⌋₊:ℝ)+1 := by exact_mod_cast (Finset.mem_Icc.mp hN).2
      linarith [Nat.floor_le (show 0≤2*X by positivity)]
    let l := Real.log N
    let m := minDistance N f t T
    have lower : L≤l := Real.log_le_log xp xn
    have upper : l≤2*L := by
      apply (Real.log_le_log (xp.trans_le xn) nx).trans
      rw [Real.log_mul (by norm_num) xp.ne']
      dsimp only [L]; linarith [Real.log_le_self (by norm_num : (0:ℝ)≤3)]
    have ld : Real.log l ≤ 2*Real.log L := by
      apply (Real.log_le_log (lp.trans_le lower) upper).trans
      rw [Real.log_mul (by norm_num) lp.ne']
      linarith [Real.log_two_lt_d9]
    have ma := min_mono_cutoff xp xn t T tp.le f hf
    have decay := decay_anti mp ma
    change (1+m)*Real.exp (-m)≤(1+M)*Real.exp (-M) at decay
    have h := core N (by exact_mod_cast (show 1≤(N:ℝ) by linarith)) (by change 2≤l; dsimp [L] at lower; linarith)
      t (T/2) (by linarith) f fm hf
    rw [show 2*(T/2)=T by ring] at h
    change l*_≤C*N*(l*(1+m)*Real.exp (-m)+l/(T/2)+1+Real.log l) at h
    have normed : l*(1+m)*Real.exp (-m)+l/(T/2)+1+Real.log l ≤ 3*l*F := by
      have ll : 1≤l/L := (one_le_div lp).mpr lower
      have ratio : Real.log L ≤ l*(Real.log L/L) := by
        rw [←mul_div_assoc,le_div_iff₀ lp,mul_comm (Real.log L)]; exact mul_le_mul_of_nonneg_right lower (by linarith)
      have lpos := lp.trans_le lower
      dsimp [F,halaszFactor]
      rw [show l/(T/2)=2*(l*(1/T)) by ring]
      nlinarith only [mul_le_mul_of_nonneg_left decay lpos.le,mul_nonneg lpos.le w0,
        mul_nonneg lpos.le ti,ratio,l1,ld]
    have pp : ‖prefixAt f t N‖≤3*C*N*F := by
      apply (le_of_mul_le_mul_left (a := l) (by
        calc
          l*_ ≤ _ := h
          _ ≤ _ := mul_le_mul_of_nonneg_left normed (by positivity : 0≤C*N)
          _ = l*(3*C*N*F) := by ring) (lp.trans_le lower))
    change ‖dyadicF X t f‖ ≤ (18*C+6)*F
    apply (ab.trans (mul_le_mul_of_nonneg_left pp (by positivity))).trans
    calc
      _ ≤ (2/X)*(3*C*(3*X)*F) := by gcongr
      _ = 18*C*F := by field_simp; ring
      _ ≤ _ := by nlinarith
  · have bound := dyadicF_trivial X t (by linarith) f hf
    have j : 1/2≤1/T := by gcongr; linarith
    have z : 1/2≤F := by dsimp [F,halaszFactor]; linarith
    change ‖dyadicF X t f‖ ≤ (18*C+6)*F
    nlinarith [mul_nonneg cp.le fp]
end MR2016
