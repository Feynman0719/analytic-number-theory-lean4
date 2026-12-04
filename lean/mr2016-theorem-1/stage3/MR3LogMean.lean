import MR3PrefixBand

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory
namespace MR2016

lemma prefix_unit_bound (X t : ℝ) (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) (x : ℝ) :
    Real.exp (-x)*‖plainPrefix X t f x‖≤1 := by
  let S := (Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ => Real.log n<x
  have sub : S ⊆ Finset.Ioc 0 ⌊Real.exp x⌋₊ := by
    intro n hn
    obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hn
    have np : 0<n := (Finset.mem_Icc.mp hs).1
    refine Finset.mem_Ioc.mpr ⟨np,Nat.le_floor ?_⟩
    rw [←Real.exp_log (Nat.cast_pos.mpr np)]
    exact Real.exp_le_exp.mpr hp.le
  have b : ‖plainPrefix X t f x‖≤Real.exp x := by
    unfold plainPrefix; rw [←Finset.sum_filter]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _n ∈ S, (1:ℝ) := Finset.sum_le_sum fun n _ => by simpa [twistedTerm,norm_mul,phase_norm,Real.norm_eq_abs] using hf n
      _ = (S.card:ℝ) := by simp
      _ ≤ (⌊Real.exp x⌋₊:ℝ) := by exact_mod_cast (Finset.card_le_card sub).trans_eq (by simp)
      _ ≤ _ := Nat.floor_le (Real.exp_pos _).le
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  exact b

/-- Sum the scale estimates before returning to an individual multiplicative sum. -/
theorem halasz_log_mean : ∃ K : ℝ, 0<K ∧ ∀ X : ℝ, 2≤Real.log X → 0<X →
    ∀ f : ℕ → ℝ, RealMultiplicative f → (∀ n, |f n|≤1) → ∀ t T : ℝ, 1≤T →
    let L := Real.log X
    let M := minDistance X f t (2*T)
    (∫ x in Ioc 0 L, Real.exp (-x)*‖plainPrefix X t f x‖) ≤
      K*(L*(1+M)*Real.exp (-M)+L/T+1+Real.log L) := by
  obtain ⟨C,K,hC,hK,H⟩ := prefix_band_bound
  let q := Real.log 2
  have qp : 0<q := Real.log_pos (by norm_num)
  let const := 4+K*(C/q+1/q+2*C/Real.pi+2)
  refine ⟨const,by dsimp [const]; positivity,?_⟩
  intro X hX xp f fm hf t T hT
  let L := Real.log X
  let M := minDistance X f t (2*T)
  let W := L*Real.exp (-M)
  let s := fun i : ℕ => L/(2:ℝ)^i
  let F := fun x : ℝ => Real.exp (-x)*‖plainPrefix X t f x‖
  have fmeas : Measurable (plainPrefix X t f) := by
    apply Finset.measurable_fun_sum; intro n _
    exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have fi (u v : ℝ) : IntegrableOn F (Ioc u v) := by
    apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne (by apply Measurable.aestronglyMeasurable; dsimp [F]; fun_prop)
    exact .of_forall fun x => by
      rw [Real.norm_of_nonneg (show 0≤F x by dsimp [F]; positivity)]
      exact prefix_unit_bound X t f hf x
  have lp : 0<L := by dsimp [L]; linarith
  have tp : 0<T := by linarith
  have wp : 0<W := by dsimp [W]; positivity
  obtain ⟨z,_,hz⟩ := minDistance_attained X f t (2*T) (by positivity)
  have mp : 0≤M := by dsimp only [M]; rw [hz]; apply primeDistance_nonneg; exact fun p _ => hf p
  have ls : 0≤Real.log L := Real.log_nonneg (by dsimp [L]; linarith)
  let n := ⌊min M (Real.log L)/q⌋₊
  have frac : 0 ≤ min M (Real.log L)/q := div_nonneg (le_min mp ls) qp.le
  have low : (n:ℝ)*q ≤ min M (Real.log L) := (le_div_iff₀ qp).mp (Nat.floor_le frac)
  have high : min M (Real.log L) < ((n:ℝ)+1)*q := (div_lt_iff₀ qp).mp (Nat.lt_floor_add_one _)
  have expq (i : ℕ) : Real.exp ((i:ℝ)*q)=(2:ℝ)^i := by rw [mul_comm,←Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.rpow_natCast]
  have snp (i : ℕ) : 0<s i := by dsimp [s]; positivity
  have ss (i : ℕ) : s (i+1)=s i/2 := by dsimp [s]; rw [pow_succ]; ring
  have sn1 : 1≤ s n := by
    rw [show s n=L/(2:ℝ)^n from rfl,le_div_iff₀ (by positivity),one_mul,←expq,←Real.exp_log lp]
    exact Real.exp_le_exp.mpr (low.trans (min_le_right ..))
  have stop : s n ≤ 2*(1+W) := by
    have ex := (Real.exp_lt_exp.mpr high).le
    rw [add_mul,one_mul,Real.exp_add,expq,show Real.exp q = 2 from Real.exp_log (by norm_num)] at ex
    rcases le_total M (Real.log L) with hm|hm
    · rw [min_eq_left hm] at ex
      dsimp [s,W]; rw [div_le_iff₀ (by positivity),Real.exp_neg]
      have v : L≤ 2*(L/(Real.exp M))*(2:ℝ)^n := by
        rw [div_eq_mul_inv]
        calc
          _ = L*((Real.exp M)⁻¹*Real.exp M) := by field_simp
          _ ≤ L*((Real.exp M)⁻¹*((2:ℝ)^n*2)) := by gcongr
          _ = _ := by ring
      rw [div_eq_mul_inv] at v
      nlinarith only [v,show 0≤(2:ℝ)^n by positivity]
    · rw [min_eq_right hm,Real.exp_log lp] at ex
      dsimp [s]; rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg wp.le (show 0≤(2:ℝ)^n by positivity)]
  have sm {i j : ℕ} (h : i≤j) : s j≤ s i := div_le_div_of_nonneg_left lp.le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  have sl (i : ℕ) : s i≤L := by simpa [s] using sm (Nat.zero_le i)
  have cut (j : ℕ) (hj : j≤n) :
      (∫ x in Ioc (s j) L, F x) ≤ K*((j:ℝ)*(C*W+1)
        +(2*C*L/(Real.pi*T))*(1/s j-1/L)+2*(L-s j)/T) := by
    induction j with
    | zero => simp [s]
    | succ i ih =>
      have si := sn1.trans (sm (show i≤n by omega))
      have prev := ih (by omega)
      have band := H X hX xp f fm hf t T (s i) hT si (sl i)
      change (∫ x in Ioc (s i/2) (s i), F x) ≤ _ at band
      rw [←ss] at band
      rw [←Ioc_union_Ioc_eq_Ioc (sm (Nat.le_succ i)) (sl i),setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (fi _ _) (fi _ _)]
      apply (add_le_add band prev).trans_eq
      change K*(C*L*(Real.exp (-M)+2/(s i*(Real.pi*T)))+1+s i/T)+_=_
      rw [ss,Nat.cast_succ]; dsimp only [W]
      field_simp [qp.ne',lp.ne',tp.ne',(snp i).ne',Real.pi_ne_zero]; ring
  have bot : (∫ x in Ioc 0 (s n), F x)≤ s n := by
    apply (integral_mono ((fi _ _)) (integrableOn_const (C := (1:ℝ)) measure_Ioc_lt_top.ne) (prefix_unit_bound X t f hf)).trans_eq
    rw [setIntegral_const,Real.volume_real_Ioc_of_le (snp n).le]; simp
  have top := cut n le_rfl
  change (∫ x in Ioc 0 L, F x) ≤ const*(L*(1+M)*Real.exp (-M)+L/T+1+Real.log L)
  rw [←Ioc_union_Ioc_eq_Ioc (snp n).le (sl n),setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (fi _ _) (fi _ _)]
  apply (add_le_add (bot.trans stop) top).trans
  let Z := W*(1+M)+L/T+1+Real.log L
  have z0 : 0≤Z := by dsimp [Z]; positivity
  have mw : W*(1+M)≤Z := by dsimp [Z]; linarith [show 0≤L/T by positivity]
  have lz : Real.log L≤Z := by dsimp [Z]; linarith [mul_nonneg wp.le (by linarith : 0≤1+M),show 0≤L/T by positivity]
  have ltZ : L/T≤Z := by dsimp [Z]; linarith [mul_nonneg wp.le (by linarith : 0≤1+M)]
  have small : 2*(1+W)≤4*Z := by
    dsimp [Z]; nlinarith only [mp,mul_nonneg wp.le mp,wp.le,ls,show 0≤L/T by positivity]
  have count₁ := (le_div_iff₀ qp).mpr (low.trans (min_le_left M (Real.log L)))
  have count₂ := (le_div_iff₀ qp).mpr (low.trans (min_le_right M (Real.log L)))
  have nw : (n:ℝ)*(C*W)≤(C/q)*Z := by
    calc
      _ ≤ (M/q)*(C*W) := mul_le_mul_of_nonneg_right count₁ (by positivity)
      _ = (C/q)*(W*M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [mw,wp.le]) (by positivity)
  have ns : (n:ℝ)≤(1/q)*Z := count₂.trans (by rw [div_eq_inv_mul,one_div]; gcongr)
  have u : 1/s n-1/L≤1 := by linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) sn1,show 0≤1/L by positivity]
  have term : (2*C*L/(Real.pi*T))*(1/s n-1/L)≤(2*C/Real.pi)*Z := by
    apply (mul_le_of_le_one_right (by positivity) u).trans
    rw [show 2*C*L/(Real.pi*T)=(2*C/Real.pi)*(L/T) by ring]
    gcongr
  have last : 2*(L-s n)/T≤2*Z := by
    calc
      _ ≤ 2*(L/T) := by rw [mul_div_assoc]; gcongr; linarith [(snp n).le]
      _ ≤ _ := by gcongr
  rw [show L*(1+M)*Real.exp (-M)+L/T+1+Real.log L=Z by dsimp [Z,W]; ring]
  dsimp only [const]
  apply (add_le_add small (mul_le_mul_of_nonneg_left (show (n:ℝ)*(C*W+1)+(2*C*L/(Real.pi*T))*(1/s n-1/L)+2*(L-s n)/T ≤ (C/q+1/q+2*C/Real.pi+2)*Z by linarith only [nw,ns,term,last]) hK.le)).trans_eq
  ring
end MR2016
