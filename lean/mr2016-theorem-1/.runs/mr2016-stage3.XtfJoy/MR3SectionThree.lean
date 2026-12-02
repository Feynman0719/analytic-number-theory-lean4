import MR3Halasz

noncomputable section
set_option autoImplicit false
open Set Filter
namespace MR2016

private def extendAtZero (f : ℕ → ℝ) (n : ℕ) := if n=0 then 0 else f n

private lemma extend_properties (f : ℕ → ℝ) (h1 : f 1=1)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m*n)=f m*f n)
    (hf : ∀ n : ℕ, 0<n → |f n|≤1) :
    RealMultiplicative (extendAtZero f) ∧ ∀ n, |extendAtZero f n|≤1 := by
  refine ⟨⟨by simpa [extendAtZero] using h1,?_⟩,?_⟩
  · intro m n cop
    by_cases mz : m=0
    · simp [extendAtZero,mz]
    by_cases nz : n=0
    · simp [extendAtZero,nz]
    simp [extendAtZero,mz,nz,hm _ _ (Nat.pos_of_ne_zero mz) (Nat.pos_of_ne_zero nz) cop]
  · intro n; by_cases nz : n=0
    · simp [extendAtZero,nz]
    · simpa [extendAtZero,nz] using hf n (Nat.pos_of_ne_zero nz)

private lemma dist_ext (X t T : ℝ) (f : ℕ → ℝ) :
    minDistance X (extendAtZero f) t T=minDistance X f t T := by
  have e (w : ℝ) : primeDistance X (extendAtZero f) w=primeDistance X f w := by
    apply Finset.sum_congr rfl; intro p hp
    have pp := (Finset.mem_filter.mp hp).2.1
    simp [extendAtZero,pp.ne_zero]
  simp only [minDistance,e]

private lemma dyadic_pos {X : ℝ} (hx : 0<X) {n : ℕ} (hn : n∈dyadicSet X) : 0<n := by
  exact Nat.cast_pos.mp (hx.trans_le ((Nat.le_ceil X).trans (by exact_mod_cast (Finset.mem_Icc.mp hn).1)))

/-- Corrected Lemma 1 for all real heights at σ=1. All assumptions on f concern positive integers. -/
theorem section_three_lemma_one : ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ f : ℕ → ℝ,
    f 1=1 → (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m*n)=f m*f n) →
    (∀ n : ℕ, 0<n → |f n|≤1) → ∀ t T : ℝ, 1≤T →
    ‖dyadicF X t f‖ ≤ C*halaszFactor (Real.log X) (minDistance X f t T) T := by
  obtain ⟨C,hC,H⟩ := corrected_lemma_one
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_gt_atTop (0:ℝ)] with X h hx f h1 hm hf t T hT
  obtain ⟨gm,gf⟩ := extend_properties f h1 hm hf
  have b := h _ gm gf t T hT
  have eq : dyadicF X t (extendAtZero f)=dyadicF X t f := by
    apply Finset.sum_congr rfl; intro n hn; simp [extendAtZero,(dyadic_pos hx hn).ne']
  rwa [eq,dist_ext] at b

/-- A uniform strengthening of MR Lemma 3 on its original t-window. The reciprocal
prime-divisor weight is integrated exactly, and therefore costs no factor depending on P or Q. -/
theorem weighted_saving : ∀ A : ℝ, ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 2≤X →
    ∀ P Q t : ℝ, (Real.log X)^((1:ℝ)/16)≤t → t≤X^A → ∀ f : ℕ → ℝ,
    f 1=1 → (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m*n)=f m*f n) →
    (∀ n : ℕ, 0<n → |f n|≤1) →
    ‖weightedR X P Q t f‖ ≤ C*(Real.log X)^(-(1/16):ℝ) := by
  intro A
  obtain ⟨B,bp,Bd⟩ := corrected_lemma_one
  obtain ⟨D,dp,Sv⟩ := halasz_factor_saving
  have tw := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp Real.tendsto_log_atTop
  obtain ⟨x0,H⟩ := eventually_atTop.1 ((Bd.and (Sv (max A 0) (le_max_right ..))).and (tw.eventually_ge_atTop 2))
  let x1 := max x0 2
  have x2 : 2≤x1 := le_max_right .. 
  have l0 := Real.log_pos (show 1<x1 by linarith)
  let K := B*D+3*(Real.log x1)^((1:ℝ)/16)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro X hX P Q t lo hi f h1 fm hf
  have xp : 0<X := by linarith
  have lp : 0<Real.log X := Real.log_pos (by linarith)
  obtain ⟨gm,gf⟩ := extend_properties f h1 fm hf
  obtain ⟨g,mg,bg,red⟩ := weighted_reduction X P Q t (extendAtZero f) gm gf
  have eq : weightedR X P Q t (extendAtZero f)=weightedR X P Q t f := by
    apply Finset.sum_congr rfl; intro n hn; simp [extendAtZero,(dyadic_pos xp hn).ne']
  rw [eq] at red
  apply red.trans
  by_cases large : x0≤X
  · obtain ⟨⟨h,s⟩,hs⟩ := H X large
    let T := (Real.log X)^((1:ℝ)/16)/2
    have ht : 1≤T := by dsimp [T]; change 2≤(Real.log X)^((1:ℝ)/16) at hs; linarith
    have b := h g mg bg t T ht
    have hi' := hi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤X) (le_max_left A 0))
    have k := s t lo hi' g (fun n _ => bg n)
    calc
      _ ≤ _ := b
      _ ≤ B*(D*(Real.log X)^(-(1/16):ℝ)) := mul_le_mul_of_nonneg_left k bp.le
      _ ≤ _ := by
        dsimp [K]
        have z : 0≤3*(Real.log x1)^((1:ℝ)/16)*(Real.log X)^(-(1/16):ℝ) := by positivity
        linarith only [z]
  · apply (dyadicF_trivial X t (by linarith) g bg).trans
    rw [Real.rpow_neg lp.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos lp _)]
    have sm := Real.rpow_le_rpow lp.le (Real.log_le_log xp ((le_of_not_ge large).trans (le_max_left x0 2))) (by norm_num : (0:ℝ)≤1/16)
    dsimp [K,x1]; linarith [mul_pos bp dp]

/-- MR2016 §3 Lemma 3 with the published two-term right hand side and non-asymptotic range X ≥ Q ≥ P ≥ 2. -/
theorem section_three_lemma_three : ∀ A : ℝ, ∃ C : ℝ, 0<C ∧ ∀ X P Q t : ℝ,
    2≤P → P≤Q → Q≤X → (Real.log X)^((1:ℝ)/16)≤t → t≤X^A → ∀ f : ℕ → ℝ,
    f 1=1 → (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m*n)=f m*f n) →
    (∀ n : ℕ, 0<n → |f n|≤1) →
    ‖weightedR X P Q t f‖ ≤ C*(Real.log Q/((Real.log X)^((1:ℝ)/16)*Real.log P)+
      Real.log X*Real.exp (-(Real.log X/(3*Real.log Q))*Real.log (Real.log X/Real.log Q))) := by
  intro A
  obtain ⟨C,cp,h⟩ := weighted_saving A
  refine ⟨C,cp,?_⟩
  intro X P Q t hP pq qx tl tu f h1 fm hf
  have hx : 2≤X := hP.trans (pq.trans qx)
  have lp := Real.log_pos (show 1<P by linarith)
  have lx := Real.log_pos (show 1<X by linarith)
  have logpq := Real.log_le_log (by linarith : 0<P) pq
  apply (h X hx P Q t tl tu f h1 fm hf).trans
  apply mul_le_mul_of_nonneg_left _ cp.le
  apply (le_add_of_le_of_nonneg _ (mul_nonneg lx.le (Real.exp_pos _).le))
  rw [Real.rpow_neg lx.le,le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos lx _) lp),
    ←mul_assoc,inv_mul_cancel₀ (Real.rpow_pos_of_pos lx _).ne',one_mul]
  exact logpq
/-- The corrected general bound holds at every real X ≥ 2, including the range where log log X is negative. -/
theorem section_three_lemma_one_all : ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 2≤X → ∀ f : ℕ → ℝ,
    f 1=1 → (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m*n)=f m*f n) →
    (∀ n : ℕ, 0<n → |f n|≤1) → ∀ t T : ℝ, 1≤T →
    ‖dyadicF X t f‖ ≤ C*halaszFactor (Real.log X) (minDistance X f t T) T := by
  obtain ⟨C,cp,H⟩ := section_three_lemma_one
  obtain ⟨x0,h⟩ := eventually_atTop.1 H
  let Y := max x0 3
  let J := 2*((Finset.Icc 0 ⌊Y⌋₊).card:ℝ)
  let B := 3*Real.exp J
  refine ⟨max C (max B 90),cp.trans_le (le_max_left ..),?_⟩
  intro X hx f ho hm hf t T ht
  have xp : 0<X := by linarith
  let L := Real.log X
  let M := minDistance X f t T
  let F := halaszFactor L M T
  let P := primes (cutoff (Real.log X)) 0 (Real.log X)
  obtain ⟨g0,gf⟩ := extend_properties f ho hm hf
  have tr : ‖dyadicF X t f‖≤3 := by
    have e : dyadicF X t (extendAtZero f)=dyadicF X t f := by
      apply Finset.sum_congr rfl; intro n hn; simp [extendAtZero,(dyadic_pos xp hn).ne']
    rw [←e]; exact dyadicF_trivial X t (by linarith) _ gf
  obtain ⟨v,_,mv⟩ := minDistance_attained X f t T (by linarith)
  have mp : 0≤M := by dsimp [M]; rw [mv]; exact primeDistance_nonneg _ _ _ (fun p h => hf p h.pos)
  have tp : 0≤1/T := by positivity
  have lens : (69/100:ℝ)≤L := by
    have a := Real.log_le_log (by norm_num : (0:ℝ)<2) hx
    dsimp [L]; linarith [Real.log_two_gt_d9]
  have lp : 0<L := by linarith
  let e := fun p : ℕ => (p:ℝ)⁻¹*(1-f p*Real.cos ((t+v)*Real.log p))
  have term (p : ℕ) (pp : p.Prime) : e p≤(p:ℝ)⁻¹*2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have b := mul_le_mul (hf p pp.pos) (Real.abs_cos_le_one ((t+v)*Real.log p)) (abs_nonneg _) (by norm_num)
    rw [←abs_mul,one_mul] at b
    linarith [(abs_le.mp b).1]
  have eq : M=∑ p ∈ P,e p := mv
  by_cases big : 1≤L
  · have lpos := Real.log_nonneg big
    have fac : Real.exp (-M)≤F := by dsimp [F,halaszFactor]; linarith [mul_nonneg mp (Real.exp_pos (-M)).le,div_nonneg lpos lp.le]
    have pos := (Real.exp_pos (-M)).le.trans fac
    by_cases after : x0≤X
    · exact (h X after f ho hm hf t T ht).trans (mul_le_mul_of_nonneg_right (le_max_left ..) pos)
    · have sub : P ⊆ Finset.Icc 0 ⌊Y⌋₊ := by
        intro p hp; exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor (((distance_primes xp).mp hp).2.trans ((le_of_not_ge after).trans (le_max_left ..)))⟩
      have mJ : M≤J := by
        rw [eq]; apply (Finset.sum_le_sum (g := fun _ => (2:ℝ)) (fun p hp => ?_)).trans
        · simpa [J,mul_comm] using mul_le_mul_of_nonneg_left (show (P.card:ℝ)≤((Finset.Icc 0 ⌊Y⌋₊).card:ℝ) by exact_mod_cast Finset.card_le_card sub) (by norm_num : (0:ℝ)≤2)
        · have pp := ((distance_primes xp).mp hp).1
          apply (term p pp).trans
          exact mul_le_of_le_one_left (by norm_num) (inv_le_one_of_one_le₀ (by exact_mod_cast pp.one_le))
      have k : Real.exp (-J)≤F := (Real.exp_le_exp.mpr (neg_le_neg mJ)).trans fac
      calc
        _ ≤ 3 := tr
        _ = B*Real.exp (-J) := by dsimp [B]; rw [mul_assoc,←Real.exp_add]; simp
        _ ≤ B*F := mul_le_mul_of_nonneg_left k (by dsimp [B]; positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left B 90).trans (le_max_right ..)) pos
  · have x3 : X<3 := by
      rw [←Real.exp_log xp]; exact (Real.exp_lt_exp.mpr (lt_of_not_ge big)).trans (by linarith [Real.exp_one_lt_d9])
    have sub : P ⊆ {2} := by
      intro p hp; obtain ⟨pp,px⟩ := (distance_primes xp).mp hp
      have z : p<3 := by exact_mod_cast px.trans_lt x3
      exact Finset.mem_singleton.mpr (by have := pp.two_le; omega)
    have m1 : M≤1 := by
      rw [eq]
      calc
        _ ≤ ∑ p ∈ P,(p:ℝ)⁻¹*2 := Finset.sum_le_sum fun p hp => term p ((distance_primes xp).mp hp).1
        _ ≤ ∑ p ∈ ({2}:Finset ℕ),(p:ℝ)⁻¹*2 := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
        _ = _ := by norm_num
    have w := decay_anti mp m1
    have first : 7/10≤(1+M)*Real.exp (-M) := by
      apply le_trans _ w; rw [Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    have logpart : -(2/3:ℝ)≤Real.log L/L := by
      rw [le_div_iff₀ lp]
      apply le_trans _ (Real.one_sub_inv_le_log_of_pos lp)
      rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ lp]
      nlinarith [mul_nonneg (show 0≤L-69/100 by linarith) (show 0≤L+69/100 by linarith)]
    have fmin : 1/30≤F := by dsimp [F,halaszFactor]; linarith
    calc
      _ ≤ 3 := tr
      _ ≤ 90*F := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right B 90).trans (le_max_right ..)) (by linarith)
end MR2016
