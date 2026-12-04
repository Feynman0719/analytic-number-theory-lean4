import MR5SieveDensity

noncomputable section
set_option autoImplicit false
open Filter Finset Set
namespace MR2016

lemma sieve_level : ∀ᶠ L : ℝ in atTop, ∃ k : ℕ,
    4*Real.log L ≤ (2*k:ℕ)*Real.log 2 ∧ ((2*k:ℕ):ℝ)*Real.sqrt L ≤ L/2 ∧ 4*Real.log L ≤ L := by
  have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound (by positivity : 0<Real.log 2/16)
  filter_upwards [small,(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop 8,
    eventually_ge_atTop (1:ℝ)] with L a b one
  have lp := zero_lt_one.trans_le one
  rw [←Real.sqrt_eq_rpow] at b
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg one),←Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg L)] at a
  let k := ⌈2*Real.log L/Real.log 2⌉₊
  have lo := Nat.le_ceil (2*Real.log L/Real.log 2)
  have hi := Nat.ceil_lt_add_one (div_nonneg (by linarith [Real.log_nonneg one]) l2.le : 0≤2*Real.log L/Real.log 2)
  have kw : (k:ℝ)≤Real.sqrt L/4 := by
    have v : 2*Real.log L/Real.log 2≤Real.sqrt L/8 := (div_le_iff₀ l2).mpr (by linarith only [a])
    dsimp [k]; linarith only [v,hi,b]
  refine ⟨k,?_,?_,?_⟩
  · push_cast; nlinarith only [(div_le_iff₀ l2).mp lo]
  · push_cast; nlinarith only [mul_le_mul_of_nonneg_right kw (Real.sqrt_nonneg L),Real.sq_sqrt lp.le]
  · have log2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    nlinarith only [a,mul_le_mul_of_nonneg_right log2 (Real.sqrt_nonneg L),Real.sq_sqrt lp.le,b,sq_nonneg (Real.sqrt L-1)]
    
/-- Uniform single-interval sieve in §9, with numerical coefficient 1.01. -/
theorem single_block_sieve : ∃ l₀ : ℝ, 1≤l₀ ∧ ∀ᶠ X : ℝ in atTop, ∀ l h : ℝ,
    l₀≤l → l≤h → h≤Real.sqrt (Real.log X) →
    (((dyadicNaturals X).filter (fun n => primeCountIn (Real.exp l) (Real.exp h) n=0)).card:ℝ) ≤
      (101/100)*X*(l/h) := by
  classical
  obtain ⟨D,dp,ev⟩ := sieve_products
  obtain ⟨l₀,prod⟩ := eventually_atTop.mp ev
  refine ⟨max 1 l₀,le_max_left ..,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually sieve_level,
    Real.tendsto_log_atTop.eventually_ge_atTop (1000*(D+1)),eventually_ge_atTop (1:ℝ)] with X level large x1
  intro l h low lh hh
  let L := Real.log X
  let P := primes (cutoff h) l h
  change 1000*(D+1)≤L at large
  have L1 : 1≤L := by linarith
  have lp := zero_lt_one.trans_le L1
  have xp := zero_lt_one.trans_le x1
  have l1 := (le_max_left 1 l₀).trans low
  have lpos := zero_lt_one.trans_le l1
  have hpos := lpos.trans_le lh
  have pr {p : ℕ} (m : p∈P) := (Finset.mem_filter.mp m).2
  obtain ⟨k,ka,kb,kc⟩ := level
  let q := Real.exp h
  have q1 : 1≤q := Real.one_le_exp hpos.le
  have normPow : q^(2*k)=Real.exp (((2*k:ℕ):ℝ)*h) := (Real.exp_nat_mul h (2*k)).symm
  have divExp : q^(2*k)≤X/L^2 := by
    rw [normPow,le_div_iff₀ (sq_pos_of_pos lp)]
    have eq : L^2=Real.exp (2*Real.log L) := by rw [←Real.exp_log lp]; simp [←Real.exp_nat_mul]
    rw [eq,←Real.exp_add,←Real.exp_log xp]
    apply Real.exp_le_exp.mpr
    change _≤L
    nlinarith only [kc,kb,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (2*k) : 0≤((2*k:ℕ):ℝ))]
  have many : L^4≤(2:ℝ)^(2*k) := by
    rw [←Real.log_le_log_iff (pow_pos lp _) (pow_pos (by norm_num) _),Real.log_pow,Real.log_pow]
    exact_mod_cast ka
  have r := brun_interval P q X k q1 xp (fun p m => ⟨(pr m).1,(Real.log_le_iff_le_exp (Nat.cast_pos.mpr (pr m).1.pos)).mp (pr m).2.2⟩)
    (divExp.trans (div_le_self xp.le (one_le_pow₀ L1)))
  have sub : (dyadicNaturals X).filter (fun n => primeCountIn (Real.exp l) (Real.exp h) n=0) ⊆
      (dyadicNaturals X).filter (fun n => ∀ p ∈ P, ¬p∣n) := by
    intro n hn
    obtain ⟨inW,zero⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨inW,?_⟩; intro p m dv
    have pn : 0<(p:ℝ) := Nat.cast_pos.mpr (pr m).1.pos
    have np := Nat.cast_pos.mp (xp.trans_le ((mem_dyadic _ xp.le n).mp inW).1)
    change ((n.primeFactors.filter _).card)=0 at zero
    exact Finset.notMem_empty p (Finset.card_eq_zero.mp zero ▸ (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(pr m).1,dv,np.ne'⟩,
      (Real.le_log_iff_exp_le pn).mp (pr m).2.1.le,(Real.log_le_iff_le_exp pn).mp (pr m).2.2⟩))
  have e := prod l ((le_max_right 1 l₀).trans low) h lh
  have tail : (∏ p ∈ P,(1+2/(p:ℝ)))/(2:ℝ)^(2*k) ≤ D/L^2 := by
    apply (div_le_div₀ (by positivity : 0≤D*h^2) e.2 (pow_pos lp 4) many).trans
    have sq := (pow_le_pow_left₀ hpos.le hh 2).trans_eq (Real.sq_sqrt lp.le)
    have two : L≤L^2 := by nlinarith [sq_nonneg (L-1)]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sq.trans two) dp.le) (pow_nonneg lp.le _)).trans_eq
    field_simp
  have ef : (D+1)/L^2≤(9/1000)*(l/h) := by
    have wl : Real.sqrt L≤L := (Real.sqrt_le_iff).mpr ⟨lp.le,by nlinarith [sq_nonneg (L-1)]⟩
    have hl : 1/L≤l/h := div_le_div₀ lpos.le l1 hpos (hh.trans wl)
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ)≤9/1000))
    rw [div_le_iff₀ (sq_pos_of_pos lp)]
    field_simp; nlinarith
  apply (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card sub) |>.trans (r.trans ?_)
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add e.1 tail) xp.le) divExp).trans
  nlinarith only [mul_le_mul_of_nonneg_left ef xp.le,show X*((D+1)/L^2)=X*(D/L^2)+X/L^2 by ring]
end MR2016
