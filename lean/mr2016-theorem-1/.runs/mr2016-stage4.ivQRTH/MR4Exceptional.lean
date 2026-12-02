import MR4Cardinality
import MR4RegularMain

noncomputable section
set_option autoImplicit false
open Finset Filter Complex
namespace MR2016

lemma log_sqrt_majorant {x : ℝ} (xp : 0< x) : Real.log x≤2*Real.sqrt x := by
  have v := Real.add_one_le_exp (Real.log x/2)
  have id : Real.exp (Real.log x/2)=Real.sqrt x := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos xp]; congr 1; ring
  linarith

private theorem last_bin_card {η : ℝ} (ep : 0<η) (eu : η<1/6) : ∀ᶠ L : ℝ in atTop,
    ∀ b : ℝ, (8/η)*Real.log L≤ b → b≤ Real.sqrt L → ∀ (P : Finset ℕ) (c : ℕ → ℂ),
    (∀ p ∈ P, p.Prime ∧ Real.exp b≤(p:ℝ) ∧ (p:ℝ)≤2*Real.exp b) → (∀ p ∈ P, ‖c p‖≤1) →
    ∀ S : Finset ℝ, (∀ t ∈ S, |t|≤ Real.exp L ∧ Real.exp (-((1/4-η)*b))≤‖dirBlock P c t‖) →
    (∀ t ∈ S, ∀ v ∈ S, t≠v → 1≤|t-v|) →
    (S.card:ℝ)≤ Real.exp ((1/2-η)*L) := by
  obtain ⟨K,kp,est⟩ := large_card_log
  filter_upwards [eventually_ge_atTop (Real.exp 2),Real.tendsto_sqrt_atTop.eventually_ge_atTop ((4/η)*(K+15))] with L lb sL
  have lp := (Real.exp_pos _).trans_le lb
  have lg : 2≤ Real.log L := (Real.le_log_iff_exp_le lp).mpr lb
  have L2 : 2≤ L := by linarith [Real.add_one_le_exp (2:ℝ)]
  have sq := Real.sq_sqrt lp.le
  have sq1 : 1≤ Real.sqrt L := (Real.le_sqrt (by norm_num) lp.le).mpr (by linarith)
  have sqrtle : Real.sqrt L≤ L := by nlinarith [sq_nonneg (Real.sqrt L-1)]
  intro b bl bu P c hp hc S hs sep
  have bl' : 8*Real.log L≤η*b := by rw [div_mul_eq_mul_div,div_le_iff₀ ep] at bl; linarith
  have b1 : 1≤ b := by by_contra! h; nlinarith [mul_lt_mul_of_pos_left h ep]
  have bp := zero_lt_one.trans_le b1
  let k := ⌈L/b⌉₊
  have kn : 0< k := Nat.ceil_pos.mpr (div_pos lp bp)
  have kp' : 0<(k:ℝ) := Nat.cast_pos.mpr kn
  have kl : L≤(k:ℝ)*b := (div_le_iff₀ bp).mp (Nat.le_ceil _)
  have ku : (k:ℝ)≤ L/b+1 := (Nat.ceil_lt_add_one (div_nonneg lp.le bp.le)).le
  have k2 : (k:ℝ)≤2*L := by linarith [div_le_self lp.le b1]
  have lk : Real.log k≤2*Real.log L := calc
    _ ≤ Real.log (2*L) := Real.log_le_log kp' k2
    _ = Real.log 2+Real.log L := Real.log_mul (by norm_num) lp.ne'
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have rlog : (L/b)*Real.log L≤η*L/8 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ bp]; nlinarith only [mul_le_mul_of_nonneg_left bl' lp.le]
  have rlin : 3*(L/b)≤η*L/4 := by
    rw [←mul_div_assoc,div_le_iff₀ bp]; nlinarith only [mul_le_mul_of_nonneg_left (show 12≤η*b by linarith) lp.le]
  have klog := mul_le_mul ku lk (Real.log_nonneg (by exact_mod_cast kn)) (by positivity)
  have ky : (k:ℝ)*b≤ L+b := by have h := mul_le_mul_of_nonneg_right ku bp.le; rwa [add_mul,div_mul_cancel₀ _ bp.ne',one_mul] at h
  have alpha : 0≤1/4-η := by linarith
  have main : (2*(k:ℝ)+1)*((1/4-η)*b)≤(1/2-2*η)*L+3*b/4 := by
    nlinarith only [mul_le_mul_of_nonneg_left ky alpha,mul_nonneg ep.le bp.le]
  have err : K+5*Real.log L+3+Real.sqrt L≤η*L/4 := by
    have c : 4*(K+15)≤η*Real.sqrt L := by rw [div_mul_eq_mul_div,div_le_iff₀ ep] at sL; linarith
    nlinarith only [mul_le_mul_of_nonneg_right c (Real.sqrt_nonneg L),sq,log_sqrt_majorant lp,
      mul_nonneg kp.le (show 0≤ Real.sqrt L-1 by linarith),sq1,
      show η*Real.sqrt L*Real.sqrt L=η*L by rw [mul_assoc,←sq, sq]; nlinarith [sq]]
  have bd := est b (Real.exp L) ((1/4-η)*b) k b1 (Real.exp_pos _).le (mul_nonneg alpha bp.le) kn (Real.exp_le_exp.mpr kl) P c hp hc S hs sep
  apply bd.trans (Real.exp_le_exp.mpr _)
  have logb := Real.log_le_log bp (bu.trans sqrtle)
  nlinarith only [main,logb,klog,rlog,rlin,ku,err,bu,bp.le]

/-- Number of separated samples in the exceptional set U, using the failure
of (21) in the final prime block. -/
theorem exceptional_sample_card {η : ℝ} (ep : 0<η) (eu : η<1/6) : ∀ᶠ X : ℝ in atTop,
    let L := Real.log X
    ∀ p q H j : ℝ, 0< p → p≤ q → 2≤ H → 1≤ j → (8/η)*Real.log L≤ Real.log p-1 →
    Real.log q≤ Real.sqrt L → H≤ Real.exp (Real.sqrt L) →
    ∀ (f : ℕ → ℝ), PositiveMultiplicative f → ∀ S : Finset ℝ, (∀ t ∈ S, |t|≤ X) →
    (∀ t ∈ S, ∀ v ∈ S, t≠v → 1≤|t-v|) →
    (∀ t ∈ S, ∃ r ∈ binSet p q H, Real.exp (-(mrAlpha η j)*((r:ℝ)/H))≤‖binPoly p q H f r t‖) →
    (S.card:ℝ)≤ Real.exp ((1/2-η/2)*L) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (last_bin_card ep eu),Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 2),
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (6/η),eventually_ge_atTop (1:ℝ)] with X last size sqrt x1
  intro L p q H j pp pq h2 j1 low high htop f hf S range sep fail
  change Real.exp 2≤ L at size
  change 6/η≤ Real.sqrt L at sqrt
  have xp := zero_lt_one.trans_le x1
  have lp := (Real.exp_pos _).trans_le size
  have l2 : 2≤ Real.log L := (Real.le_log_iff_exp_le lp).mpr size
  have hp : 0< H := by linarith
  have qp := pp.trans_le pq
  have logp : 1≤ Real.log p := by linarith [show 0≤8/η*Real.log L by positivity [show 0≤ Real.log L by linarith]]
  have logq := logp.trans (Real.log_le_log pp pq)
  have q1 := (Real.log_nonneg_iff qp).mp (zero_le_one.trans logq)
  let I := binSet p q H
  let A := fun (r : ℕ) => S.filter fun t => Real.exp (-(mrAlpha η j)*((r:ℝ)/H))≤‖binPoly p q H f r t‖
  have cover : S ⊆ I.biUnion A := by
    intro t ht; obtain ⟨r,hr,good⟩ := fail t ht; exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr ⟨ht,good⟩⟩
  have each (r : ℕ) (hr : r∈I) : ((A r).card:ℝ)≤ Real.exp ((1/2-η)*L) := by
    let b := (r:ℝ)/H
    have bounds := bin_log_range pp qp.le (by linarith : 1≤ H) hr
    have bp : 0≤ b := by dsimp [b]; positivity
    have ap : mrAlpha η j≤1/4-η := by dsimp [mrAlpha]; nlinarith [mul_nonneg ep.le (by positivity : 0≤1/(2*j))]
    have prop (n : ℕ) (hn : n∈binPrimes p q H r) : n.Prime ∧ Real.exp b≤(n:ℝ) ∧ (n:ℝ)≤2*Real.exp b := by
      obtain ⟨hn,eq⟩ := Finset.mem_filter.mp hn; have pr := ((mem_intervalPrimes qp.le).mp hn).1
      have g := bin_geometry H hp pr; rw [eq] at g
      exact ⟨pr,g.1,g.2.le.trans (mul_le_mul_of_nonneg_right (bin_ratio h2).1 (Real.exp_pos _).le)⟩
    exact last b (low.trans bounds.1) (bounds.2.trans high) _ (fun n => (f n:ℂ)) prop
      (fun n h => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hf.2.2 n (prop n h).1.pos)
      (A r) (fun t h => ⟨(range t (Finset.mem_filter.mp h).1).trans_eq (Real.exp_log xp).symm,
        (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right ap bp] : -((1/4-η)*b)≤ -(mrAlpha η j)*b)).trans (Finset.mem_filter.mp h).2⟩)
      (fun t h v hv => sep t (Finset.mem_filter.mp h).1 v (Finset.mem_filter.mp hv).1)
  have count : (I.card:ℝ)≤ Real.exp (η*L/2) := by
    have sq := Real.sq_sqrt lp.le
    have sl := Real.sqrt_nonneg L
    have ex := Real.add_one_le_exp (Real.sqrt L)
    have epos := Real.exp_pos (Real.sqrt L)
    have raw := (bin_card (lo := p) q1 hp).trans (add_le_add (mul_le_mul htop high (zero_le_one.trans logq) epos.le) (le_refl 1))
    apply raw.trans
    have bound : Real.exp (Real.sqrt L)*Real.sqrt L+1≤ Real.exp (3*Real.sqrt L) := by
      have one : 1≤ Real.exp (Real.sqrt L) := Real.one_le_exp sl
      have s1 : 1≤ Real.sqrt L := logq.trans high
      rw [show 3*Real.sqrt L=((3:ℕ):ℝ)*Real.sqrt L by norm_num,Real.exp_nat_mul]
      nlinarith only [ex,mul_le_mul_of_nonneg_left ex epos.le,mul_nonneg (sq_nonneg (Real.exp (Real.sqrt L))) (by linarith : 0≤ Real.exp (Real.sqrt L)-1),one,s1]
    apply bound.trans (Real.exp_le_exp.mpr _)
    have v := mul_le_mul_of_nonneg_right ((div_le_iff₀ ep).mp sqrt) sl
    nlinarith only [v,show Real.sqrt L*η*Real.sqrt L=η*L by rw [mul_comm (Real.sqrt L) η,mul_assoc,←pow_two,Real.sq_sqrt lp.le]]
  have b : (S.card:ℝ)≤∑ r ∈ I, ((A r).card:ℝ) := by exact_mod_cast (Finset.card_le_card cover).trans (Finset.card_biUnion_le (s := I) (t := A))
  apply b.trans ((Finset.sum_le_sum each).trans _)
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right count (Real.exp_pos _).le).trans_eq
  rw [←Real.exp_add]; congr 1; ring
end MR2016
