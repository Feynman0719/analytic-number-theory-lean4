import MR4Sampling
import MR4Sparse

noncomputable section
set_option autoImplicit false
open Finset Filter
namespace MR2016

/-- Logarithmic form of the separated-sample bound, used for both thresholds of §8.3. -/
theorem large_card_log : ∃ K : ℝ, 0<K ∧ ∀ (b T u : ℝ) (k : ℕ), 1≤b → 0≤T → 0≤u → 0<k →
    T≤Real.exp ((k:ℝ)*b) → ∀ (P : Finset ℕ) (c : ℕ → ℂ),
    (∀ p ∈ P, p.Prime ∧ Real.exp b≤(p:ℝ) ∧ (p:ℝ)≤2*Real.exp b) → (∀ p ∈ P, ‖c p‖≤1) →
    ∀ S : Finset ℝ, (∀ t ∈ S, |t|≤T ∧ Real.exp (-u)≤‖dirBlock P c t‖) →
    (∀ t ∈ S, ∀ v ∈ S, t≠v → 1≤|t-v|) →
    (S.card:ℝ) ≤ Real.exp (K+Real.log b+(2*(k:ℝ)+1)*u+2*(k:ℝ)*Real.log k+3*(k:ℝ)) := by
  obtain ⟨C,cp,count⟩ := prime_large_count
  let K := |Real.log (36*C)|+1
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro b T u k b1 tp up kn enough P c hp hc S hs sep
  let Y := Real.exp b
  let V := Real.exp (-u)
  have y1 : 1≤Y := Real.one_le_exp (by linarith)
  have yp : 0<Y := Real.exp_pos _
  have vp : 0<V := Real.exp_pos _
  have v1 : V≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have ep : Y^k=Real.exp ((k:ℝ)*b) := (Real.exp_nat_mul ..).symm
  have z := count Y T V k y1 tp vp v1 P c hp hc S hs sep
  have pow1 : 1≤Y^k := one_le_pow₀ y1
  have two : (T+1)/Y^k≤2 := (div_le_iff₀ (pow_pos yp _)).mpr (by rw [←ep] at enough; linarith)
  have base : (T+1)/Y^k+(2:ℝ)^k≤3*(2:ℝ)^k := by linarith [one_le_pow₀ (n := k) (by norm_num : 1≤(2:ℝ))]
  have kp : 0<(k:ℝ) := Nat.cast_pos.mpr kn
  have fact : (k.factorial:ℝ)≤(k:ℝ)^k := by exact_mod_cast k.factorial_le_pow
  have Kb : C*((T+1)/Y^k+(2:ℝ)^k)*(k.factorial:ℝ)^2 ≤ C*(3*(2:ℝ)^k)*((k:ℝ)^k)^2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left base cp.le) (pow_le_pow_left₀ (by positivity) fact 2) (by positivity) (by positivity)
  have lb : 1+Real.log (2*Y)≤3*b := by
    rw [Real.log_mul (by norm_num) yp.ne',show Real.log Y=b from Real.log_exp b]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have lp := Real.log_nonneg (show 1≤2*Y by linarith)
  have short := z.trans Kb
  have scale : (S.card:ℝ) ≤ (C*(3*(2:ℝ)^k)*((k:ℝ)^k)^2)*(4*(1+Real.log (2*Y)))/V*(2/V)^(2*k) := by
    rw [show (2/V)^(2*k) = ((V/2)^(2*k))⁻¹ by rw [←inv_pow,inv_div],←div_eq_mul_inv,le_div_iff₀ (by positivity),le_div_iff₀ vp]
    apply le_trans _ (mul_le_mul_of_nonneg_right short (by positivity : 0≤4*(1+Real.log (2*Y))))
    field_simp; exact le_rfl
  have B : (S.card:ℝ)≤36*C*b*(2:ℝ)^(3*k)*((k:ℝ)^k)^2*(Real.exp u)^(2*k+1) := by
    apply scale.trans
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lb (by norm_num : (0:ℝ)≤4)) (by positivity : 0≤C*(3*(2:ℝ)^k)*((k:ℝ)^k)^2)) vp.le) (by positivity : 0≤(2/V)^(2*k))).trans_eq
    dsimp [V]; rw [Real.exp_neg,pow_succ,div_inv_eq_mul,div_inv_eq_mul,mul_pow,show 3*k=k+2*k by omega,pow_add]; ring
  have E2 : (2:ℝ)^(3*k)≤Real.exp (3*(k:ℝ)) := by
    rw [show (3:ℝ)*(k:ℝ)=((3*k:ℕ):ℝ)*1 by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _
  have E3 : ((k:ℝ)^k)^2=Real.exp (2*(k:ℝ)*Real.log k) := by
    rw [mul_assoc,show (2:ℝ)=(2:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log kp]
  have E4 : (Real.exp u)^(2*k+1)=Real.exp ((2*(k:ℝ)+1)*u) := by rw [←Real.exp_nat_mul]; push_cast; rfl
  have c36 : 36*C≤Real.exp K := by
    rw [←Real.exp_log (by positivity : 0<36*C)]; apply Real.exp_le_exp.mpr
    dsimp [K]; linarith [le_abs_self (Real.log (36*C))]
  apply B.trans
  rw [E3,E4,show Real.exp (K+Real.log b+(2*(k:ℝ)+1)*u+2*(k:ℝ)*Real.log k+3*(k:ℝ)) =
    Real.exp K*b*Real.exp (3*(k:ℝ))*Real.exp (2*(k:ℝ)*Real.log k)*Real.exp ((2*(k:ℝ)+1)*u) by
      simp only [Real.exp_add,Real.exp_log (by linarith : 0<b)]; ring]
  gcongr

private lemma absorb_power (c p q : ℝ) (h : p<q) : ∀ᶠ L : ℝ in atTop, c*L^p≤L^q := by
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop c] with L hL v
  have lp : 0<L := by linarith
  rw [show q=(q-p)+p by ring,Real.rpow_add lp]
  exact mul_le_mul_of_nonneg_right v (Real.rpow_nonneg lp.le _)

/-- In the auxiliary prime range of §8.3 the cardinality hypothesis for the
prime-supported Halász inequality follows from the large-value threshold itself. -/
theorem auxiliary_large_card : ∀ᶠ X : ℝ in atTop, let L := Real.log X
    ∀ b : ℝ, L^((47:ℝ)/48)-1≤b → b≤L → ∀ (P : Finset ℕ) (c : ℕ → ℂ),
    (∀ p ∈ P, p.Prime ∧ Real.exp b≤(p:ℝ) ∧ (p:ℝ)≤2*Real.exp b) → (∀ p ∈ P, ‖c p‖≤1) →
    ∀ S : Finset ℝ, (∀ t ∈ S, |t|≤X ∧ L^(-(100:ℝ))≤‖dirBlock P c t‖) →
    (∀ t ∈ S, ∀ v ∈ S, t≠v → 1≤|t-v|) → (S.card:ℝ)≤Real.exp (L^((1:ℝ)/8)) := by
  obtain ⟨K,kp,est⟩ := large_card_log
  let r : ℝ := 1/24
  have ev : ∀ᶠ L : ℝ in atTop, 2*L^(1-r)≤L^((47:ℝ)/48) ∧
      K≤L^r ∧ 1≤L ∧ Real.log L ≤ L^r ∧ 600*L^(r+r)≤L^((1:ℝ)/8) := by
    filter_upwards [absorb_power 2 _ _ (by dsimp [r]; norm_num : 1-r<(47:ℝ)/48),
      (tendsto_rpow_atTop (by norm_num [r] : 0<r)).eventually_ge_atTop K,eventually_ge_atTop (1:ℝ),
      (isLittleO_log_rpow_atTop (by norm_num [r] : 0<r)).bound one_pos,absorb_power 600 _ _ (by norm_num [r] : r+r<(1:ℝ)/8)] with L a b h v e
    exact ⟨a,b,h,by simpa only [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg h),abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h) r)] using v,e⟩
  filter_upwards [Real.tendsto_log_atTop.eventually ev,eventually_ge_atTop (1:ℝ)] with X hx x1
  intro L b bl bu P c hp hc S hs sep
  change 2*L^(1-r)≤L^((47:ℝ)/48) ∧ _ at hx
  obtain ⟨cut,KL,L1,logs,small⟩ := hx
  change K≤L^r at KL
  change 1≤L at L1
  change Real.log L≤L^r at logs
  change 600*L^(r+r)≤L^((1:ℝ)/8) at small
  have lp : 0<L := by linarith
  let W := L^r
  have w1 : 1≤W := Real.one_le_rpow L1 (by norm_num [r])
  have pow1 : 1≤L^(1-r) := Real.one_le_rpow L1 (by norm_num [r])
  have low : L^(1-r)≤b := calc
    _ ≤ 2*L^(1-r)-1 := by linarith only [pow1]
    _ ≤ L^((47:ℝ)/48)-1 := by gcongr
    _ ≤ _ := bl
  have b1 := pow1.trans low
  have bp : 0<b := by linarith
  let k := ⌈L/b⌉₊
  have kn : 0<k := Nat.ceil_pos.mpr (div_pos lp bp)
  have kpos : 0<(k:ℝ) := Nat.cast_pos.mpr kn
  have lc : L≤(k:ℝ)*b := (div_le_iff₀ bp).mp (Nat.le_ceil _)
  have ub : (k:ℝ)≤2*W := by
    have frac : L/b≤W := (div_le_iff₀ bp).mpr <| calc
      _ = W*L^(1-r) := by dsimp [W]; rw [←Real.rpow_add lp]; ring_nf; rw [Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left low (by linarith)
    have ku := Nat.ceil_lt_add_one (div_nonneg lp.le bp.le)
    change (⌈L/b⌉₊:ℝ)≤_; linarith
  have lK : Real.log k ≤ 2*W := by linarith [Real.log_le_sub_one_of_pos kpos]
  have ll : 0≤Real.log L := Real.log_nonneg L1
  have logb := Real.log_le_log bp bu
  have large := est b X (100*Real.log L) k b1 (zero_le_one.trans x1) (by positivity) kn
    ((Real.log_le_iff_le_exp (zero_lt_one.trans_le x1)).mp lc) P c hp hc S (fun t ht => ⟨(hs t ht).1,by
      rw [show Real.exp (-(100*Real.log L))=L^(-(100:ℝ)) by rw [Real.rpow_def_of_pos lp]; congr 1; ring]; exact (hs t ht).2⟩) sep
  apply large.trans (Real.exp_le_exp.mpr _)
  apply le_trans _ small
  rw [Real.rpow_add lp]; change _≤600*(W*W)
  have prod := mul_le_mul (by linarith : 2*(k:ℝ)+1≤5*W) (show 100*Real.log L≤100*W by linarith) (by positivity) (by linarith)
  have prod' := mul_le_mul ub lK (Real.log_nonneg (by exact_mod_cast kn)) (by linarith)
  nlinarith only [prod,prod',KL,logs,logb,ub,w1,mul_nonneg (show 0≤W-1 by linarith) (by linarith : 0≤W)]
end MR2016
