import MR5Oscillation
import MR5SieveDensity

noncomputable section
set_option autoImplicit false
open Filter Set Finset
namespace MR2016

lemma harmonic_add {a b c u : ℝ} (ab : a≤b) (bc : b≤c) :
    harmonic a c u=harmonic a b u+harmonic b c u := by
  let N := cutoff c
  have ne : Disjoint (primes N a b) (primes N b c) := Finset.disjoint_left.mpr fun p hx hy =>
    (Finset.mem_filter.mp hy).2.2.1.not_ge (Finset.mem_filter.mp hx).2.2.2
  have eq : primes N a c=primes N a b∪primes N b c := by
    ext p; simp only [primes,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ⟨n,pr,lo,hi⟩; by_cases v : Real.log p≤b
      · exact .inl ⟨n,pr,lo,v⟩
      · exact .inr ⟨n,pr,lt_of_not_ge v,hi⟩
    · rintro (⟨n,pr,lo,k⟩|⟨n,pr,k,hi⟩); exact ⟨n,pr,lo,k.trans bc⟩; exact ⟨n,pr,ab.trans_lt k,hi⟩
  unfold harmonic
  rw [show cutoff c=N from rfl,eq,Finset.sum_union ne,primes_stable a b (show cutoff b≤N from Nat.succ_le_succ (Nat.floor_le_floor (Real.exp_le_exp.mpr bc)))]

lemma harmonic_local : ∃ K : ℝ, 0<K ∧ ∀ᶠ a : ℝ in atTop, ∀ b t : ℝ, a≤b → b≤2*a →
    t≠0 → |t|≤Real.exp a → |harmonic a b t|≤K*(1+1/|t|)/a := by
  obtain ⟨v,C,vp,v8,cp,H⟩ := harmonic_vk_nonzero
  have m := mollMass_pos
  let K := 1+(|endpointCost|+2*|poleSize 0|+1)/mollMass+|∑' n, nonprime n|
  have kp : 0<K := by dsimp [K]; positivity
  refine ⟨K,kp,?_⟩
  have e := scale_absorb v C 16 ((7:ℝ)/8) 0 vp v8 cp (by norm_num) (by norm_num [widthPower]) (by norm_num) (by norm_num [widthPower])
  obtain ⟨A,hA⟩ := eventually_atTop.mp e
  filter_upwards [eventually_ge_atTop (max A 2),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).eventually_ge_atTop 2] with a aa pow
  intro b t ab ba tn tu
  have a2 := (le_max_right A 2).trans aa
  let L := 2*a
  let U := height 16 L
  have ap : 0<a := by linarith
  have L1 : 1≤L := by dsimp [L]; linarith
  have lp := zero_lt_one.trans_le L1
  have ul := height_lower (k := 16) (by norm_num) L1
  have U1 : 1≤U := by dsimp [U]; linarith
  have ue : 2*Real.exp a ≤ U := by
    have pow : 3≤Real.exp (16*L-a) := by have z := Real.add_one_le_exp (16*L-a); dsimp [L] at z ⊢; linarith
    have huge : 4≤Real.exp a* (Real.exp (16*L-a)-2) := by
      have k := Real.exp_nat_mul (x := a/2) 2
      have e1 := Real.add_one_le_exp (a/2)
      have e4 : 4≤Real.exp a := by rw [show a = ((2:ℕ):ℝ)*(a/2) by push_cast; ring,Real.exp_nat_mul]; nlinarith [pow_le_pow_left₀ (by linarith : 0≤a/2+1) e1 2]
      exact (le_mul_of_one_le_right (Real.exp_pos a).le (by linarith)).trans' e4
    dsimp [U,height]; rw [show 16*L=a+(16*L-a) by ring,Real.exp_add]; linarith
  have le : L^((7:ℝ)/8)≤a := by
    have u := pow.trans (Real.rpow_le_rpow ap.le (by dsimp [L]; linarith : a≤L) (by norm_num : (0:ℝ)≤1/8))
    have eq : L^((7:ℝ)/8)*L^((1:ℝ)/8)=L := by rw [←Real.rpow_add lp]; norm_num
    dsimp [L] at eq u ⊢; nlinarith only [eq,mul_le_mul_of_nonneg_left u (Real.rpow_nonneg lp.le ((7:ℝ)/8))]
  have large := hA L ((le_max_left A 2).trans (aa.trans (by dsimp [L]; linarith)))
  change L*Real.exp (L^(0:ℝ))*localError v C U (L^((7:ℝ)/8)) L ≤ 1 at large
  have h1 := (localError_mono (lo := a) vp cp U1 (show b≤L from ba)).1
  have h2 := (localError_mono (lo := a) vp cp U1 (show b≤L from ba)).2
  have h3 : localError v C U a L≤localError v C U (L^((7:ℝ)/8)) L := by
    have den := one_le_vkDen (by linarith : 0≤U)
    have lg := Real.log_nonneg (by linarith : 1≤U+2)
    dsimp [localError,stripBound]; gcongr
  have cost : (b-a)*localError v C U a b≤1 := by
    apply le_trans _ large
    apply mul_le_mul _ (h2.trans h3) h1 (by positivity)
    have one := Real.one_le_exp (Real.rpow_nonneg lp.le (0:ℝ))
    dsimp [L] at ba ⊢; nlinarith only [ba,ap,mul_le_mul_of_nonneg_left one lp.le]
  have g := H U a b t U1 ap ab tn (by linarith)
  have hp := abs_pos.mpr tn
  rw [le_div_iff₀ ap]; apply (mul_le_mul_of_nonneg_right g ap.le).trans
  rw [mul_comm (a⁻¹),mul_assoc,inv_mul_cancel₀ ap.ne',mul_one]
  dsimp [K]
  have ea := le_abs_self endpointCost
  have pa := le_abs_self (poleSize 0)
  have na := le_abs_self (∑' n,nonprime n)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right cost hp.le,mul_le_mul_of_nonneg_right ea hp.le,
    mul_le_mul_of_nonneg_right na (mul_nonneg m.le hp.le),pa,mul_nonneg (abs_nonneg endpointCost) hp.le,
    mul_nonneg (abs_nonneg (poleSize 0)) hp.le,mul_nonneg (abs_nonneg (∑' n,nonprime n)) m.le,mul_nonneg m.le hp.le,abs_nonneg endpointCost,hp,m]
end MR2016
