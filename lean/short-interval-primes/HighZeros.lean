import HighMass
import ZeroEnvelope
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Complex Filter Set Ingham Real
open scoped Topology ComplexConjugate
namespace ShortPrimes

theorem high_mass_tendsto (region : PowerRegion) {q : ℝ} (qp : 0<q) (ql : q<3/8)
    (U : ℝ → ℝ) (cap : ∀ᶠ x in atTop, 2≤U x ∧ U x≤x^q) :
    Tendsto (fun x => mass x ((stripZeros_finite (U x)).toFinset.filter (fun p => 7/8<p.re))) atTop (𝓝 0) := by
  classical
  let η := (1/q-8/3)/2
  have invq : 8/3 < 1/q := (lt_div_iff₀ qp).mpr (by linarith)
  have ep : 0<η := by dsimp [η];linarith
  have kq : (8/3+η)*q<1 := by
    have h : 8/3+η<1/q := by dsimp [η];linarith
    exact (lt_div_iff₀ qp).mp h
  let k := 1-(8/3+η)*q
  have kp : 0<k := by dsimp [k];linarith
  let A := 8/k
  have ap : 0<A := by dsimp [A];positivity
  obtain ⟨K,kp',H⟩ := high_mass_bound ep (show q≤1 by linarith) kq
  let B := fun x : ℝ => 16*K/(Real.log x)^4
  have lim : Tendsto B atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (4:ℕ)≠0)).comp Real.tendsto_log_atTop)
  have axisLim := bounded_height_mass 0
  have upper := (lim.add lim).add axisLim
  simp only [add_zero] at upper
  apply squeeze_zero' _ _ upper
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx;unfold mass;positivity
  filter_upwards [cap,zero_envelope region A ap,eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 2] with x hu env hx hl
  let l := Real.log x
  let b := 1-A*Real.log l/l
  have lp : 0<l := by dsimp [l];linarith
  have xp : 0<x := by linarith
  have ux : U x≤x := hu.2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤x) (by linarith : q≤1))
  have den : x^(k*(1-b))=l^8 := by
    rw [Real.rpow_def_of_pos xp]
    have ex : Real.log x*(k*(1-b))=8*Real.log l := by change l*(k*(1-b))=8*Real.log l;dsimp [b,A];field_simp;ring
    rw [ex,show (8:ℝ)*Real.log l=Real.log (l^8) by rw [Real.log_pow];norm_num,Real.exp_log (by positivity)]
  let S := (stripZeros_finite (U x)).toFinset.filter (fun p => 7/8<p.re)
  let P := S.filter (fun p => 0<p.im)
  let N := (S.filter (fun p => ¬0<p.im)).filter (fun p => p.im≠0)
  let R := (S.filter (fun p => ¬0<p.im)).filter (fun p => ¬p.im≠0)
  have info (p : ℂ) (hp : p∈S) : p∈stripZeros (U x) ∧ 7/8<p.re := by simpa [S] using hp
  have bound (Z : Finset ℂ) (mem : ∀ p ∈ Z, p∈zeroRegion (7/8) (U x) ∧ p.re≤b) :
      mass x Z≤B x := by
    have z := H x (U x) b env.1 env.2.1 hx hu.1 hu.2 Z mem
    change mass x Z ≤ K*(1+l)^4/x^(k*(1-b)) at z
    rw [den] at z
    apply z.trans
    change K*(1+l)^4/l^8 ≤ 16*K/l^4
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (1+l)^4≤(2*l)^4 := pow_le_pow_left₀ (by linarith) (by dsimp [l];linarith) _
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h kp'.le) (pow_nonneg lp.le 4)]
  have pos := bound P (by
    intro p hp;obtain ⟨m,hi⟩ := Finset.mem_filter.mp hp;obtain ⟨⟨_,_,v,z⟩,r⟩ := info p m
    exact ⟨⟨z,r.le,hi,(le_abs_self _).trans v⟩,env.2.2 p z (v.trans ux)⟩)
  have neg := bound (N.image (fun p => conj p)) (by
    intro p hp; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hn,ne⟩ := Finset.mem_filter.mp hv;obtain ⟨m,hi⟩ := Finset.mem_filter.mp hn
    obtain ⟨⟨_,_,lU,z⟩,r⟩ := info v m
    exact ⟨⟨by rw [riemannZeta_conj,z,map_zero],r.le,by simp only [conj_im];exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hi) ne),
      (neg_le_abs _).trans lU⟩,env.2.2 v z (lU.trans ux)⟩)
  have negeq : mass x (N.image (fun p => conj p))=mass x N := by
    unfold mass;rw [Finset.sum_image (starRingEnd ℂ).injective.injOn]
    apply Finset.sum_congr rfl;intro p hp
    rw [zeta_multiplicity_conj (info p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1.2.2.2,conj_re]
  rw [negeq] at neg
  have axis : mass x R ≤ mass x (stripZeros_finite 0).toFinset := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp;obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hp
      have r := (info p (Finset.mem_filter.mp mem).1).1
      exact (stripZeros_finite 0).mem_toFinset.mpr ⟨r.1,r.2.1,by simp [not_ne_iff.mp eq],r.2.2.2⟩
    · intro p _ _;exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg xp.le _)
  have split : mass x S=mass x P+(mass x N+mass x R) := by
    unfold mass
    rw [show (∑ p ∈ N, _) + ∑ p ∈ R, _ = _ from Finset.sum_filter_add_sum_filter_not _ _ _]
    exact (Finset.sum_filter_add_sum_filter_not S _ _).symm
  change mass x S ≤ B x+B x+mass x (stripZeros_finite 0).toFinset
  rw [split];linarith

theorem track_a_of_power_region (region : PowerRegion) : TrackATarget := by
  apply track_a_iff_high_zeros.mpr
  intro b lo hi
  let U := inghamHeight b lo hi
  obtain ⟨a,ab,al,cap⟩ := inghamHeight_scale lo hi
  let q := (a+3/8)/2
  have ap : 0<a := by linarith
  have aq : a<q := by dsimp [q];linarith
  have ql : q<3/8 := by dsimp [q];linarith
  have ulim : ∀ᶠ x in atTop, 2≤U x ∧ U x≤x^q := by
    filter_upwards [cap,(tendsto_rpow_atTop ap).eventually_ge_atTop 2,
      (tendsto_rpow_atTop (sub_pos.mpr aq)).eventually_ge_atTop 2,eventually_gt_atTop (0:ℝ)] with x h lower extra xp
    refine ⟨lower.trans h.1,h.2.trans ?_⟩
    have bound := mul_le_mul_of_nonneg_right extra (Real.rpow_nonneg xp.le a)
    rwa [← Real.rpow_add xp,sub_add_cancel] at bound
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (high_mass_tendsto region (by linarith) ql U ulim)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
  have hh := Real.rpow_pos_of_pos xp b
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,div_le_iff₀ hh]
  unfold highZeroTerm mass;rw [Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum;intro p hp
  have z := (stripZeros_finite (U x)).mem_toFinset.mp (Finset.mem_filter.mp hp).1
  have nz : p≠0 := by intro e;have hz := z.2.2.2;simp [e,riemannZeta_zero] at hz
  rw [norm_mul,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_right (weight_bound xp hh.le nz z.2.1) (Nat.cast_nonneg _)).trans_eq (by ring)
end ShortPrimes
