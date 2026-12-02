import PhasePrefixes
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open Salt.ExpSum Finset Real
namespace ShortPrimes

private theorem phase_scale (N k : ℕ) (hk : k=2 ∨ k=3) (hN : 3 ≤ N) :
    let m := (N:ℝ)
    let r := m^k*((k-1).factorial:ℝ)/(2*π*(2*m+k)^k)
    1/256 ≤ r ∧ r ≤ 1 := by
  have mp : (3:ℝ) ≤ N := by exact_mod_cast hN
  dsimp only
  have hfac : (1:ℝ) ≤ (k-1).factorial ∧ ((k-1).factorial:ℝ) ≤ 2 := by rcases hk with rfl|rfl <;> norm_num [Nat.factorial]
  have kn : (k:ℝ) ≤ N := by rcases hk with rfl|rfl <;> norm_num <;> linarith
  have dp : 0 < 2*π*(2*(N:ℝ)+k)^k := by positivity
  have a : (2*(N:ℝ)+k)^k ≤ (3*(N:ℝ))^k := pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [mul_pow] at a
  have b : (3:ℝ)^k ≤ 27 := by rcases hk with rfl|rfl <;> norm_num
  have dd := (mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_right b (by positivity))) (by positivity : 0 ≤ 2*π)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [pi_lt_four] : 2*π ≤ 8) (show 0 ≤ 27*(N:ℝ)^k by positivity))
  have lo := mul_le_mul_of_nonneg_left hfac.1 (pow_nonneg (Nat.cast_nonneg N) k)
  have hi := mul_le_mul_of_nonneg_left hfac.2 (pow_nonneg (Nat.cast_nonneg N) k)
  have den2 := mul_le_mul (show (2:ℝ) ≤ 2*π by linarith [pi_gt_three])
    (pow_le_pow_left₀ (Nat.cast_nonneg N) (by linarith [Nat.cast_nonneg (α:=ℝ) k] : (N:ℝ) ≤ 2*N+k) k)
    (pow_nonneg (Nat.cast_nonneg N) k) (by positivity)
  exact ⟨(le_div_iff₀ dp).mpr (by nlinarith only [lo,dd,pow_nonneg (Nat.cast_nonneg (α:=ℝ) N) k]),
    (div_le_one dp).mpr (by linarith only [hi,den2])⟩

private theorem scale_term {m t r : ℝ} (hm : 0 < m) (ht : 0 < t) (hr : 1/256 ≤ r) (hr' : r ≤ 1)
    (k u p : ℝ) (hp : -1 ≤ p) :
    m^u*(r*t*m^(-k))^p ≤ 256*t^p*m^(u-k*p) := by
  have rp : 0 < r := by linarith
  have rr := Real.rpow_le_rpow_of_exponent_ge rp hr' hp
  rw [Real.rpow_neg_one] at rr
  have rB : r^p ≤ 256 := rr.trans ((inv_le_comm₀ rp (by norm_num)).mpr (by norm_num at hr ⊢;exact hr))
  rw [Real.mul_rpow (mul_pos rp ht).le (Real.rpow_nonneg hm.le _),Real.mul_rpow rp.le ht.le,← Real.rpow_mul hm.le]
  calc
    _ = r^p*t^p*(m^u*m^(-k*p)) := by ring
    _ ≤ 256*t^p*(m^u*m^(-k*p)) := by gcongr
    _ = _ := by rw [← Real.rpow_add hm];ring_nf

/-- Weighted dyadic block with both derivative-test terms retained. -/
theorem derivative_weighted_block (t : ℝ) (ht : 0 < t) (N k : ℕ) (hN : 3 ≤ N)
    (hk : k=2 ∨ k=3) :
    let m := (N:ℝ)
    let a := 1/((2:ℝ)^k-2)
    let b := 1-4/(2:ℝ)^k
    ‖∑ n ∈ Ioc N (2*N), (n:ℂ)^(-((1/2:ℂ)+(t:ℂ)*Complex.I))‖ ≤ (144*256)*(t^a*m^(1/2-k*a)+t^(-a)*m^(b-1/2+k*a)) := by
  let m := (N:ℝ)
  let a := 1/((2:ℝ)^k-2)
  let b := 1-4/(2:ℝ)^k
  let r := m^k*((k-1).factorial:ℝ)/(2*π*(2*m+k)^k)
  let lam := r*t*m^(-(k:ℝ))
  have mp : 0 < m := by dsimp [m];exact_mod_cast (show 0 < N by omega)
  have sc := phase_scale N k hk hN
  change 1/256 ≤ r ∧ r ≤ 1 at sc
  have ap : 0 ≤ a ∧ a ≤ 1 := by rcases hk with rfl|rfl <;> norm_num [a]
  have lid : lam = t/(2*π)*((k-1).factorial:ℝ)*(((2*N+k:ℕ):ℝ)^k)⁻¹ := by
    dsimp [lam,r];rw [Real.rpow_neg mp.le,Real.rpow_natCast];push_cast
    dsimp [m];field_simp [(show (N:ℝ)≠0 from mp.ne')]
  have lp : 0 ≤ lam := by dsimp [lam];exact mul_nonneg (mul_nonneg (by linarith [sc.1]) ht.le) (Real.rpow_nonneg mp.le _)
  let B := 144*(m*lam^a+m^b*lam^(-a))
  have Bp : 0 ≤ B := by dsimp [B];positivity
  have W := zeta_weighted_block (1/2) t (by norm_num) N (2*N) (by omega) (by omega) B Bp
    (fun y h1 h2 => zeta_block_vdC_prefix k (by omega) t N lam y ht (by omega) lid h1 (by exact_mod_cast h2))
  push_cast at W
  change ‖∑ n ∈ Ioc N (2*N), (n:ℂ)^(-((1/2:ℂ)+(t:ℂ)*Complex.I))‖ ≤ m^(-(1/2):ℝ)*B at W
  have h1 := scale_term mp ht sc.1 sc.2 k (1/2) a (by linarith [ap.1])
  have h2 := scale_term mp ht sc.1 sc.2 k (b-1/2) (-a) (by linarith [ap.2])
  change m^(1/2:ℝ)*lam^a ≤ _ at h1
  change m^(b-1/2)*lam^(-a) ≤ _ at h2
  rw [show b-1/2-(k:ℝ)*(-a)=b-1/2+k*a by ring] at h2
  have aa : m^(-(1/2):ℝ)*m=m^(1/2:ℝ) := by rw [← Real.rpow_add_one mp.ne'];norm_num
  have bb : m^(-(1/2):ℝ)*m^b=m^(b-1/2) := by rw [← Real.rpow_add mp];ring_nf
  apply W.trans
  change m^(-(1/2):ℝ)*B ≤ _
  dsimp only [B]
  calc
    _ = 144*((m^(-(1/2):ℝ)*m)*lam^a+(m^(-(1/2):ℝ)*m^b)*lam^(-a)) := by ring
    _ ≤ _ := by rw [aa,bb];linarith only [h1,h2]
end ShortPrimes
