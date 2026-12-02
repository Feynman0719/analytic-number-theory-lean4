import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic
noncomputable section
open Complex Set Filter ArithmeticFunction
open scoped Topology
namespace Levinson.Young

def dirPower (z : ℂ) := toArithmeticFunction (fun n : ℕ ↦ 1/(n:ℂ)^z)
def divisorFactor (v a : ℂ) : ArithmeticFunction ℂ :=
  ((moebius : ArithmeticFunction ℂ).pmul (dirPower v)) * dirPower a
/-- Group the diagonal by q=hm=kn. The two independent divisor sums choose
(h,m) and (k,n) from the divisors antidiagonal of this same q. -/
def diagonalCoeff (v a u b : ℂ) : ArithmeticFunction ℂ :=
  (divisorFactor v a).pmul (divisorFactor u b)
def diagonalSeries (v a u b : ℂ) := ∑' q : ℕ, diagonalCoeff v a u b q

theorem dirPower_apply (z : ℂ) {n : ℕ} (hn : n≠0) : dirPower z n = 1/(n:ℂ)^z := by
  simp [dirPower,toArithmeticFunction,hn]
theorem dirPower_mul (z : ℂ) (m n : ℕ) : dirPower z (m*n)=dirPower z m*dirPower z n := by
  rcases eq_or_ne m 0 with rfl|hm
  · simp
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  rw [dirPower_apply _ (mul_ne_zero hm hn),dirPower_apply _ hm,dirPower_apply _ hn]
  have eq := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) n) z
  push_cast at eq ⊢
  rw [eq]; ring
theorem dirPower_mult (z : ℂ) : (dirPower z).IsMultiplicative :=
  ⟨by simp [dirPower_apply],fun {_ _} _ ↦ dirPower_mul z _ _⟩
theorem diagonal_mult (v a u b : ℂ) : (diagonalCoeff v a u b).IsMultiplicative :=
  ((isMultiplicative_moebius.intCast.pmul (dirPower_mult v)).mul (dirPower_mult a)).pmul
    ((isMultiplicative_moebius.intCast.pmul (dirPower_mult u)).mul (dirPower_mult b))

private theorem dirPower_pow (a : ℂ) (p k : ℕ) : dirPower a (p^k)=dirPower a p^k := by
  induction k with
  | zero => simpa using (dirPower_mult a).map_one
  | succ k ih => rw [pow_succ,dirPower_mul,ih,pow_succ]

theorem divisorFactor_prime_power (a v : ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divisorFactor v a (p^(k+1)) = (dirPower a p-dirPower v p)*dirPower a p^k := by
  rw [divisorFactor, ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun h m ↦ ((moebius : ArithmeticFunction ℂ).pmul (dirPower v)) h * dirPower a m),
    Nat.sum_divisors_prime_pow hp]
  rw [Finset.sum_range_succ' _ (k+1),Finset.sum_range_succ' _ k]
  have rest : (∑ j ∈ Finset.range k, ((moebius : ArithmeticFunction ℂ).pmul (dirPower v)) (p^(j+1+1)) *
      dirPower a (p^(k+1)/p^(j+1+1))) = 0 := Finset.sum_eq_zero fun j _ ↦ by
    simp [pmul_apply,ArithmeticFunction.moebius_apply_prime_pow hp (by omega : j+1+1≠0)]
  rw [rest]
  have q : p^(k+1)/p=p^k := by rw [pow_succ,Nat.mul_div_cancel _ hp.pos]
  simp only [zero_add,pow_one,pow_zero,Nat.div_one,q,pmul_apply,intCoe_apply,moebius_apply_prime hp,
    Int.cast_neg,Int.cast_one,moebius_apply_one,(dirPower_mult v).map_one,one_mul,dirPower_pow]
  ring

/-- The local factor in terms of the four prime weights (h,m,k,n). -/
def localEuler (H M K N : ℂ) := (1+H*K-H*N-K*M)/(1-M*N)
def correction (H M K N : ℂ) := (1+H*K-H*N-K*M)*(1-H*K)/((1-H*N)*(1-K*M))

theorem localEuler_sum {p : ℕ} (hp : p.Prime) (v a u b : ℂ)
    (h : ‖dirPower a p * dirPower b p‖ < 1) :
    HasSum (fun k : ℕ ↦ diagonalCoeff v a u b (p^k))
      (localEuler (dirPower v p) (dirPower a p) (dirPower u p) (dirPower b p)) := by
  let H := dirPower v p
  let M := dirPower a p
  let K := dirPower u p
  let N := dirPower b p
  have tail := (hasSum_geometric_of_norm_lt_one h).mul_left ((M-H)*(N-K))
  have tail' : HasSum (fun k : ℕ ↦ diagonalCoeff v a u b (p^(k+1))) (((M-H)*(N-K))*(1-M*N)⁻¹) := by
    convert tail using 1
    ext k
    simp only [diagonalCoeff,pmul_apply,divisorFactor_prime_power _ _ hp,mul_pow,H,M,K,N]
    ring
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [Finset.sum_range_one,pow_zero,(diagonal_mult v a u b).map_one]
  convert tail' using 1
  have hne : 1-M*N ≠ 0 := sub_ne_zero.mpr (fun e ↦ by change ‖M*N‖<1 at h; rw [← e,norm_one] at h; linarith)
  change localEuler H M K N - 1 = _
  unfold localEuler
  rw [← div_eq_mul_inv,div_sub_one hne,div_left_inj₀ hne]
  ring

theorem correction_sub_one (H M K N : ℂ) (hx : 1-H*N≠0) (hy : 1-K*M≠0) :
    correction H M K N - 1 = -(H*K)*(H-M)*(K-N)/((1-H*N)*(1-K*M)) := by
  unfold correction
  field_simp
  ring

theorem dirPower_norm (z : ℂ) {n : ℕ} (hn : 0<n) :
    ‖dirPower z n‖=(n:ℝ)^(-z.re) := by
  rw [dirPower_apply _ hn.ne',one_div,← Complex.cpow_neg,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn),Complex.neg_re]

theorem divisor_bound {v a : ℂ} (da : 1<a.re-v.re) {q : ℕ} (hq : 0<q) :
    ‖divisorFactor v a q‖ ≤ (q:ℝ)^(-v.re)*(∑' m : ℕ, (m:ℝ)^(v.re-a.re)) := by
  rw [divisorFactor,ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun h m ↦ ((moebius : ArithmeticFunction ℂ).pmul (dirPower v)) h * dirPower a m)]
  apply (norm_sum_le ..).trans
  let f := fun m : ℕ ↦ (m:ℝ)^(v.re-a.re)
  have sf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  calc
    _ ≤ ∑ m ∈ q.divisors, (q:ℝ)^(-v.re)*f m := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨dv,_⟩ := Nat.mem_divisors.mp hm
      have mp := Nat.pos_of_mem_divisors hm
      have hd : 0<q/m := Nat.div_pos (Nat.le_of_dvd hq dv) mp
      rw [pmul_apply,norm_mul,norm_mul,dirPower_norm _ hd,dirPower_norm _ mp]
      have mo : ‖(moebius : ArithmeticFunction ℂ) (q/m)‖ ≤ 1 := by
        simp only [intCoe_apply,Complex.norm_intCast]
        exact_mod_cast (abs_moebius_le_one (n:=q/m))
      apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) mo) (by positivity)).trans_eq
      have eq : (q:ℝ)=(q/m:ℕ)*(m:ℝ) := by exact_mod_cast (Nat.div_mul_cancel dv).symm
      dsimp [f]
      conv_rhs => lhs; rw [eq,Real.mul_rpow (by positivity) (by positivity)]
      rw [mul_assoc,← Real.rpow_add (by exact_mod_cast mp : 0<(m:ℝ))]
      ring_nf
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sf.sum_le_tsum _ (fun _ _ ↦ by dsimp [f]; positivity)) (by positivity)

theorem diagonal_abs {v a u b : ℂ} (da : 1<a.re-v.re) (db : 1<b.re-u.re)
    (duv : 1<v.re+u.re) : Summable (fun q : ℕ ↦ ‖diagonalCoeff v a u b q‖) := by
  let C := (∑' m : ℕ, (m:ℝ)^(v.re-a.re))*(∑' m : ℕ, (m:ℝ)^(u.re-b.re))
  have sum := (Real.summable_nat_rpow.mpr (show -(v.re+u.re)< -1 by linarith)).mul_right C
  apply sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro q
  rcases q.eq_zero_or_pos with rfl|hq
  · change ‖diagonalCoeff v a u b 0‖ ≤ (0:ℝ)^(-(v.re+u.re))*C
    rw [(diagonalCoeff v a u b).map_zero,norm_zero,Real.zero_rpow (by linarith),zero_mul]
  · rw [diagonalCoeff,pmul_apply,norm_mul]
    refine (mul_le_mul (divisor_bound da hq) (divisor_bound db hq) (norm_nonneg _) ((norm_nonneg _).trans (divisor_bound da hq))).trans_eq ?_
    dsimp [C]
    rw [neg_add,Real.rpow_add (by exact_mod_cast hq : 0<(q:ℝ))]
    ring

def arithFactor (v a u b : ℂ) := ∏' p : Nat.Primes,
  correction (dirPower v p) (dirPower a p) (dirPower u p) (dirPower b p)

theorem dirPower_add (a b : ℂ) {n : ℕ} (hn : n≠0) :
    dirPower (a+b) n=dirPower a n*dirPower b n := by
  rw [dirPower_apply _ hn,dirPower_apply _ hn,dirPower_apply _ hn,
    Complex.cpow_add a b (by exact_mod_cast hn)]
  ring

private theorem one_sub_prime_ne {z : ℂ} (hz : 0<z.re) (p : Nat.Primes) :
    1-dirPower z p ≠ 0 := sub_ne_zero.mpr fun eq ↦ by
  have e := congrArg norm eq
  rw [norm_one,dirPower_norm z p.prop.pos] at e
  linarith [Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt : 1<(p:ℝ)) (neg_lt_zero.mpr hz)]

/-- The absolutely convergent initial lines allow Re(v),Re(u) just above 1/2.
The Mellin abscissa in the two longer factors can be taken to be 2. -/
theorem diagonal_euler {v a u b : ℂ} (da : 1<a.re-v.re) (db : 1<b.re-u.re)
    (duv : 1<v.re+u.re) :
    diagonalSeries v a u b = riemannZeta (v+u)*riemannZeta (a+b) /
      (riemannZeta (v+b)*riemannZeta (u+a))*arithFactor v a u b := by
  have huv : 1<(v+u).re := duv
  have hab : 1<(a+b).re := by simp; linarith
  have hvb : 1<(v+b).re := by simp; linarith
  have hua : 1<(u+a).re := by simp; linarith
  have zprod {x y : ℂ} (h : 1<(x+y).re) :
      HasProd (fun p : Nat.Primes ↦ (1-dirPower x p*dirPower y p)⁻¹) (riemannZeta (x+y)) := by
    convert riemannZeta_eulerProduct_hasProd h using 2 with p
    rw [← dirPower_add _ _ p.prop.ne_zero,dirPower_apply _ p.prop.ne_zero,Complex.cpow_neg,one_div]
  have diag := (diagonal_mult v a u b).eulerProduct_hasProd (diagonal_abs da db duv)
  have D : HasProd (fun p : Nat.Primes ↦ localEuler (dirPower v p) (dirPower a p) (dirPower u p) (dirPower b p)) (diagonalSeries v a u b) := by
    unfold diagonalSeries
    convert diag using 2 with p
    apply (localEuler_sum p.prop v a u b ?_).tsum_eq.symm
    rw [← dirPower_add _ _ p.prop.ne_zero,dirPower_norm _ p.prop.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
  have E := (((D.mul (zprod hvb)).mul (zprod hua)).div₀ ((zprod huv).mul (zprod hab))
    (mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re huv) (riemannZeta_ne_zero_of_one_lt_re hab)))
  have corr : arithFactor v a u b = diagonalSeries v a u b * riemannZeta (v+b) * riemannZeta (u+a) / (riemannZeta (v+u)*riemannZeta (a+b)) := by
    refine Eq.trans ?_ E.tprod_eq
    unfold arithFactor
    apply tprod_congr
    intro p
    have nz {x y : ℂ} (h : 1<(x+y).re) : 1-dirPower x p*dirPower y p ≠0 := by
      rw [← dirPower_add _ _ p.prop.ne_zero]; exact one_sub_prime_ne (by linarith) p
    unfold correction localEuler
    field_simp [nz huv,nz hab,nz hvb,nz hua,nz (show 1<(b+a).re by simpa [add_comm] using hab)]
  rw [corr]
  field_simp [riemannZeta_ne_zero_of_one_lt_re huv,riemannZeta_ne_zero_of_one_lt_re hab,
    riemannZeta_ne_zero_of_one_lt_re hvb,riemannZeta_ne_zero_of_one_lt_re hua]

private def cap : ℝ := (2:ℝ)^(-(3/8:ℝ))
private def primeMajor (p : Nat.Primes) : ℝ := (4/(1-cap^2)^2)*(p:ℝ)^(-(3/2:ℝ))
private theorem cap_small : cap < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
private theorem major_summable : Summable primeMajor := by
  apply Summable.mul_left
  exact (Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ)< -1)).comp_injective Subtype.val_injective

private theorem weight_bd {a : ℂ} (ha : 3/8 ≤ a.re) (p : Nat.Primes) :
    ‖dirPower a p‖ ≤ (p:ℝ)^(-(3/8:ℝ)) := by
  rw [dirPower_norm _ p.prop.pos]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (by linarith)

private theorem prime_cap (p : Nat.Primes) : (p:ℝ)^(-(3/8:ℝ)) ≤ cap :=
  Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast p.prop.two_le) (by norm_num)

private theorem denom_lower {H N : ℂ} (h : ‖H‖≤cap) (n : ‖N‖≤cap) :
    0<1-cap^2 ∧ 1-cap^2 ≤ ‖1-H*N‖ := by
  have pos : 0≤cap := by dsimp [cap]; positivity
  have bd := mul_le_mul h n (norm_nonneg _) pos
  have tri := norm_sub_norm_le (1:ℂ) (H*N)
  rw [norm_one,norm_mul] at tri
  constructor
  · nlinarith [sq_nonneg (1-cap),mul_pos (by linarith [cap_small] : 0<1-cap) (by linarith : 0<1+cap)]
  · nlinarith

theorem primeCorrection_bound (p : Nat.Primes) {v a u b : ℂ}
    (hv : 3/8 ≤ v.re) (ha : 3/8 ≤ a.re) (hu : 3/8 ≤ u.re) (hb : 3/8 ≤ b.re) :
    ‖correction (dirPower v p) (dirPower a p) (dirPower u p) (dirPower b p)-1‖ ≤ primeMajor p := by
  let H := dirPower v p
  let M := dirPower a p
  let K := dirPower u p
  let N := dirPower b p
  let r := (p:ℝ)^(-(3/8:ℝ))
  have r0 : 0≤r := by dsimp [r]; positivity
  have h : ‖H‖≤r := weight_bd hv p
  have m : ‖M‖≤r := weight_bd ha p
  have k : ‖K‖≤r := weight_bd hu p
  have n : ‖N‖≤r := weight_bd hb p
  have dl := denom_lower (h.trans (prime_cap p)) (n.trans (prime_cap p))
  have dr := denom_lower (k.trans (prime_cap p)) (m.trans (prime_cap p))
  change ‖correction H M K N-1‖ ≤ _
  rw [correction_sub_one _ _ _ _ (norm_pos_iff.mp (dl.1.trans_le dl.2)) (norm_pos_iff.mp (dr.1.trans_le dr.2)),norm_div,norm_mul,norm_mul,norm_neg,norm_mul,norm_mul]
  have dif1 : ‖H-M‖ ≤ 2*r := by linarith [norm_sub_le H M]
  have dif2 : ‖K-N‖ ≤ 2*r := by linarith [norm_sub_le K N]
  calc
    _ ≤ (r*r*(2*r)*(2*r))/((1-cap^2)*(1-cap^2)) := by
      apply div_le_div₀ (by positivity) _ (mul_pos dl.1 dr.1) (mul_le_mul dl.2 dr.2 dr.1.le ((le_of_lt dl.1).trans dl.2))
      gcongr
    _ = (4/(1-cap^2)^2)*r^4 := by ring
    _ = _ := by
      dsimp only [r,primeMajor]
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num

private theorem dirPower_entire (p : Nat.Primes) : Differentiable ℂ (fun z : ℂ ↦ dirPower z p) := by
  simp only [dirPower_apply _ p.prop.ne_zero,one_div,← Complex.cpow_neg]
  fun_prop (disch := first | left; exact_mod_cast p.prop.ne_zero | exact_mod_cast p.prop.ne_zero)

theorem correction_path {U : Set ℂ} {v a u b : ℂ → ℂ}
    (dv : DifferentiableOn ℂ v U) (da : DifferentiableOn ℂ a U)
    (du : DifferentiableOn ℂ u U) (db : DifferentiableOn ℂ b U)
    (region : ∀ z ∈ U, 3/8 ≤ (v z).re ∧ 3/8 ≤ (a z).re ∧ 3/8 ≤ (u z).re ∧ 3/8 ≤ (b z).re)
    (p : Nat.Primes) : DifferentiableOn ℂ (fun z ↦ correction (dirPower (v z) p)
      (dirPower (a z) p) (dirPower (u z) p) (dirPower (b z) p)) U := by
  have comp {f : ℂ → ℂ} (df : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun z ↦ dirPower (f z) p) U := (dirPower_entire p).comp_differentiableOn df
  have H := comp dv
  have M := comp da
  have K := comp du
  have N := comp db
  have one : DifferentiableOn ℂ (fun _ : ℂ ↦ (1:ℂ)) U := differentiableOn_const 1
  unfold correction
  apply DifferentiableOn.fun_div
  · exact (((one.fun_add (H.fun_mul K)).fun_sub (H.fun_mul N)).fun_sub (K.fun_mul M)).fun_mul
      (one.fun_sub (H.fun_mul K))
  · exact (one.fun_sub (H.fun_mul N)).fun_mul (one.fun_sub (K.fun_mul M))
  · intro z hz
    obtain ⟨hv,ha,hu,hb⟩ := region z hz
    have low {x y : ℂ} (hx : 3/8≤x.re) (hy : 3/8≤y.re) : 1-dirPower x p*dirPower y p≠0 := by
      have bd := denom_lower ((weight_bd hx p).trans (prime_cap p)) ((weight_bd hy p).trans (prime_cap p))
      exact norm_pos_iff.mp (bd.1.trans_le bd.2)
    exact mul_ne_zero (low hv hb) (low hu ha)

/-- Local uniform convergence and holomorphy along any four holomorphic paths
inside the domain Re > 3/8. The bound is independent of the imaginary parts. -/
theorem arithFactor_regular {U : Set ℂ} (hU : IsOpen U) {v a u b : ℂ → ℂ}
    (dv : DifferentiableOn ℂ v U) (da : DifferentiableOn ℂ a U)
    (du : DifferentiableOn ℂ u U) (db : DifferentiableOn ℂ b U)
    (region : ∀ z ∈ U, 3/8 ≤ (v z).re ∧ 3/8 ≤ (a z).re ∧ 3/8 ≤ (u z).re ∧ 3/8 ≤ (b z).re) :
    DifferentiableOn ℂ (fun z ↦ arithFactor (v z) (a z) (u z) (b z)) U := by
  let f := fun (p : Nat.Primes) z ↦ correction (dirPower (v z) p) (dirPower (a z) p)
    (dirPower (u z) p) (dirPower (b z) p)
  have df (p) : DifferentiableOn ℂ (f p) U := correction_path dv da du db region p
  have maj (p : Nat.Primes) (z) (hz : z ∈ U) : ‖f p z-1‖≤primeMajor p := by
    obtain ⟨hv,ha,hu,hb⟩ := region z hz
    exact primeCorrection_bound p hv ha hu hb
  have cv := Summable.hasProdLocallyUniformlyOn_one_add (f:=fun p z ↦ f p z-1) hU major_summable
    (Eventually.of_forall maj) (fun p ↦ (df p).continuousOn.sub continuousOn_const)
  simp only [add_sub_cancel] at cv
  apply cv.differentiableOn _ hU
  exact Eventually.of_forall fun s ↦ DifferentiableOn.fun_finsetProd fun p _ ↦ df p

theorem arithFactor_at_origin :
    arithFactor (1/2) (1/2) (1/2) (1/2)=1 := by
  unfold arithFactor
  refine Eq.trans ?_ (show (∏' _ : Nat.Primes, (1:ℂ))=1 from tprod_one)
  apply tprod_congr
  intro p
  have h := one_sub_prime_ne (z := (1/2:ℂ)+(1/2:ℂ)) (by norm_num) p
  rw [dirPower_add _ _ p.prop.ne_zero] at h
  apply sub_eq_zero.mp
  rw [correction_sub_one _ _ _ _ h h]
  simp

theorem arithFactor_bounded : ∃ C : ℝ, 1≤C ∧ ∀ v a u b : ℂ,
    3/8≤v.re → 3/8≤a.re → 3/8≤u.re → 3/8≤b.re → ‖arithFactor v a u b‖≤C := by
  let C := Real.exp (∑' p, primeMajor p)
  have maj0 (p) : 0≤primeMajor p := by dsimp [primeMajor]; positivity
  refine ⟨C,Real.one_le_exp (tsum_nonneg maj0),?_⟩
  intro v a u b hv ha hu hb
  let f := fun p : Nat.Primes ↦ correction (dirPower v p) (dirPower a p) (dirPower u p) (dirPower b p)
  have bd (p) : ‖f p-1‖≤primeMajor p := primeCorrection_bound p hv ha hu hb
  have sc := major_summable.of_nonneg_of_le (fun p ↦ norm_nonneg (f p-1)) bd
  have mp := multipliable_one_add_of_summable sc
  simp only [add_sub_cancel] at mp
  apply le_of_tendsto mp.hasProd.norm
  filter_upwards with S
  calc
    (∏ p ∈ S, ‖f p‖) ≤ ∏ p ∈ S, (1+primeMajor p) := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p _ ↦ ?_
      have tr := norm_sub_norm_le (f p) 1
      rw [norm_one] at tr; linarith [bd p]
    _ ≤ Real.exp (∑ p ∈ S, primeMajor p) := Real.prod_one_add_le_exp_sum _ maj0
    _ ≤ C := Real.exp_le_exp.mpr (major_summable.sum_le_tsum _ fun _ _ ↦ maj0 _)
end Levinson.Young
