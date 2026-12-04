import Assembly
import ShapeBounds
open Real FourierTransform SplineGap
noncomputable section
namespace CMQR.ThirdDual
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def gap (A B : List ℤ) : List ℤ :=
  let K : ℤ := (1680*40840709)^2
  let H := [1680,280,126,75]
  zadd (zmulC ((12847520000:ℤ)^2)
    (zadd [K] (zmulC (4*1600000000^2) (0::zmul H H)))) (zmulC (-4*K) (normPoly A B))

def delta : ℝ := (13/1600)
def osc (x : ℝ) := Complex.exp (-2*(π:ℂ)*delta*x*Complex.I)

theorem gridMajorant (p : List ℤ) (positive : ∀ u, 0≤u → u≤1 → 0≤zval (gap (ab p).1 (ab p).2) u)
    (x : ℝ) : 4*‖evalZC p (osc x)‖^2 ≤ (12847520000:ℝ)^2 * (1+4*x^2) := by
  let t := π*delta*x
  let u := sin t^2
  have hu : 0≤u := sq_nonneg _
  have hu' : u≤1 := by dsimp [u]; nlinarith [sin_sq_add_cos_sq t,sq_nonneg (cos t)]
  have ph : osc x = Complex.exp ((-2*t:ℝ)*Complex.I) := by unfold osc t; push_cast; ring_nf
  have un : ‖osc x‖=1 := by rw [ph,Complex.norm_exp_ofReal_mul_I]
  have re : (osc x).re=1-2*u := by rw [ph,Complex.exp_ofReal_mul_I_re]; dsimp [u]; rw [show -2*t=-(2*t) by ring,cos_neg,cos_two_mul]; nlinarith [sin_sq_add_cos_sq t]
  rw [normPolyValue _ un re]
  have cert := positive u hu hu'
  simp only [gap,zaddSpec,zmulCSpec,zmulSpec,zval,Int.cast_zero,Int.cast_ofNat,Int.cast_mul,Int.cast_pow,Int.cast_neg,mul_zero,add_zero] at cert
  have squeeze := chordBound t
  change u*chord u^2 ≤ t^2 at squeeze
  have d : π*delta ≤ (40840709:ℝ)/1600000000 := by unfold delta; linarith [Real.pi_lt_d6]
  have d0 : 0≤π*delta := mul_nonneg pi_pos.le (by norm_num [delta])
  have hh := mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith : -((40840709:ℝ)/1600000000) ≤ π*delta) d) (sq_nonneg x)
  dsimp [t,chord] at squeeze; rw [mul_pow] at squeeze
  nlinarith only [cert,squeeze,hh]
def rLo : ℚ := 1025854003982/1000000000000
def rHi : ℚ := 1025854003983/1000000000000
theorem radiusBox : (rLo:ℝ)≤exp (π*delta) ∧ exp (π*delta)≤(rHi:ℝ) := by
  let lo : ℝ := 3.14159265358979*((13/1600))
  let hi : ℝ := 3.14159265358980*((13/1600))
  have l : lo≤π*delta := by dsimp [lo,delta]; linarith [pi_gt_d20]
  have h : π*delta≤hi := by dsimp [hi,delta]; linarith [pi_lt_d20]
  constructor
  · apply le_trans _ ((sum_le_exp_of_nonneg (by norm_num [lo] : 0≤lo) 8).trans (exp_le_exp.mpr l))
    norm_num [Finset.sum_range_succ,lo,rLo,Nat.factorial]
  · apply (exp_le_exp.mpr h).trans
    apply (Real.exp_bound' (by norm_num [hi] : 0≤hi) (by norm_num [hi]) (by decide : 0<8)).trans
    norm_num [Finset.sum_range_succ,hi,rHi,Nat.factorial]

def errors : List ℚ → List ℤ → ℕ → ℚ
  | j::js,d::ds,n => max |j*rLo^n-d/10000000000| |j*rHi^n-d/10000000000| + errors js ds (n+1)
  | _,_,_ => 0

theorem errorsSound (js : List ℚ) (ds : List ℤ) (n : ℕ) (len : js.length=ds.length)
    (r : ℝ) (hl : (rLo:ℝ)≤r) (hh : r≤(rHi:ℝ)) (z : ℂ) (hz : ‖z‖=1) :
    ‖(r:ℂ)^n*ev js ((r:ℂ)*z)-evalZC ds z/10000000000‖ ≤ (errors js ds n:ℝ) := by
  induction js generalizing ds n with
  | nil =>
    obtain rfl : ds=[] := List.length_eq_zero_iff.mp len.symm
    simp [ev,evalZC,errors]
  | cons j js ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      have hpow := pow_le_pow_left₀ (by norm_num [rLo] : 0≤(rLo:ℝ)) hl n
      have hpow' := pow_le_pow_left₀ ((by norm_num [rLo] : 0≤(rLo:ℝ)).trans hl) hh n
      let edge : ℝ := max |(j:ℝ)*(rLo:ℝ)^n-(d:ℝ)/10000000000| |(j:ℝ)*(rHi:ℝ)^n-(d:ℝ)/10000000000|
      have b0 := abs_le.mp (le_max_left |(j:ℝ)*(rLo:ℝ)^n-(d:ℝ)/10000000000| |(j:ℝ)*(rHi:ℝ)^n-(d:ℝ)/10000000000|)
      have b1 := abs_le.mp (le_max_right |(j:ℝ)*(rLo:ℝ)^n-(d:ℝ)/10000000000| |(j:ℝ)*(rHi:ℝ)^n-(d:ℝ)/10000000000|)
      have e : |(j:ℝ)*r^n-(d:ℝ)/10000000000|≤edge := by
        dsimp [edge]; rw [abs_le]
        rcases le_total 0 (j:ℝ) with hj|hj
        · constructor <;> linarith only [b0.1,b1.2,mul_le_mul_of_nonneg_left hpow hj,mul_le_mul_of_nonneg_left hpow' hj]
        · constructor <;> linarith only [b1.1,b0.2,mul_le_mul_of_nonpos_left hpow hj,mul_le_mul_of_nonpos_left hpow' hj]
      have tail := ih ds (n+1) (by simpa using len)
      have eq : (r:ℂ)^n*ev (j::js) ((r:ℂ)*z)-evalZC (d::ds) z/10000000000 =
          Complex.ofReal ((j:ℝ)*r^n-(d:ℝ)/10000000000) + z*((r:ℂ)^(n+1)*ev js ((r:ℂ)*z)-evalZC ds z/10000000000) := by
        change (r:ℂ)^n*((j:ℂ)+((r:ℂ)*z)*ev js ((r:ℂ)*z))-((d:ℂ)+z*evalZC ds z)/10000000000=_
        push_cast; ring
      rw [eq]; apply (norm_add_le _ _).trans
      rw [norm_mul,hz,one_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (add_le_add e tail).trans_eq
      simp [edge,errors]

theorem radialPolar (x : ℝ) : radial delta x = (exp (π*delta):ℂ)*osc x := by
  unfold radial dir osc; rw [Complex.ofReal_exp,←Complex.exp_add]; congr 1; push_cast; ring
theorem stairNormOfData (vs : List ℚ) (p : List ℤ)
    (len : (jumps vs 1).length=p.length)
    (chk : errors (jumps vs 1) p 0 ≤ 1/10000000)
    (positive : ∀ u, 0≤u → u≤1 → 0≤SplineGap.zval (gap (ab p).1 (ab p).2) u)
    (x : ℝ) :
    2*π*‖𝓕 (fun t => (stair delta vs 1 0 t:ℂ)) x‖ ≤ (3211881/2500000) := by
  let z := osc x
  have un : ‖z‖=1 := by simp [z,osc,Complex.norm_exp,Complex.mul_re]
  have err := errorsSound (jumps vs 1) p 0 len _ radiusBox.1 radiusBox.2 z un
  have chk' : (errors (jumps vs 1) p 0:ℝ) ≤ 1/10000000 := by
    have h := (Rat.cast_le (K:=ℝ)).2 chk
    push_cast at h; exact h
  change ‖_ ^ 0 * ev _ ((exp (π*delta):ℂ)*osc x) - _‖ ≤ _ at err
  rw [pow_zero,one_mul,← radialPolar] at err
  have triangle := norm_le_insert' (ev (jumps vs 1) (radial delta x)) (evalZC p z/10000000000)
  have dn : ‖dir x‖^2 = 1+4*x^2 := by
    rw [Complex.sq_norm]; simp [dir,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring
  have dn1 : 1≤‖dir x‖ := by nlinarith [norm_nonneg (dir x),sq_nonneg x]
  have m := gridMajorant p positive x
  have ma : 2*‖evalZC p z‖ ≤ (12847520000)*‖dir x‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,dn]; exact_mod_cast m
  rw [stairTransform,pow_zero,one_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  rw [norm_div] at triangle
  norm_num at triangle
  rw [←mul_div_assoc,div_le_iff₀ (mul_pos pi_pos (by linarith))]
  have small : 2*‖ev (jumps vs 1) (radial delta x)‖ ≤ ((3211881/2500000))*‖dir x‖ := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left small pi_pos.le]

def frontGap : List ℤ :=
  let K : ℤ := (1680*40840709)^2
  let H := [1680,280,126,75]
  zmulC ((12847520000:ℤ)^2) (zadd [K] (zmulC (4*1600000000^2) (0::zmul H H)))

theorem gapMass (a b : List ℤ) : zabsSum (gap a b) ≤ zabsSum frontGap+
    (4*(1680*40840709)^2)*(zabsSum a*zabsSum a+zabsSum b*zabsSum b+6*(zabsSum a*zabsSum b)) := by
  apply (sumAdd _ _).trans
  apply Nat.add_le_add_left
  rw [sumScale]
  exact Nat.mul_le_mul_left _ (shapeMass a b)

end CMQR.ThirdDual
