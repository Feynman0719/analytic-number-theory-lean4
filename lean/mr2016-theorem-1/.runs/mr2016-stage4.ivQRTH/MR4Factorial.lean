import MR4Cells

noncomputable section
set_option autoImplicit false
open Finset
namespace MR2016

private lemma bernoulli_times (a : ℝ) (ha : 0≤a) (n : ℕ) : 1+(n:ℝ)*a≤(1+a)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_add_one]
    nlinarith only [mul_le_mul_of_nonneg_right ih (by linarith : 0≤1+a),mul_nonneg (Nat.cast_nonneg n (α := ℝ)) (sq_nonneg a)]

lemma factorial_cost (k : ℕ) (hk : 0<k) :
    (2:ℝ)^k*(k.factorial:ℝ)^2≤2*((k:ℝ)^k)^2 := by
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases z : n=0
    · subst n; norm_num
    · have np : 0<(n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
      have b := bernoulli_times (1/(n:ℝ)) (by positivity) n
      rw [show 1+(n:ℝ)*(1/n)=2 by field_simp; ring,
        show (1:ℝ)+1/n=((n:ℝ)+1)/n by field_simp,div_pow,le_div_iff₀ (pow_pos np _)] at b
      have b2 := pow_le_pow_left₀ (by positivity) b 2
      have step : 2*((n:ℝ)^n)^2 ≤ (((n:ℝ)+1)^n)^2 := by nlinarith only [b2,sq_nonneg ((n:ℝ)^n)]
      calc
        _ = ((2:ℝ)^n*(n.factorial:ℝ)^2)*(2*((n:ℝ)+1)^2) := by rw [pow_succ,Nat.factorial_succ]; push_cast; ring
        _ ≤ (2*((n:ℝ)^n)^2)*(2*((n:ℝ)+1)^2) := mul_le_mul_of_nonneg_right (ih (Nat.pos_of_ne_zero z)) (by positivity)
        _ ≤ ((((n:ℝ)+1)^n)^2)*(2*((n:ℝ)+1)^2) := mul_le_mul_of_nonneg_right step (by positivity)
        _ = _ := by rw [Nat.cast_succ,pow_succ]; ring

/-- Quantitative absorption of the rounded exponent, in the notation y=r/H, z=v/H. -/
theorem rounded_factorial_bound {y z d theta : ℝ} (hy : 1≤y) (hyz : y≤z) (hzd : z≤d)
    (hsep : Real.log d≤theta*y) :
    let k := ⌈z/y⌉₊
    (2:ℝ)^k*(k.factorial:ℝ)^2 ≤ 2*Real.exp 4*d^2*Real.exp (2*theta*z) := by
  let u := z/y
  have yp : 0<y := by linarith
  have u1 : 1≤u := (one_le_div yp).mpr hyz
  have up : 0<u := zero_lt_one.trans_le u1
  have zp : 0<z := by linarith
  have dp : 0<d := by linarith
  have uz : u≤z := div_le_self zp.le hy
  let k := ⌈u⌉₊
  have kn : 0<k := Nat.ceil_pos.mpr up
  have kp : 0<(k:ℝ) := Nat.cast_pos.mpr kn
  have ku : (k:ℝ)≤u+1 := (Nat.ceil_lt_add_one up.le).le
  have logu := Real.log_nonneg u1
  have du : Real.log u≤Real.log d := Real.log_le_log up (uz.trans hzd)
  have logk : Real.log k ≤ Real.log u+1/u := calc
    _ ≤ Real.log (u+1) := Real.log_le_log kp ku
    _ = Real.log u+Real.log (1+1/u) := by rw [←Real.log_mul up.ne' (by positivity : (1+1/u:ℝ)≠0)]; congr 1; field_simp
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0<(1+1/u:ℝ))]
  have b1 : u*Real.log u≤theta*z := calc
    _ ≤ u*(theta*y) := mul_le_mul_of_nonneg_left (du.trans hsep) up.le
    _ = _ := by dsimp [u]; field_simp
  have logk0 := Real.log_nonneg (show 1≤(k:ℝ) by exact_mod_cast kn)
  have prod := mul_le_mul ku logk logk0 (by linarith)
  have inv1 : 1/u≤1 := (div_le_one up).mpr u1
  have B : (k:ℝ)*Real.log k≤theta*z+Real.log d+2 := by
    nlinarith only [prod,b1,du,inv1,div_mul_cancel₀ 1 up.ne']
  apply (factorial_cost k kn).trans
  have ke : ((k:ℝ)^k)^2=Real.exp (2*((k:ℝ)*Real.log k)) := by
    rw [show 2*((k:ℝ)*Real.log k)=((2:ℕ):ℝ)*((k:ℝ)*Real.log k) by norm_num,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log kp]
  rw [ke]
  calc
    _ ≤ 2*Real.exp (2*(theta*z+Real.log d+2)) := by gcongr
    _ = _ := by
      rw [show 2*(theta*z+Real.log d+2)=4+2*Real.log d+2*theta*z by ring,Real.exp_add,Real.exp_add,
        show Real.exp (2*Real.log d)=d^2 by rw [show 2*Real.log d=((2:ℕ):ℝ)*Real.log d by norm_num,Real.exp_nat_mul,Real.exp_log dp]]
      ring
end MR2016
