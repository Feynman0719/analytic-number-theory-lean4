import MR4Factorial

noncomputable section
set_option autoImplicit false
open Finset Set Complex MeasureTheory
namespace MR2016

def mrAlpha (η j : ℝ) := 1/4-η*(1+1/(2*j))

/-- The final per-cell bound of §8.2 (pp. 1040–1041), including the factor
(H log Q_j)^3 that pays for the two finite sums and the decomposition. -/
theorem section_eight_two_quantitative : ∃ C : ℝ, 0< C ∧
    ∀ (X T η j H m d y z lo hi : ℝ), 0< X → 0≤ T → 0<η → η<1/6 → 2≤ j → 0< H →
    1≤ y → y≤ m → y≤ z → z≤ d → Real.log d ≤ η/(4*j^2)*y →
    8*m+16*Real.log j≤η/j^2*(z+1) → Real.log H≤2*Real.log j+m/6 →
    ∀ (A D : Finset ℕ) (c e : ℕ → ℂ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ),
    (∀ p ∈ A, p.Prime ∧ Real.exp y≤(p:ℝ) ∧ (p:ℝ)≤2*Real.exp y) → (∀ p ∈ A, ‖c p‖≤1) →
    (∀ p ∈ D, 0< p) → PositiveMultiplicative f →
    ∀ U : Set ℝ, MeasurableSet U → U ⊆ Set.Ioc (-T) T →
    (∀ t ∈ U, Real.exp (-(mrAlpha η (j-1))*y)≤‖dirBlock A c t‖ ∧ ‖dirBlock D e t‖≤ Real.exp (-(mrAlpha η j)*z)) →
    (H*d)^3*(∫ t in U, ‖dirBlock D e t*cofactorPoly (X/Real.exp z) lo hi t B f‖^2) ≤
      C*(1+T/X)/(j^2*Real.exp m) := by
  obtain ⟨C,cp,cell⟩ := section_eight_two_cell
  refine ⟨C*(2*Real.exp 4)*Real.exp 1,by positivity,?_⟩
  intro X T η j H m d y z lo hi xp tp ep eu j2 Hpos y1 ym yz zd sep gap scale A D c e B f ha hc hd hf U mu sub bounds
  let a := mrAlpha η (j-1)
  let b := mrAlpha η j
  let s := η/(4*j^2)
  have jp : 0< j := by linarith
  have jm : 0< j-1 := by linarith
  have yp : 0< y := by linarith
  have zp : 0< z := by linarith
  have dp : 0< d := by linarith
  have mp : 0< m := by linarith
  have ap : 0≤ a := by
    have hi : 1/(2*(j-1))≤1/2 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    dsimp [a,mrAlpha]; nlinarith only [mul_le_mul_of_nonneg_left hi ep.le,eu.le]
  have au : a≤1/4 := by dsimp [a,mrAlpha]; linarith [mul_nonneg ep.le (by positivity : (0:ℝ)≤1+1/(2*(j-1)))]
  have sp : 0≤ s := by dsimp [s]; positivity
  have su : s≤1/24 := by
    dsimp [s]; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (j-2)]
  have del : 2*(a-b)≤-4*s := by
    have eq : 2*(a-b)= -(η/(j*(j-1))) := by dsimp [a,b,mrAlpha]; field_simp; ring
    rw [eq]; dsimp [s]; field_simp; nlinarith
  have ls : Real.log d≤ m/24 := calc
    _ ≤ s*y := sep
    _ ≤ (1/24)*m := mul_le_mul su ym yp.le (by norm_num)
    _ = _ := by ring
  let k := ⌈z/y⌉₊
  have kz : z ≤ (k:ℝ)*y := (div_le_iff₀ yp).mp (Nat.le_ceil _)
  have ky : (k:ℝ)*y≤ z+y := by
    have v := (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg zp.le yp.le)) yp).le
    rwa [add_mul,div_mul_cancel₀ _ yp.ne',one_mul] at v
  have KL : Real.exp z ≤ (Real.exp y)^k := by rw [←Real.exp_nat_mul]; exact Real.exp_le_exp.mpr kz
  have KU : (Real.exp y)^k ≤ Real.exp y*Real.exp z := by rw [←Real.exp_nat_mul,←Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  have cellB := cell X (Real.exp y) (Real.exp z) T (Real.exp (-a*y)) (Real.exp (-b*z)) lo hi k xp
    (Real.one_le_exp yp.le) (Real.exp_pos _) tp (Real.exp_pos _) (Real.exp_pos _).le KL KU A D c e B f ha hc hd hf U mu sub bounds
  have cfac := rounded_factorial_bound y1 yz zd sep
  have unit : 1≤(2:ℝ)^k*Real.exp y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : 1≤(2:ℝ))) (Real.one_le_exp yp.le)
  have tx := div_nonneg tp xp.le
  have mean : C*(T/X+(2:ℝ)^k*Real.exp y)*(k.factorial:ℝ)^2 ≤
      C*(1+T/X)*Real.exp y*(2*Real.exp 4*d^2*Real.exp (2*s*z)) := calc
    _ ≤ C*((1+T/X)*((2:ℝ)^k*Real.exp y))*(k.factorial:ℝ)^2 := by
      gcongr; nlinarith only [mul_le_mul_of_nonneg_left unit tx]
    _ = C*(1+T/X)*Real.exp y*((2:ℝ)^k*(k.factorial:ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cfac (by positivity)
  have E : (Real.exp (-b*z)/(Real.exp (-a*y))^k)^2 ≤ Real.exp (2*((a-b)*z+a*y)) := by
    rw [←Real.exp_nat_mul,←Real.exp_sub,show (Real.exp (-b*z-(k:ℝ)*(-a*y)))^2=
      Real.exp (2*(-b*z-(k:ℝ)*(-a*y))) by rw [show 2*(-b*z-(k:ℝ)*(-a*y))=((2:ℕ):ℝ)*(-b*z-(k:ℝ)*(-a*y)) by norm_num,Real.exp_nat_mul]]
    apply Real.exp_le_exp.mpr; nlinarith only [mul_le_mul_of_nonneg_left ky ap]
  let u := 3*Real.log H + 5*Real.log d + y + 2*((a-b)*z+a*y) + 2*s*z
  have ubd : u≤1-2*Real.log j-m := by
    have coeff := mul_le_mul_of_nonneg_right del zp.le
    have mg := mul_le_mul_of_nonneg_right au yp.le
    have gap' : 8*m+16*Real.log j ≤ 4*s*(z+1) := by convert gap using 1; dsimp [s]; ring
    dsimp [u]; nlinarith only [coeff,mg,ym,ls,gap',scale,su,mp.le]
  have algebra : (H*d)^3*(Real.exp (2*((a-b)*z+a*y))*(C*(1+T/X)*Real.exp y*(2*Real.exp 4*d^2*Real.exp (2*s*z)))) =
      C*(2*Real.exp 4)*(1+T/X)*Real.exp u := by
    dsimp [u]; simp only [Real.exp_add]
    have A3 : Real.exp (3*Real.log H)=H^3 := by rw [show 3*Real.log H=((3:ℕ):ℝ)*Real.log H by norm_num,Real.exp_nat_mul,Real.exp_log Hpos]
    have D5 : Real.exp (5*Real.log d)=d^5 := by rw [show 5*Real.log d=((5:ℕ):ℝ)*Real.log d by norm_num,Real.exp_nat_mul,Real.exp_log dp]
    rw [A3,D5]; ring
  apply (mul_le_mul_of_nonneg_left cellB (by positivity : 0≤(H*d)^3)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul E mean (by positivity) (Real.exp_pos _).le) (by positivity : 0≤(H*d)^3)).trans
  rw [algebra]
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ubd) (by positivity : 0≤ C*(2*Real.exp 4)*(1+T/X))).trans_eq
  rw [Real.exp_sub,Real.exp_sub,show Real.exp (2*Real.log j)=j^2 by rw [show 2*Real.log j=((2:ℕ):ℝ)*Real.log j by norm_num,Real.exp_nat_mul,Real.exp_log jp]]; ring
end MR2016
