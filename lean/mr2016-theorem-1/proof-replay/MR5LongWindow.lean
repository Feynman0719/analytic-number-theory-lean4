import MR5SlowVariation
import MR5Chebyshev

noncomputable section
set_option autoImplicit false
open Finset Filter
namespace MR2016

private lemma prefix_difference (f : ℕ → ℝ) {m n : ℕ} (mn : m≤n) :
    fullPrefix f n-fullPrefix f m=∑ d ∈ Ioc m n,f d := by
  have u : Ioc 0 m ∪ Ioc m n=Ioc 0 n := by ext d; simp; omega
  have dis : Disjoint (Ioc 0 m) (Ioc m n) := Finset.disjoint_left.mpr (fun _ a b =>
    ((Finset.mem_Ioc.mp b).1.not_ge (Finset.mem_Ioc.mp a).2))
  unfold fullPrefix; rw [←u,Finset.sum_union dis]; ring

lemma closed_sum_prefix {x y : ℝ} (xl : 1≤x) (xy : x≤y) (f : ℕ → ℝ)
    (fb : ∀ n : ℕ, 0<n → |f n|≤1) :
    |intervalSum f x y-(fullPrefix f ⌊y⌋₊-fullPrefix f ⌊x⌋₊)|≤1 := by
  rw [prefix_difference f (Nat.floor_le_floor xy)]
  let a := ⌊x⌋₊
  let b := ⌊y⌋₊
  have fl := Nat.floor_le (by linarith : 0≤x)
  have cl := Nat.le_ceil x
  have au : a≤⌈x⌉₊ := by exact_mod_cast (fl.trans cl)
  have cu : ⌈x⌉₊≤a+1 := Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one x).le)
  have ab : a≤b := Nat.floor_le_floor xy
  by_cases eq : ⌈x⌉₊=a
  · rw [intervalSum,eq,←Finset.add_sum_Ioc_eq_sum_Icc ab,add_sub_cancel_right]
    exact fb a ((Nat.one_le_floor_iff x).mpr xl)
  · have e : ⌈x⌉₊=a+1 := by omega
    have id : Icc (a+1) b=Ioc a b := by ext i; simp
    change |(∑ n ∈ Icc ⌈x⌉₊ b,f n)-∑ n ∈ Ioc a b,f n|≤1
    simp [e,id]

/-- An unnormalized common-center estimate at all real endpoints in [X,4X]. -/
theorem real_window_center : ∃ B : ℝ, 0<B ∧ ∀ᶠ X : ℝ in atTop,
    ∀ f : ℕ → ℝ, PositiveMultiplicative f → ∃ A : ℝ, ∀ x y : ℝ, X≤x → x≤y → y≤4*X →
    |intervalSum f x y-(y-x)*A|≤B*X*(Real.log X)^(-(19/100):ℝ) := by
  obtain ⟨C,cp,H⟩ := common_prefix_center
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp H
  refine ⟨12*C+2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 4 (N₀:ℝ)),Real.tendsto_log_atTop.eventually_ge_atTop 1] with X big l1
  intro f hf
  have X4 := (le_max_left 4 (N₀:ℝ)).trans big
  have XN := (le_max_right 4 (N₀:ℝ)).trans big
  have xp : 0<X := by linarith
  let N := ⌊4*X⌋₊
  let L := Real.log X
  let R := L^(-(19/100):ℝ)
  have G : N₀≤N := Nat.le_floor (by linarith)
  have nr := Nat.floor_le (by positivity : 0≤4*X)
  have nl : X≤(N:ℝ) := by dsimp [N]; linarith [Nat.lt_floor_add_one (4*X)]
  have npos : 0<(N:ℝ) := xp.trans_le nl
  have lp := Real.log_pos (by linarith : 1<X)
  change 1≤L at l1
  have rn : 0≤R := Real.rpow_nonneg lp.le _
  have ru : R≤1 := Real.rpow_le_one_of_one_le_of_nonpos l1 (by norm_num)
  have unit : 1≤X*R := by
    dsimp only [R]; rw [Real.rpow_neg lp.le,←div_eq_mul_inv,one_le_div (Real.rpow_pos_of_pos lp _)]
    exact (Real.rpow_le_rpow_of_exponent_le l1 (by norm_num : (19/100:ℝ)≤1)).trans ((Real.rpow_one L).le.trans (Real.log_le_self xp.le))
  obtain ⟨A,est⟩ := hN N G f hf
  have rcomp : (Real.log N)^(-(19/100):ℝ)≤R :=
    Real.rpow_le_rpow_of_nonpos lp (Real.log_le_log xp nl) (by norm_num)
  have bound (m : ℕ) (mn : m≤N) (nm : N≤8*m) :
      |fullPrefix f m-m*A|≤C*N*R := (est m mn nm).trans (mul_le_mul_of_nonneg_left rcomp (by positivity))
  have absA : |A|≤1+C := by
    have crude : |fullPrefix f N|≤N := by
      apply (Finset.abs_sum_le_sum_abs ..).trans
      simpa using Finset.sum_le_sum (s := Ioc 0 N) (g := fun _ => (1:ℝ)) (fun n hn => hf.2.2 n (Finset.mem_Ioc.mp hn).1)
    have s := bound N le_rfl (by omega)
    have up := mul_le_of_le_one_right (by positivity : 0≤C*N) ru
    rw [abs_le]; constructor <;> nlinarith only [(abs_le.mp crude).1,(abs_le.mp crude).2,(abs_le.mp s).1,(abs_le.mp s).2,up,npos,
      mul_pos npos (by positivity : 0<(1:ℝ))]
  refine ⟨A,?_⟩
  intro x y xx xy yN
  have xp' := xp.trans_le xx
  have yp := xp'.trans_le xy
  have idx (z : ℝ) (zl : X≤z) (zu : z≤4*X) : ⌊z⌋₊≤N ∧ N≤8*⌊z⌋₊ := by
    refine ⟨Nat.floor_le_floor zu,?_⟩
    exact_mod_cast (by dsimp only [N]; linarith [Nat.lt_floor_add_one z] : (N:ℝ)≤8*(⌊z⌋₊:ℝ))
  have mx := idx x xx (xy.trans yN)
  have my := idx y (xx.trans xy) yN
  have dx := bound _ mx.1 mx.2
  have dy := bound _ my.1 my.2
  have c := closed_sum_prefix (by linarith : 1≤x) xy f hf.2.2
  have floors : |((⌊y⌋₊:ℝ)-(⌊x⌋₊:ℝ))-(y-x)|≤1 := abs_le.mpr ⟨by linarith [Nat.floor_le xp'.le,Nat.lt_floor_add_one y],by linarith [Nat.floor_le yp.le,Nat.lt_floor_add_one x]⟩
  have shift := mul_le_mul floors absA (abs_nonneg A) (by norm_num : (0:ℝ)≤1)
  rw [←abs_mul,one_mul] at shift
  have res : |intervalSum f x y-(y-x)*A|≤1+2*(C*N*R)+(1+C) := by
    apply abs_le.mpr; constructor <;> linarith only [(abs_le.mp c).1,(abs_le.mp c).2,(abs_le.mp dx).1,(abs_le.mp dx).2,
      (abs_le.mp dy).1,(abs_le.mp dy).2,(abs_le.mp shift).1,(abs_le.mp shift).2]
  apply res.trans
  have u := mul_le_mul_of_nonneg_left unit cp.le
  have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left nr cp.le) rn
  change _≤(12*C+2)*X*R
  dsimp only [N] at *; nlinarith only [v,unit,u,mul_nonneg cp.le (mul_nonneg xp.le rn)]
end MR2016
