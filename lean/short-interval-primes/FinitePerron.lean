import KernelTrunc
import Perron
noncomputable section
set_option autoImplicit false
open Complex Salt.MR
open scoped BigOperators
namespace ShortPrimes

def midpoint (x : ℝ) : ℝ := (⌊x⌋₊ : ℝ) + 1/2

theorem midpoint_floor (x : ℝ) : ⌊midpoint x⌋₊ = ⌊x⌋₊ := by
  unfold midpoint
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor <;> linarith

theorem midpoint_error {x : ℝ} (hx : 0≤x) : |midpoint x-x| ≤ 1/2 := by
  rw [abs_le]
  have := (Nat.floor_eq_iff hx).mp (Eq.refl ⌊x⌋₊)
  unfold midpoint
  constructor <;> linarith

theorem midpoint_psi (x : ℝ) : Chebyshev.psi (midpoint x) = Chebyshev.psi x := by
  simp only [Chebyshev.psi, midpoint_floor]

def verticalApprox (x c U : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
    perronContour (midpoint x/n) c U

def truncError (x c U : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n *
    (2*((midpoint x/n)^c/(U*|Real.log (midpoint x/n)|)))

theorem finite_perron (x : ℝ) {c U : ℝ} (hc : 0<c) (hU : 0<U) {N : ℕ}
    (hN : ⌊x⌋₊≤N) :
    ‖verticalApprox x c U N - (2*(Real.pi:ℂ)*I)*(Chebyshev.psi x : ℂ)‖ ≤ truncError x c U N := by
  classical
  let S := Finset.Ioc 0 N
  let step := fun n : ℕ => if n≤⌊x⌋₊ then (1:ℂ) else 0
  let k : ℂ := 2*(Real.pi:ℂ)*I
  have filter_eq : S.filter (fun n => n≤⌊x⌋₊) = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n; simp only [S,Finset.mem_filter,Finset.mem_Ioc]; omega
  have sum_eq : ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ)*(k*step n) =
      k*(Chebyshev.psi x : ℂ) := by
    simp only [step, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, filter_eq,
      Chebyshev.psi, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring
  change ‖_ - k*(Chebyshev.psi x : ℂ)‖ ≤ _
  rw [← sum_eq, verticalApprox, ← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro n hn
  have hn' : 0<n := (Finset.mem_Ioc.mp hn).1
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn'
  have mid : 0 < midpoint x := by unfold midpoint; positivity
  have equiv : 1 < midpoint x/n ↔ n≤⌊x⌋₊ := by
    rw [lt_div_iff₀ hnR, one_mul]; unfold midpoint
    constructor
    · contrapose!; intro h
      have hh : (⌊x⌋₊:ℝ)+1≤n := by exact_mod_cast h
      linarith
    · intro h; have hh : (n:ℝ)≤⌊x⌋₊ := by exact_mod_cast h
      linarith
  have ne : midpoint x/n≠1 := by
    intro eq
    have e := (div_eq_iff hnR.ne').mp eq
    simp only [one_mul] at e
    have hfloor : ⌊x⌋₊=n := by rw [← midpoint_floor x,e,Nat.floor_natCast]
    unfold midpoint at e
    rw [hfloor] at e
    linarith
  have bound := perron_trunc (div_pos mid hnR) ne hc hU
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
  simpa only [equiv,step,k] using bound

theorem finite_interval_perron (x y : ℝ) {c U : ℝ} (hc : 0<c) (hU : 0<U) {N : ℕ}
    (hx : ⌊x⌋₊≤N) (hy : ⌊y⌋₊≤N) :
    ‖(verticalApprox y c U N-verticalApprox x c U N) -
      (2*(Real.pi:ℂ)*I)*((Chebyshev.psi y:ℂ)-Chebyshev.psi x)‖ ≤
      truncError y c U N+truncError x c U N := by
  rw [mul_sub, show ∀ a b d e : ℂ, a-b-(d-e)=(a-d)-(b-e) by intros; ring]
  exact (norm_sub_le ..).trans (add_le_add (finite_perron y hc hU hy) (finite_perron x hc hU hx))

end ShortPrimes
