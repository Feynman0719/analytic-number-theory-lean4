import TailWindow
import TailPowers
import TailGapIntegral
import TailLogs
import Mathlib.NumberTheory.LSeries.RiemannZeta
open MeasureTheory Real Set Finset Chebyshev
noncomputable section
namespace PrimeTail

def rowWeight (g : ℝ) : ℝ := (1/2+log (|g|/(2*π)))/(2*sqrt 6)

structure TruncatedData (x δ : ℝ) where
  count : ℕ
  c : Fin count → ℂ
  gamma : Fin count → ℝ
  explicit_error : ∀ y : ℝ, x ≤ y → (1+δ)*y < 3*x →
    |psi ((1+δ)*y)-psi y-δ*y| ≤ sqrt y*‖zerosum univ c gamma (log y)‖ +
      10*log (3*x)*log (log (3*x))
  row_bound : ∀ i, ∑ j, (1/(6+(gamma i-gamma j)^2)) ≤ rowWeight (gamma i)
  diagonal_bound : ∑ i, ‖c i‖^2*rowWeight (gamma i) ≤
    (9.942/(153/4))*δ*(log (2/δ))^2

structure RHPrimeGapInput : Prop where
  table : Table1476
  maximal : RiemannHypothesis → ∀ x : ℝ, 10^18<x → ∀ n : ℕ,
    x ≤ primeAt n → (primeAt n : ℝ) ≤ 2*x →
    gap n < (4/3)*sqrt x*log x ∧ gap n < 0.001*x
  truncation : RiemannHypothesis → ∀ x δ : ℝ, 10^18<x → 0<δ →
    2≤δ*x → δ<log x/(3*sqrt x) → Nonempty (TruncatedData x δ)

theorem gram_schur {x δ : ℝ} (d : TruncatedData x δ) :
    ∑ i, ∑ j, ‖d.c i‖*‖d.c j‖/(6+(d.gamma i-d.gamma j)^2) ≤
      (9.942/(153/4))*δ*(log (2/δ))^2 := by
  let a (i : Fin d.count) := ‖d.c i‖
  let K (i j : Fin d.count) := 1/(6+(d.gamma i-d.gamma j)^2)
  have hsym (i j) : K i j = K j i := by unfold K; ring_nf
  have h1 (i j) : ‖d.c i‖*‖d.c j‖/(6+(d.gamma i-d.gamma j)^2) ≤
      (a i^2*K i j + a j^2*K j i)/2 := by
    rw [← hsym i j]
    have hp : 0 ≤ K i j := by dsimp [K]; positivity
    have hh := mul_nonneg (sq_nonneg (a i-a j)) hp
    calc
      _ = a i*a j*K i j := by dsimp [K,a]; ring
      _ ≤ _ := by nlinarith
  have H := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => h1 i j))
  apply H.trans
  simp_rw [← Finset.sum_div,Finset.sum_add_distrib]
  rw [show (∑ i, ∑ j, a j^2*K j i) = ∑ i, ∑ j, a i^2*K i j by rw [sum_comm]]
  rw [show ∀ z:ℝ, (z+z)/2=z by intro; ring]
  apply le_trans _ d.diagonal_bound
  apply sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (d.row_bound _) (sq_nonneg _)

theorem free_piece {x N δ : ℝ} (_hx : 0<x) (hδ : 0<δ) (hN : N=4*δ*x)
    {n : ℕ} (hn : n∈indices x N) (hgap : gap n < 0.001*x)
    {y : ℝ} (hy : y∈firstPiece n) :
    x≤y ∧ y≤2.001*x ∧ (1+δ)*y<3*x ∧
    (∀ p : ℕ, p.Prime → y < p → (p:ℝ) ≤ (1+δ)*y → False) := by
  obtain ⟨hl,hu,hd⟩ := mem_indices.mp hn
  obtain ⟨hy1,hy2⟩ := hy
  have hg := gap_nonneg n
  have hy3 : y≤2.001*x := by linarith
  have hd' : δ*y ≤ 2.001*(N/4) := by nlinarith [mul_le_mul_of_nonneg_left hy3 hδ.le]
  have endpt : (1+δ)*y < (primeAt (n+1):ℝ) := by
    change _ < (primeAt n : ℝ)+0.499*gap n at hy2
    have he : (primeAt (n+1):ℝ)=primeAt n+gap n := by unfold gap; ring
    rw [he]
    linarith
  refine ⟨hl.trans hy1.le,hy3,?_,?_⟩
  · have he : (primeAt (n+1):ℝ)=primeAt n+gap n := by unfold gap; ring
    linarith
  · intro p hp hp1 hp2
    have hnat : p < primeAt (n+1) := by exact_mod_cast hp2.trans_lt endpt
    have hh : p ≤ primeAt n := Nat.le_nth_of_lt_nth_succ hnat hp
    exact (not_lt_of_ge (Nat.cast_le.mpr hh : (p:ℝ) ≤ primeAt n)) (hy1.trans hp1)

end PrimeTail
