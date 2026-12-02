import MR4PrimeBin
import MRApplications

noncomputable section
set_option autoImplicit false
open Filter Finset Complex
namespace MR2016

private lemma twist_dir (P : Finset ℕ) (hp : ∀ p ∈ P, 0<p) (f : ℕ → ℝ) (t : ℝ) :
    dirBlock P (fun p => (f p:ℂ)) t = ∑ p ∈ P, ((f p:ℂ)/(p:ℂ))*(p:ℂ)^(-(t:ℂ)*I) := by
  apply Finset.sum_congr rfl; intro p h
  have nz : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr (hp p h).ne'
  rw [Complex.cpow_add _ _ nz,Complex.cpow_one,neg_mul,Complex.cpow_neg _ _]; ring

/-- The large-prime-sum part of §8.3, on any separated subset with the stated
size. Both the prime sum and the weighted, sifted cofactor are the polynomials of the paper. -/
theorem section_eight_three_large_cell : ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop,
    let L := Real.log X
    ∀ b H : ℝ, 0<b → L^((47:ℝ)/48)-1≤b → b≤L/2 → 1≤H → H≤Real.exp (b/4) →
    ∀ (P : Finset ℕ) (B : List (ℝ × ℝ)) (lo hi : ℝ) (f : ℕ → ℝ), PositiveMultiplicative f →
    (∀ p ∈ P, p.Prime ∧ b≤Real.log p ∧ Real.log p≤b+1/H) →
    ∀ S : Finset ℝ, (∀ t ∈ S, L^((1:ℝ)/15)≤t ∧ t≤X) →
    (∀ t ∈ S, ∀ v ∈ S, t≠v → 1≤|t-v|) → (S.card:ℝ)≤Real.exp (L^((1:ℝ)/8)) →
    (∑ t ∈ S, ‖dirBlock P (fun p => (f p:ℂ)) t*cofactorPoly (X/Real.exp b) lo hi t B f‖^2) ≤
      C*(2^(B.length):ℝ)^2*L^(-(1/8):ℝ)/(H*b^2) := by
  obtain ⟨K,kp,prime⟩ := section_eight_three
  obtain ⟨D,dp,bin⟩ := fine_prime_mass
  obtain ⟨M,mp,save⟩ := masked_weighted_saving 2
  let E := (2:ℝ)^((1:ℝ)/16)
  refine ⟨(M*E)^2*K*D,by dsimp [E]; positivity,?_⟩
  filter_upwards [prime 1 (by norm_num),eventually_ge_atTop (Real.exp 4)] with X hPrime hX
  intro L b H bp bl bu h1 hu P B lo hi f hf pp S range sep card
  have xp : 0<X := (Real.exp_pos _).trans_le hX
  have L4 : 4≤L := (Real.le_log_iff_exp_le xp).mpr hX
  have LP : 0<L := by linarith
  have Labs : 1≤L := by linarith
  let x := X/Real.exp b
  have xx : 0<x := div_pos xp (Real.exp_pos _)
  have logx : Real.log x = L-b := by rw [Real.log_div xp.ne' (Real.exp_pos _).ne',Real.log_exp]
  have half : L/2≤Real.log x := by rw [logx]; linarith
  have x2 : 2≤x := by
    have e := Real.add_one_le_exp (Real.log x); rw [Real.exp_log xx] at e; linarith
  have xpow : X≤x^(2:ℝ) := by
    apply (Real.log_le_log_iff xp (Real.rpow_pos_of_pos xx _)).mp
    rw [Real.log_rpow xx]; linarith
  have xpos : 0<Real.log x := by linarith
  have comp : (Real.log x)^(-(1/16):ℝ) ≤ E*L^(-(1/16):ℝ) := calc
    _ ≤ (L/2)^(-(1/16):ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) half (by norm_num)
    _ = _ := by dsimp [E]; rw [Real.div_rpow LP.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul]; ring
  have Hb (t : ℝ) (ht : t∈S) :
      ‖cofactorPoly x lo hi t B f‖≤2^B.length*M*(E*L^(-(1/16):ℝ)) := by
    apply (save B x lo hi t x2 _ ((range t ht).2.trans xpow) f hf).trans (mul_le_mul_of_nonneg_left comp (by positivity))
    apply le_trans _ (range t ht).1
    exact (Real.rpow_le_rpow xpos.le (by rw [logx]; linarith) (by norm_num : (0:ℝ)≤1/16)).trans
      (Real.rpow_le_rpow_of_exponent_le Labs (by norm_num))
  have pos (p : ℕ) (h : p∈P) := (pp p h).1.pos
  have hdelta : 1/H≤1 := (div_le_one (by linarith)).mpr h1
  have hpos : 0<H := by linarith
  let z := fun p : ℕ => (f p:ℂ)/(p:ℂ)
  have primeBound := hPrime b bl (bu.trans (by dsimp [L] at *; linarith)) P
    (fun p h => ⟨(pp p h).1,(pp p h).2.1,by linarith [(pp p h).2.2]⟩) S
    (fun t h => by rw [Real.rpow_one,abs_of_nonneg (by linarith [(range t h).1,Real.rpow_pos_of_pos LP ((1:ℝ)/15)])]; exact (range t h).2) sep card z
  have zmass : (∑ p ∈ P, ‖z p‖^2) ≤ D/(H*b*Real.exp b) := by
    apply le_trans _ (bin b H bp h1 hu P pp)
    refine Finset.sum_le_sum fun p h => ?_
    simp only [z,norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,div_pow]
    exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) (hf.2.2 p (pos p h)) 2).trans_eq (one_pow _)) (sq_nonneg _)
  let V := 2^B.length*M*(E*L^(-(1/16):ℝ))
  have energy : (∑ t ∈ S, ‖dirBlock P (fun p => (f p:ℂ)) t*cofactorPoly x lo hi t B f‖^2) ≤ V^2*(K*(Real.exp b/b)*(D/(H*b*Real.exp b))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (primeBound.trans (mul_le_mul_of_nonneg_left zmass (by positivity))) (sq_nonneg V))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht => ?_
    rw [norm_mul,mul_pow,twist_dir P pos,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (Hb t ht) 2) (sq_nonneg _)
  have power : (L^(-(1/16):ℝ))^2=L^(-(1/8):ℝ) := by rw [←Real.rpow_mul_natCast LP.le]; congr 1; norm_num
  apply energy.trans_eq
  dsimp only [V]; simp only [mul_pow,power]; field_simp
end MR2016
