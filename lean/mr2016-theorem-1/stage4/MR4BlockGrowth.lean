import MR4SieveMask

noncomputable section
set_option autoImplicit false
open Finset
namespace MR2016

def paperBlocks (J : ℕ) (P Q : ℕ → ℝ) : List (ℝ × ℝ) :=
  (List.range J).map (fun i => (P (i+1),Q (i+1)))

private def blockCountCutoff : ℕ := 4^100
private lemma blockCountCutoff_pow : (4:ℝ) = (blockCountCutoff:ℝ)^((1:ℝ)/100) := by
  change (4:ℝ) = (((4:ℕ)^100:ℕ):ℝ)^_
  rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast_mul (by norm_num)]; norm_num
attribute [irreducible] blockCountCutoff

/-- A fixed power bound for the inclusion-exclusion loss 4^J, from (3) alone. -/
theorem block_count_loss : ∃ C : ℝ, 0<C ∧ ∀ (P Q : ℕ → ℝ) (η : ℝ) (J : ℕ),
    0<η → η<1/6 → 0<J → 1≤Real.log (Q 1) →
    (∀ j, 1≤j → j≤J → 0<P j ∧ P j≤Q j) →
    (∀ j : ℕ, 2≤j → j≤J → 8*Real.log (Q (j-1))+16*Real.log j ≤ η/(j:ℝ)^2*Real.log (P j)) →
    1≤Real.log (Q J) ∧ (2^((paperBlocks J P Q).length):ℝ)^2 ≤ C*(Real.log (Q J))^((1:ℝ)/100) := by
  let N : ℕ := blockCountCutoff
  let C := (4:ℝ)^(N+1)
  have cp : 0<C := pow_pos (by norm_num : (0:ℝ)<4) (N+1)
  refine ⟨C,cp,?_⟩
  intro P Q η J ep eu jp hp pos gap
  have step (j : ℕ) (h2 : 2≤j) (hj : j≤J) (hp' : 1≤Real.log (Q (j-1))) :
      (j:ℝ)*Real.log (Q (j-1)) ≤ Real.log (Q j) := by
    have jr : 1≤(j:ℝ) := by exact_mod_cast (show 1≤j by omega)
    have lp := Real.log_nonneg jr
    have hit := gap j h2 hj
    have g : 8*Real.log (Q (j-1)) ≤ η/(j:ℝ)^2*Real.log (P j) := by linarith
    have hpow : 0<(j:ℝ)^2 := by positivity
    have v := (le_div_iff₀ hpow).mp (show 8*Real.log (Q (j-1)) ≤ η*Real.log (P j)/(j:ℝ)^2 by convert g using 1; ring)
    have pj := pos j (by omega) hj
    have lpp : 0≤Real.log (P j) := nonneg_of_mul_nonneg_right (by nlinarith [mul_nonneg (show 0≤8*Real.log (Q (j-1)) by linarith) hpow.le] : 0≤η*Real.log (P j)) ep
    apply le_trans _ (Real.log_le_log pj.1 pj.2)
    nlinarith only [v,mul_nonneg (by linarith : 0≤1-η) lpp,
      mul_nonneg (show 0≤Real.log (Q (j-1)) by linarith) (show 0≤8*(j:ℝ)^2-j by nlinarith [sq_nonneg ((j:ℝ)-1)])]
  have indu (j : ℕ) (hj : j≤J) (hpj : 0<j) : 1≤Real.log (Q j) ∧ (4:ℝ)^j≤C*(Real.log (Q j))^((1:ℝ)/100) := by
    induction j with
    | zero => omega
    | succ n ih =>
      have base {l : ℝ} (hl : 1≤l) (hsmall : n+1≤N+1) : (4:ℝ)^(n+1)≤C*l^((1:ℝ)/100) :=
        (pow_le_pow_right₀ (by norm_num : 1≤(4:ℝ)) hsmall).trans
          (le_mul_of_one_le_right cp.le (Real.one_le_rpow hl (by norm_num)))
      cases n with
      | zero => exact ⟨hp,base hp (by omega)⟩
      | succ m =>
        let j := m+1+1
        have old := ih (by omega) (by omega)
        have hstep := step j (by dsimp [j]; omega) hj (by simpa [j] using old.1)
        have jr : 1≤(j:ℝ) := by dsimp [j]; push_cast; linarith [Nat.cast_nonneg m (α := ℝ)]
        have mono : Real.log (Q (m+1)) ≤ Real.log (Q j) :=
          (le_mul_of_one_le_left (by linarith [old.1]) jr).trans (by simpa [j] using hstep)
        have larger := old.1.trans mono
        refine ⟨larger,?_⟩
        by_cases small : j≤N+1
        · exact base larger small
        · have hN : N≤j := by omega
          have lower : (4:ℝ) ≤ (j:ℝ)^((1:ℝ)/100) := calc
            _ = ((N:ℝ))^((1:ℝ)/100) := blockCountCutoff_pow
            _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by norm_num)
          have l0 : 0≤Real.log (Q (m+1)) := by linarith [old.1]
          rw [pow_succ]; apply (mul_le_mul old.2 lower (by norm_num) (mul_nonneg cp.le (Real.rpow_nonneg l0 _))).trans
          rw [mul_assoc, mul_comm ((Real.log (Q (m+1)))^((1:ℝ)/100)),←Real.mul_rpow (by positivity) (by linarith [old.1])]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity [show 0<Real.log (Q (m+1)) by linarith [old.1]]) (by simpa [j] using hstep) (by norm_num)) cp.le
  rw [paperBlocks,List.length_map,List.length_range,←pow_mul,Nat.mul_comm J 2,pow_mul,show (2:ℝ)^2=4 by norm_num]
  exact indu J le_rfl jp
end MR2016
