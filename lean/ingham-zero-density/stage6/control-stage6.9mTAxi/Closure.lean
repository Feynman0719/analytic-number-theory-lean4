import Interior
import TotalCount
noncomputable section
set_option autoImplicit false
open Real Ingham
namespace InghamFinish

theorem small_height : ∃ C : ℝ, 0<C ∧ ∀ σ T : ℝ, 1/2≤σ → 2≤T → T<8 →
    (zeroCount σ T:ℝ)≤C := by
  obtain ⟨G,g,b⟩ := total_count
  refine ⟨G*8*log 8,by positivity,?_⟩
  intro σ T hs ht h8
  exact (b σ T hs ht).trans (mul_le_mul (by gcongr)
    (log_le_log (by linarith) h8.le) (log_nonneg (by linarith)) (by positivity))

theorem near_exponent {σ T : ℝ} (ht : 2≤T) (hs : σ≤1) (near : σ<1/2+2/log T) :
    T ≤ exp 4*T^(exponent σ) := by
  have tp : 0<T := by linarith
  have lp : 0<log T := log_pos (by linarith)
  have den : 0<2-σ := by linarith
  have eq : 1-exponent σ=(2*σ-1)/(2-σ) := by unfold exponent;field_simp;ring
  have loss : (1-exponent σ)*log T≤4 := by
    rw [eq,div_mul_eq_mul_div,div_le_iff₀ den]
    have h := (lt_div_iff₀ lp).mp (show σ-1/2<2/log T by linarith only [near])
    linarith
  have r : T^(1-exponent σ)≤exp 4 := by
    rw [rpow_def_of_pos tp]; exact exp_le_exp.mpr (by linarith only [mul_comm (1-exponent σ) (log T),loss])
  calc
    T = T^(1-exponent σ)*T^(exponent σ) := by rw [← rpow_add tp,sub_add_cancel,rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right r (rpow_nonneg tp.le _)

/-- Uniformly includes the critical edge and all heights down to two. -/
theorem uniform_log_three : ∃ C : ℝ, 0<C ∧ ∀ σ T : ℝ, 1/2≤σ → σ≤1 → 2≤T →
    (zeroCount σ T:ℝ)≤C*T^(exponent σ)*(log T)^3 := by
  obtain ⟨F,fp,inside⟩ := interior
  obtain ⟨G,gp,count⟩ := total_count
  obtain ⟨S,sp,small⟩ := small_height
  have l2 : 0<log 2 := log_pos (by norm_num)
  let C := F+G*exp 4+S/(log 2)^3
  have cp : 0<C := by dsimp [C];positivity
  refine ⟨C,cp,?_⟩
  intro σ T hσ hs ht
  have tp : 0<T := by linarith
  have q : 0≤exponent σ := div_nonneg (by linarith) (by linarith)
  have q1 : 1≤T^(exponent σ) := one_le_rpow (by linarith) q
  have logs := log_le_log (by norm_num : (0:ℝ)<2) ht
  have lp : 0<log T := l2.trans_le logs
  by_cases h8 : 8≤T
  · by_cases hi : 1/2+2/log T≤σ
    · exact (inside σ T h8 hi hs).trans (by gcongr; dsimp [C]; linarith [mul_pos gp (exp_pos 4),div_pos sp (pow_pos l2 3)])
    · have h := near_exponent ht hs (lt_of_not_ge hi)
      have lg := log_large h8
      apply (count σ T hσ ht).trans
      calc
        _ ≤ G*(exp 4*T^(exponent σ))*(log T)^3 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h gp.le) _ lp.le (by positivity)
          simpa only [pow_one] using pow_le_pow_right₀ (show 1≤log T by linarith) (show 1≤3 by decide)
        _ = (G*exp 4)*T^(exponent σ)*(log T)^3 := by ring
        _ ≤ _ := by gcongr; dsimp [C]; linarith [div_pos sp (pow_pos l2 3)]
  · have b := small σ T hσ ht (lt_of_not_ge h8)
    have sc : S/(log 2)^3≤C := by dsimp [C];linarith [mul_pos gp (exp_pos 4)]
    calc
      _ ≤ S := b
      _ = (S/(log 2)^3)*1*(log 2)^3 := by field_simp
      _ ≤ _ := by gcongr

theorem density_log_five : ∃ C : ℝ, 0<C ∧ ∀ σ T : ℝ, 1/2≤σ → σ≤1 → 2≤T →
    (zeroCount σ T:ℝ)≤C*T^(exponent σ)*(log T)^5 := by
  obtain ⟨C,cp,M⟩ := uniform_log_three
  have lp : 0<log 2 := log_pos (by norm_num)
  refine ⟨C/(log 2)^2,by positivity,?_⟩
  intro σ T hσ hs ht
  have h := log_le_log (by norm_num : (0:ℝ)<2) ht
  have tp : 0<T := by linarith
  have hp := lp.trans_le h
  apply (M σ T hσ hs ht).trans
  calc
    _ ≤ (C/(log 2)^2*T^(exponent σ)*(log T)^3)*(log T)^2 := by
      have eq : C*T^(exponent σ)*(log T)^3=(C/(log 2)^2*T^(exponent σ)*(log T)^3)*(log 2)^2 := by field_simp
      rw [eq]; gcongr
    _ = _ := by ring
theorem critical_line_count : ∃ G : ℝ, 0<G ∧ ∀ T : ℝ, 2≤T →
    (zeroCount (1/2) T:ℝ)≤G*T*log T := by
  obtain ⟨G,h,Gb⟩ := total_count
  exact ⟨G,h,fun T ht => Gb (1/2) T le_rfl ht⟩

theorem interior_all_sigma : ∃ F : ℝ, 0<F ∧ ∀ σ T : ℝ, 8≤T →
    1/2+2/log T≤σ → (zeroCount σ T:ℝ)≤F*T^(exponent σ)*(log T)^3 := by
  obtain ⟨F,hF,b⟩ := interior
  refine ⟨F,hF,?_⟩
  intro σ T ht hσ
  by_cases h : σ≤1
  · exact b σ T ht hσ h
  · apply (zeroCount_le_iff ..).mpr
    intro S hS
    have empty : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
      riemannZeta_ne_zero_of_one_le_re ((le_of_not_ge h).trans (hS z hz).2.1) (hS z hz).1
    rw [empty,Finset.sum_empty]
    have : 0<log T := log_pos (by linarith)
    have : 0<T := by linarith
    positivity
end InghamFinish
