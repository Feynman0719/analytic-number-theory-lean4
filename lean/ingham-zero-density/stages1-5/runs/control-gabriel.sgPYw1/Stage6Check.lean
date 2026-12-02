import Rectangle
import RightEdge
noncomputable section
set_option autoImplicit false
open Complex Filter MeasureTheory ArithmeticFunction Set Gabriel Ingham
open scoped Topology
namespace Stage6Check
/-- The unregularized moment, with the literature cutoff and exponents expanded. -/
theorem paper_moment (δ : ℝ) (hδ : 0<δ) :
    ∃ A B C : ℝ, 0<A ∧ 0<B ∧ 0<C ∧ ∀ K : ℕ, 2≤K →
    ∀ T e x : ℝ, 2≤T → 0<e → e≤1 →
    let β := 1+δ/Real.log K
    let θ := (x-1/2)/(β-1/2)
    β≤3/2 → 1/2≤x → x≤β →
    (∫ t in e..T+e, ‖riemannZeta ⟨x,t⟩ * (∑ n ∈ Finset.Icc 1 K, (moebius n:ℂ)/(n:ℂ)^(⟨x,t⟩:ℂ))-1‖^(4/(3-θ))) ≤
      (3^6*(‖(⟨x,e⟩:ℂ)‖/‖(⟨x,e⟩:ℂ)-1‖))^(4/(3-θ))*
      ((leftMass A B K T)^(3*(1-θ)/(3-θ))*(rightMass C K T)^(2*θ/(3-θ))) := by
  obtain ⟨A,B,C,hA,hB,hC,M⟩ := rectangle_moment δ hδ
  refine ⟨A,B,C,hA,hB,hC,?_⟩
  intro K hk T e x hT he he'
  obtain ⟨X,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K≠0)
  have eq (s : ℂ) : mollifier X s = ∑ n ∈ Finset.Icc 1 (X+1), (moebius n:ℂ)/(n:ℂ)^s := by
    rw [mollifier_sum]; apply Finset.sum_congr rfl; intro n hn
    have h := (Finset.mem_Icc.mp hn).1
    have hz : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
    rw [wave,Complex.cpow_def_of_ne_zero hz,Complex.natCast_log,neg_mul,Complex.exp_neg,div_eq_mul_inv]
  simp only [Nat.cast_succ]
  intro hb hx hx'
  simpa only [remainderK,eq,Fourth.line,weight,order,leftPower,rightPower,poleFactor] using
    M X hk T e x hT he he' hb ⟨hx,hx'⟩

/-- Stage ② and the analytic estimate on precisely the same displaced edge. -/
theorem rectangle_count (δ : ℝ) (hδ : 0<δ) :
    ∃ A B C : ℝ, 0<A ∧ 0<B ∧ 0<C ∧ ∀ (X : ℕ), 2≤X+1 →
    ∀ a σ T : ℝ, 1/2<a → a≤σ → σ≤1 → 2≤T →
    let K := (X:ℝ)+1
    let β := 1+δ/Real.log K
    β≤3/2 → ∀ᶠ e in 𝓝[>] (0:ℝ),
    let w := weight β (a-e)
    2*Real.pi*((σ-(a-e))*(zeroCount σ T:ℝ)) ≤
      (2+3*(2*3^6:ℝ)^(order w)*((leftMass A B K T)^(leftPower w)*(rightMass C K T)^(rightPower w)))+
      (2/Real.log 2+1)+(2*Real.log (100*(10+(T+e))^6*(1+X)^2)/Real.log (30/29)+3)*Real.pi*(4-(a-e)) := by
  obtain ⟨A,B,C,hA,hB,hC,M⟩ := rectangle_log δ hδ
  refine ⟨A,B,C,hA,hB,hC,?_⟩
  intro X hX a σ T ha has hs hT
  dsimp only
  intro hb
  have hK : (2:ℝ)≤X+1 := by exact_mod_cast hX
  have β := lt_add_of_pos_right 1 (div_pos hδ (Real.log_pos (by linarith : (1:ℝ)<X+1)))
  filter_upwards [ingham_left_integral X ha.le has hs hT,eventually_left_edge ha] with e count he
  have est := M X hX T e (a-e) hT he.1 he.2.1 hb ⟨he.2.2,by linarith [he.1]⟩
  simp only [funext (Fourth.line_eq _)] at est
  exact count.trans (add_le_add_left (add_le_add_left est _) _)
end Stage6Check
