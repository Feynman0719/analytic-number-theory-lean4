import Endpoint
import Recovery
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex MeasureTheory Set Ingham Fourth
namespace Gabriel
def weight (β x : ℝ) := (x-1/2)/(β-1/2)
def order (w : ℝ) := 4/(3-w)
def leftPower (w : ℝ) := 3*(1-w)/(3-w)
def rightPower (w : ℝ) := 2*w/(3-w)
theorem indices {w : ℝ} (hw : w∈Icc 0 1) :
    0<order w ∧ 1≤order w ∧ order w≤2 ∧
    1/order w=(1-w)*(3/4)+w*(1/2) ∧
    (3/4)*(1-w)*order w=leftPower w ∧ (1/2)*w*order w=rightPower w ∧
    leftPower w+rightPower w=1 := by
  have hd : 0<3-w := by linarith [hw.2]
  dsimp [order,leftPower,rightPower]
  refine ⟨div_pos (by norm_num) hd,(le_div_iff₀ hd).mpr (by linarith [hw.1]),
    (div_le_iff₀ hd).mpr (by linarith [hw.2]),?_,?_,?_,?_⟩ <;> field_simp <;> ring
theorem strip_weight {β x : ℝ} (hβ : 1<β) (hx : x∈Icc (1/2) β) : weight β x∈Icc 0 1 :=
  ⟨div_nonneg (by linarith [hx.1]) (by linarith), (div_le_one (by linarith)).mpr (by linarith [hx.2])⟩
def leftMass (A B K T : ℝ) := 2*3^8*leftBudget A B K (T+2)
def rightMass (C K T : ℝ) := C*(1+T/K)*Real.log K^2
theorem interpolate_masses {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f half)
    {β x e T L R : ℝ} (hβ : 1<β) (hx : x∈Icc (1/2) β) (hT : 0≤T)
    (hl : 0≤L) (hr : 0≤R)
    (bounded : ∃ M : ℝ, ∀ z : ℂ, z.re∈Icc (1/2) β → ‖f z‖≤M)
    (left : ∀ z : ℂ, z.re=1/2 → moment f z e (T+e) (4/3)≤L)
    (right : ∀ z : ℂ, z.re=β → moment f z e (T+e) 2≤R) :
    let w := weight β x
    moment f (x:ℂ) e (T+e) (order w)≤L^(leftPower w)*R^(rightPower w) := by
  let w := weight β x
  have hw := strip_weight hβ hx
  obtain ⟨hp,_,_,inv,a,b,_⟩ := indices hw
  have mpos (z : ℂ) (p : ℝ) : 0 ≤ moment f z e (T+e) p :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have g := finite_interval hf (by norm_num : (0:ℝ)<1/2) (by linarith : 1/2<β) hx (by linarith : e≤T+e)
    (by norm_num : (0:ℝ)<3/4) (by norm_num : (3/4:ℝ)<1) (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
    (Real.rpow_nonneg hl (3/4)) (Real.rpow_nonneg hr (1/2)) bounded
    (fun z hz => by norm_num only [show (1:ℝ)/(3/4)=4/3 by norm_num]; exact Real.rpow_le_rpow (mpos ..) (left z hz) (by norm_num))
    (fun z hz => by norm_num only [show (1:ℝ)/(1/2)=2 by norm_num]; exact Real.rpow_le_rpow (mpos ..) (right z hz) (by norm_num))
  change moment f (x:ℂ) e (T+e) (1/((1-w)*(3/4)+w*(1/2)))^((1-w)*(3/4)+w*(1/2)) ≤
    (L^(3/4:ℝ))^(1-w)*(R^(1/2:ℝ))^w at g
  change 1/order w=(1-w)*(3/4)+w*(1/2) at inv
  rw [← inv,one_div_one_div] at g
  have s := Real.rpow_le_rpow (Real.rpow_nonneg (mpos ..) _) g hp.le
  rw [← Real.rpow_mul (mpos ..),one_div_mul_cancel hp.ne',Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hl,← Real.rpow_mul hr,
    ← Real.rpow_mul hl,← Real.rpow_mul hr] at s
  simpa only [mul_assoc] using (show moment f (x:ℂ) e (T+e) (order w)≤L^(leftPower w)*R^(rightPower w) from by
    rw [← a,← b];exact s)
theorem localized_rectangle (δ : ℝ) (hδ : 0<δ) :
    ∃ A B C : ℝ, 0<A ∧ 0<B ∧ 0<C ∧ ∀ (X : ℕ), 2≤X+1 →
    ∀ T e x : ℝ, 2≤T → 0≤e → e≤1 →
    let K := (X:ℝ)+1
    let β := 1+δ/Real.log K
    let w := weight β x
    x∈Icc (1/2) β →
    moment (localized X (T+2)) (x:ℂ) e (T+e) (order w) ≤
      (leftMass A B K T)^(leftPower w)*(rightMass C K T)^(rightPower w) := by
  obtain ⟨A,B,hA,hB,left⟩ := left_window
  obtain ⟨C,hC,right⟩ := right_window hδ
  refine ⟨A,B,C,hA,hB,hC,?_⟩
  intro X hX T e x hT he he'
  dsimp only
  intro hx
  have hK : (2:ℝ)≤X+1 := by exact_mod_cast hX
  have hlog := Real.log_pos (by linarith : (1:ℝ)<X+1)
  have β : 1<1+δ/Real.log (X+1) := lt_add_of_pos_right _ (div_pos hδ hlog)
  apply interpolate_masses (localized_diff X (by linarith)) β hx (by linarith) _ _
    (localized_bound X (by linarith)) (left X hX T e hT he he') (right X hX T e hT)
  · unfold leftBudget;positivity
  · positivity
theorem rectangle_moment (δ : ℝ) (hδ : 0<δ) :
    ∃ A B C : ℝ, 0<A ∧ 0<B ∧ 0<C ∧ ∀ (X : ℕ), 2≤X+1 →
    ∀ T e x : ℝ, 2≤T → 0<e → e≤1 →
    let K := (X:ℝ)+1
    let β := 1+δ/Real.log K
    let w := weight β x
    β≤3/2 → x∈Icc (1/2) β →
    (∫ t in e..T+e, ‖remainderK X (line x t)‖^(order w)) ≤
      (3^6*poleFactor x e)^(order w)*
      ((leftMass A B K T)^(leftPower w)*(rightMass C K T)^(rightPower w)) := by
  obtain ⟨A,B,C,hA,hB,hC,m⟩ := localized_rectangle δ hδ
  refine ⟨A,B,C,hA,hB,hC,?_⟩
  intro X hX T e x hT he he'
  dsimp only
  intro hb hx
  have hK : (2:ℝ)≤X+1 := by exact_mod_cast hX
  have β := lt_add_of_pos_right 1 (div_pos hδ (Real.log_pos (by linarith : (1:ℝ)<X+1)))
  have i := indices (strip_weight β hx)
  exact (recover_moment X hx.1 (hx.2.trans hb) he he' hT i.1.le).trans
    (mul_le_mul_of_nonneg_left (m X hX T e x hT he.le he' hx) (Real.rpow_nonneg (by unfold poleFactor;positivity) _))
end Gabriel
