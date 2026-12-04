import TailNodeTable
import TailWitness
namespace PrimeTail
open Real
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem abs_distIndex (j k : ℕ) : |(j:ℝ)-k| = distIndex j k := by
  unfold distIndex
  rcases le_total j k with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

theorem weighted_congr (cs : List ℤ) (f g : ℕ → ℝ) (n : ℕ)
    (hg : ∀ k, n ≤ k → k < n+cs.length → f k = g k) :
    weighted cs f n = weighted cs g n := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    simp only [weighted]
    rw [hg _ le_rfl (by simp),ih _ (fun k hl hu => hg _ (by omega) (by simp; omega))]

theorem witness_node_val (j : ℕ) (hj : j ≤ 108) :
    (nodeNum j : ℝ) = ((B:ℝ)^2)^216 * (2*10000000000*witness (j*step primalA primalR)) := by
  rw [node_cast j hj]
  unfold witness raw
  rw [← mul_assoc (2*10000000000:ℝ)]
  norm_num1
  rw [one_mul]
  congr 1
  apply weighted_congr
  intro k _ _
  let h := step primalA primalR
  have ha : 0<primalA := by norm_num [primalA]
  have hr : 0<primalR := by norm_num [primalR]
  have hr1 : primalR<1 := by norm_num [primalR]
  have hh := (step_pos ha hr hr1).le
  have hsub : green primalA (j*h-k*h) = green primalA (distIndex j k*h) := by
    simp only [green, ← sub_mul,abs_mul,abs_distIndex,Nat.abs_cast]
  have hadd : (j:ℝ)*h+k*h = (j+k:ℕ)*h := by push_cast; ring
  change _ = pairG primalA (k*h) (j*h)
  rw [pairG,hsub,hadd,grid_green ha hr hr1,grid_green ha hr hr1]

theorem witness_node (j : ℕ) (hj : j ≤ 108) :
    (if j ≤ 12 then (1+primalR^2)/(2*primalR) else 0) ≤ witness (j*step primalA primalR) := by
  have ht := all_nodes j hj
  have he := witness_node_val j hj
  have hB : 0 < (B:ℝ) := by norm_num [B]
  have hA : 0 < (A:ℝ) := by norm_num [A]
  have hr : primalR = (A:ℝ)/(B:ℝ) := by norm_num [primalR,A,B]
  have hpow : 0 < ((B:ℝ)^2)^216 := by positivity
  by_cases h : j≤12
  · simp only [testNode,h,ite_true,decide_eq_true_eq] at ht
    simp only [h,ite_true,hr]
    have hc := (Int.cast_le (R := ℝ)).mpr ht
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_add] at hc
    rw [he] at hc
    have hc' : ((Q:ℝ)*((B:ℝ)^2+(A:ℝ)^2)) * ((B:ℝ)^2)^216 ≤
        ((A:ℝ)*B*(2*10000000000*witness (j*step primalA primalR))) * ((B:ℝ)^2)^216 := by
      exact hc.trans_eq (by ring)
    have hc'' := (mul_le_mul_iff_left₀ hpow).mp hc'
    norm_num [Q,A,B,primalR] at hc'' ⊢
    linarith
  · simp only [testNode,h,ite_false,decide_eq_true_eq] at ht
    simp only [h,ite_false]
    have hc : (0:ℝ) ≤ nodeNum j := by exact_mod_cast ht
    rw [he] at hc
    have hval := nonneg_of_mul_nonneg_right hc hpow
    linarith
end
end PrimeTail
