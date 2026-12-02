import MR5MaskedCenter
import MR5LogSmoothing
import MR5Compact

noncomputable section
set_option autoImplicit false
open Finset Filter Set
namespace MR2016

lemma dyadic_closed_sum {X x y : ℝ} (xp : 0<X) (xx : X≤x) (xy : x≤y) (yu : y≤2*X) (f : ℕ → ℝ) :
    (∑ n ∈ dyadicNaturals X, if x≤(n:ℝ) ∧ (n:ℝ)≤y then f n else 0)=intervalSum f x y := by
  rw [←Finset.sum_filter,intervalSum]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter,Finset.mem_Icc,Nat.ceil_le,Nat.le_floor_iff (xp.trans_le (xx.trans xy)).le,
    mem_dyadic X xp.le]
  constructor <;> intro h
  · exact h.2
  · exact ⟨⟨xx.trans h.1,h.2.trans yu⟩,h⟩

lemma logBlock_endpoints {X z R : ℝ} (xp : 0<X) (xl : X≤Real.exp z) (rp : 0<R)
    (ub : Real.exp (z+R)≤2*X) (f : ℕ → ℝ) (fb : ∀ n : ℕ, 0<n → |f n|≤1) :
    |logBlock (dyadicNaturals X) f R z - intervalSum f (Real.exp z) (Real.exp (z+R))|≤1 := by
  let S := dyadicNaturals X
  have xy := Real.exp_le_exp.mpr (by linarith : z≤z+R)
  rw [←dyadic_closed_sum xp xl xy ub f,logBlock,←Finset.sum_sub_distrib]
  let y := Real.exp (z+R)
  have zero (n : ℕ) (m : n∈S) (ne : (n:ℝ)≠y) :
      (if z≤Real.log n ∧ Real.log n<z+R then f n else 0) -
      (if Real.exp z≤(n:ℝ) ∧ (n:ℝ)≤Real.exp (z+R) then f n else 0) = 0 := by
    have np := xp.trans_le ((mem_dyadic X xp.le n).mp m).1
    have e : Real.log n<z+R ↔ (n:ℝ)≤Real.exp (z+R) := (Real.log_lt_iff_lt_exp np).trans (lt_iff_le_and_ne.trans (and_iff_left ne))
    simp only [Real.le_log_iff_exp_le np,e,sub_self]
  by_cases eq : ∃ n : ℕ, (n:ℝ)=y
  · obtain ⟨n,eq⟩ := eq
    by_cases m : n∈S
    · rw [Finset.sum_eq_single_of_mem n m (fun d hd dn => zero d hd (by rw [←eq]; exact_mod_cast dn))]
      have l : Real.log n=z+R := by rw [eq,Real.log_exp]
      rw [l]; simp [eq,xy,y]; exact fb _ (Nat.cast_pos.mp (xp.trans_le ((mem_dyadic X xp.le n).mp m).1))
    · rw [Finset.sum_eq_zero (fun d hd => zero d hd (fun he => m (Nat.cast_injective (R := ℝ) (he.trans eq.symm) ▸ hd)))]
      norm_num
  · rw [Finset.sum_eq_zero (fun n hn => zero n hn (fun e => eq ⟨n,e⟩))]; norm_num

def realLogMean (X : ℝ) (f : ℕ → ℝ) (s z : ℝ) :=
  Real.exp (-z)/(Real.exp s-1)*logBlock (dyadicNaturals X) f s z

lemma realLogMean_cast (X : ℝ) (f : ℕ → ℝ) (s z : ℝ) :
    ((realLogMean X f s z:ℝ):ℂ)=logWindow (dyadicNaturals X) (fun n => (f n:ℂ)) s z := by
  dsimp [realLogMean,logBlock,logWindow]; push_cast; congr 1
  apply Finset.sum_congr rfl; intro n _; split_ifs <;> simp

lemma log_mean_long_point {X z R A E : ℝ} (xp : 1≤X) (xl : X≤Real.exp z) (rp : 0<R)
    (R1 : R≤1) (ub : Real.exp (z+R)≤2*X) (f : ℕ → ℝ) (fb : ∀ n : ℕ, 0<n → |f n|≤1)
    (center : ∀ x y : ℝ, X≤x → x≤y → y≤4*X → |intervalSum f x y-(y-x)*A|≤E) :
    |realLogMean X f R z - intervalSum f X (2*X)/X| ≤ (2*E+1)/(X*R) := by
  have Xp := zero_lt_one.trans_le xp
  let x := Real.exp z
  let y := Real.exp (z+R)
  let h := y-x
  have den : R≤Real.exp R-1 := by linarith [Real.add_one_le_exp R]
  have hv : h=x*(Real.exp R-1) := by dsimp [h,x,y]; rw [Real.exp_add]; ring
  have hh : X*R≤h := hv ▸ mul_le_mul xl den rp.le (Real.exp_pos z).le
  have hp := (mul_pos Xp rp).trans_le hh
  have ab : x≤y := by dsimp [h] at hp; linarith
  have D := center x y xl ab (ub.trans (by linarith))
  have T := center X (2*X) le_rfl (by linarith) (by linarith)
  rw [show 2*X-X=X by ring] at T
  have e := logBlock_endpoints Xp xl rp ub f fb
  have near : |realLogMean X f R z-A|≤(1+E)/h := by
    have eq : realLogMean X f R z-A=(logBlock (dyadicNaturals X) f R z-h*A)/h := by
      dsimp [realLogMean]; rw [hv,Real.exp_neg]; dsimp [x]; field_simp [(rp.trans_le den).ne']
    rw [eq,abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp]; apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2,(abs_le.mp D).1,(abs_le.mp D).2,
      show Real.exp (z+R)=y from rfl,show Real.exp z=x from rfl,show h=y-x from rfl]
  have long : |intervalSum f X (2*X)/X-A|≤E/X := by
    rw [show _/X-A=(intervalSum f X (2*X)-X*A)/X by field_simp,abs_div,abs_of_pos Xp,div_le_div_iff_of_pos_right Xp]; exact T
  have EN := (abs_nonneg _).trans T
  have hX : X*R≤X := mul_le_of_le_one_right Xp.le R1
  have compare := abs_sub (realLogMean X f R z-A) (intervalSum f X (2*X)/X-A)
  rw [sub_sub_sub_cancel_right] at compare
  apply compare.trans ((add_le_add near long).trans _)
  calc
    _ ≤ (1+E)/(X*R)+E/(X*R) := add_le_add (div_le_div_of_nonneg_left (by linarith) (mul_pos Xp rp) hh)
      (div_le_div_of_nonneg_left EN (mul_pos Xp rp) hX)
    _ = _ := by ring
end MR2016
