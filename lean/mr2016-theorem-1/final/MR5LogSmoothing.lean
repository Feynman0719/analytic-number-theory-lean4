import MR5LongWindow
import MR5LogWindow

noncomputable section
set_option autoImplicit false
open Finset Set MeasureTheory
namespace MR2016

def logCoverage (a b s t : ℝ) := max 0 (min b t-max a (t-s))/s

private lemma coverage_limits (a b s t : ℝ) (sp : 0<s) : 0≤logCoverage a b s t ∧ logCoverage a b s t≤1 := by
  refine ⟨div_nonneg (le_max_left ..) sp.le,?_⟩
  rw [logCoverage,div_le_one sp,max_le_iff]; exact ⟨sp.le,by linarith [min_le_right b t,le_max_right a (t-s)]⟩

lemma coverage_integral {a b s : ℝ} (ab : a≤b) (t : ℝ) :
    (∫ z in a..b, if z≤t ∧ t<z+s then (1:ℝ) else 0)=s*logCoverage a b s t ∨ s=0 := by
  by_cases zero : s=0
  · exact Or.inr zero
  left
  have eq (z : ℝ) : (if z≤t ∧ t<z+s then (1:ℝ) else 0)=(Set.Ioc (t-s) t).indicator (fun _ => (1:ℝ)) z := by
    simp only [Set.indicator,Set.mem_Ioc]; congr 1; apply propext; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  simp_rw [eq]
  rw [intervalIntegral.integral_of_le ab,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    Set.Ioc_inter_Ioc,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc]
  dsimp [logCoverage]
  rw [max_comm (t-s) a,min_comm t b,max_comm]
  field_simp

private lemma one_weight_error (x y s : ℝ) (xp : 0<x) (xy : x≤y) (sp : 0<s)
    {n : ℕ} (np : 0<n) :
    |(if x≤(n:ℝ) ∧ (n:ℝ)≤y then (1:ℝ) else 0)-logCoverage (Real.log x) (Real.log y) s (Real.log n)| ≤
      (if x≤(n:ℝ) ∧ (n:ℝ)≤x+(Real.exp s-1)*y then 1 else 0) +
      (if y≤(n:ℝ) ∧ (n:ℝ)≤y+(Real.exp s-1)*y then 1 else 0) := by
  have nr : 0<(n:ℝ) := Nat.cast_pos.mpr np
  have yp := xp.trans_le xy
  have ep : 1≤Real.exp s := Real.one_le_exp sp.le
  have dx : Real.exp s*x≤x+(Real.exp s-1)*y := by nlinarith only [mul_le_mul_of_nonneg_left xy (sub_nonneg.mpr ep)]
  have dy : y+(Real.exp s-1)*y=Real.exp s*y := by ring
  let W := logCoverage (Real.log x) (Real.log y) s (Real.log n)
  have bd := coverage_limits (Real.log x) (Real.log y) s (Real.log n) sp
  by_cases before : (n:ℝ)<x
  · have ln := Real.log_lt_log nr before
    have z : W=0 := by dsimp [W,logCoverage]; rw [max_eq_left (by linarith [min_le_right (Real.log y) (Real.log n),le_max_left (Real.log x) (Real.log n-s)]),zero_div]
    change |(if _ then 1 else 0)-W|≤_
    simp [not_le.mpr before,not_le.mpr (before.trans_le xy),z]
  have xn := le_of_not_gt before
  by_cases inside : (n:ℝ)≤y
  · by_cases edge : (n:ℝ)≤x+(Real.exp s-1)*y
    · simp only [xn,inside,edge,and_self,ite_true]; rw [abs_of_nonneg (by linarith [bd.2])]
      split_ifs <;> linarith [bd.1]
    · have nlo : s+Real.log x ≤ Real.log n := by
        rw [←Real.log_exp s,←Real.log_mul (Real.exp_pos _).ne' xp.ne']
        exact Real.log_le_log (by positivity) (dx.trans (le_of_not_ge edge))
      have hi := Real.log_le_log nr inside
      have z : W=1 := by dsimp [W,logCoverage]; rw [min_eq_right hi,max_eq_right (by linarith : Real.log x≤Real.log n-s),sub_sub_cancel,max_eq_right sp.le,div_self sp.ne']
      change |(if _ then 1 else 0)-W|≤_
      simp [xn,inside,edge,z]; split_ifs <;> norm_num
  · have yn := (lt_of_not_ge inside).le
    by_cases edge : (n:ℝ)≤y+(Real.exp s-1)*y
    · simp only [inside,and_false,ite_false,zero_sub,abs_neg,yn,edge,and_self,ite_true,abs_of_nonneg bd.1]
      split_ifs <;> linarith [bd.2]
    · have l : Real.log y≤Real.log n-s := by
        have v := Real.log_le_log (mul_pos (Real.exp_pos s) yp) (dy ▸ le_of_not_ge edge)
        rw [Real.log_mul (Real.exp_pos _).ne' yp.ne',Real.log_exp] at v; linarith
      have z : W=0 := by dsimp [W,logCoverage]; rw [max_eq_left (by linarith [min_le_left (Real.log y) (Real.log n),le_max_right (Real.log x) (Real.log n-s)]),zero_div]
      change |(if _ then 1 else 0)-W|≤_
      simp [inside,edge,z]; split_ifs <;> norm_num

def logBlock (S : Finset ℕ) (f : ℕ → ℝ) (s z : ℝ) :=
  ∑ n ∈ S, if z≤Real.log n ∧ Real.log n<z+s then f n else 0

lemma logBlock_integral (S : Finset ℕ) (f : ℕ → ℝ) {a b s : ℝ} (ab : a≤b) (sp : 0<s) :
    (∫ z in a..b,logBlock S f s z)/s =
    ∑ n ∈ S,f n*logCoverage a b s (Real.log n) := by
  let I := fun n : ℕ => Set.Ioc (Real.log n-s) (Real.log n)
  let g := fun (n : ℕ) => (I n).indicator (fun _ : ℝ => f n)
  have eq (n : ℕ) (z : ℝ) : (if z≤Real.log n ∧ Real.log n<z+s then f n else 0)=g n z := by
    simp only [g,I,Set.indicator,Set.mem_Ioc]; congr 1; apply propext; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have ii (n : ℕ) : IntervalIntegrable (g n) volume a b :=
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc).intervalIntegrable
  unfold logBlock; simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum (fun n _ => ii n),Finset.sum_div]
  apply Finset.sum_congr rfl; intro n _
  have one (z) : g n z=f n*(if z≤Real.log n ∧ Real.log n<z+s then (1:ℝ) else 0) := by
    rw [←eq]; split_ifs <;> simp
  simp_rw [one]
  rw [intervalIntegral.integral_const_mul,(coverage_integral ab (Real.log n)).resolve_right sp.ne']
  field_simp

private lemma count_edge (S : Finset ℕ) {x d : ℝ} (xp : 0<x) (dn : 0≤d) :
    (∑ n ∈ S,if x≤(n:ℝ) ∧ (n:ℝ)≤x+d then (1:ℝ) else 0) ≤ d+2 := by
  let e := max 1 d
  let V := S.filter (fun n : ℕ => x≤(n:ℝ) ∧ (n:ℝ)≤x+d)
  have sub : V⊆window x e := by
    intro n m
    obtain ⟨_,l,h⟩ := Finset.mem_filter.mp m
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr l,Nat.le_floor (h.trans (add_le_add_right (le_max_right 1 d) x))⟩
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have count : (V.card:ℝ)≤((window x e).card:ℝ) := by exact_mod_cast Finset.card_le_card sub
  have up := (abs_le.mp (window_card xp.le (le_max_left 1 d))).2
  change _ - e≤1 at up
  have ee : e≤d+1 := max_le (by linarith) (by linarith)
  linarith

/-- Averaging one relative-length window recovers a fixed additive interval.
Only the two boundary strips contribute to the error. -/
theorem additive_log_smoothing (S : Finset ℕ) (f : ℕ → ℝ) (hn : ∀ n ∈ S, 0<n)
    (fb : ∀ n ∈ S, |f n|≤1) {x y s : ℝ} (xp : 0<x) (xy : x≤y) (sp : 0<s) :
    |(∑ n ∈ S,if x≤(n:ℝ) ∧ (n:ℝ)≤y then f n else 0)-
      (∫ z in Real.log x..Real.log y,logBlock S f s z)/s|≤2*((Real.exp s-1)*y+2) := by
  let d := (Real.exp s-1)*y
  have dn : 0≤d := mul_nonneg (sub_nonneg.mpr (Real.one_le_exp sp.le)) (xp.trans_le xy).le
  rw [logBlock_integral S f (Real.log_le_log xp xy) sp,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ n ∈ S, ((if x≤(n:ℝ) ∧ (n:ℝ)≤x+d then (1:ℝ) else 0)+
        (if y≤(n:ℝ) ∧ (n:ℝ)≤y+d then 1 else 0)) := by
      apply Finset.sum_le_sum; intro n h
      have eq : (if x≤(n:ℝ) ∧ (n:ℝ)≤y then f n else 0)=f n*(if x≤(n:ℝ) ∧ (n:ℝ)≤y then 1 else 0) := by split_ifs <;> ring
      rw [eq,←mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (fb n h)).trans (one_weight_error x y s xp xy sp (hn n h))
    _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith [count_edge S xp dn,count_edge S (xp.trans_le xy) dn]

end MR2016
