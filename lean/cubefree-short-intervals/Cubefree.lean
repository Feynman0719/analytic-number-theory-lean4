import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace Cubefree

def IsFree (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ n
noncomputable def scale (x : ℝ) := x ^ (1 / 7 : ℝ) * Real.log x
noncomputable def optimal : ℝ := 1 / scale 2
def Good (C x : ℝ) : Prop := ∃ n : ℕ, IsFree n ∧ x < n ∧ (n : ℝ) ≤ x + C * scale x

theorem scale_pos {x : ℝ} (hx : 1 < x) : 0 < scale x := by
  unfold scale
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.log_pos hx)

theorem necessary {C : ℝ} (h : Good C 2) : optimal ≤ C := by
  obtain ⟨n, _, hn, hmax⟩ := h
  have hi : 2 < n := by exact_mod_cast hn
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  apply (div_le_iff₀ (scale_pos (by norm_num : (1:ℝ)<2))).2
  linarith

theorem shape (a : ℝ) : 1-a^5-(1-a)^5 ≤ 15/16 := by
  nlinarith only [sq_nonneg (a-1/2), sq_nonneg ((a-1/2)^2)]

theorem pade (u a b : ℝ) (hu : 0<u) (ha : 0<a) (hb : 0<b) :
    (b-a)*(a+b-3*u)/u^3+b*(5*a-b+3*u)/(u+a)^3+a*(a-5*b-3*u)/(u+b)^3 =
    b^5/(u^3*(u+b)^3)-a^5/(u^3*(u+a)^3)-(b-a)^5/((u+a)^3*(u+b)^3) := by
  field_simp [ne_of_gt hu, ne_of_gt (add_pos hu ha), ne_of_gt (add_pos hu hb)]
  ring

end Cubefree
namespace Cubefree

def testFree (n : ℕ) : Bool :=
  (List.range 16).all fun d => decide (d < 2 ∨ ¬ d ^ 3 ∣ n)

theorem testFree_sound {n : ℕ} (hn : 0<n) (hu : n<4096) (h : testFree n = true) : IsFree n := by
  intro p hp hd
  have hbound := Nat.le_of_dvd hn hd
  have hlt : p < 16 := by
    by_contra! hh
    have ht := Nat.pow_le_pow_left hh 3
    omega
  have hm := List.all_eq_true.mp h p (List.mem_range.mpr hlt)
  simp only [decide_eq_true_eq] at hm
  exact hm.elim (fun hl => (Nat.not_lt_of_ge hp.two_le) hl) (fun hf => hf hd)

def offsets (n : ℕ) : List ℕ := List.range (if n < 4 then 1 else if n < 16 then 2 else 4)
def nearby (n : ℕ) : Bool := (offsets n).any fun i => testFree (n+i+1)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem small_certificate : (List.range 3001).all (fun n => decide (n<2) || nearby n) = true := by
  decide

theorem budget {x C : ℝ} {k : ℕ} (hx : 2 ≤ x) (hk : (2:ℝ)^k ≤ x)
    (hc : optimal ≤ C) : (k:ℝ) ≤ C * scale x := by
  have hs := scale_pos (by norm_num : (1:ℝ)<2)
  have hp : (2:ℝ)^(1/7:ℝ) ≤ x^(1/7:ℝ) := Real.rpow_le_rpow (by norm_num) hx (by norm_num)
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^k) hk
  rw [Real.log_pow] at hl
  have hprod := mul_le_mul hp hl (mul_nonneg (Nat.cast_nonneg k) (Real.log_pos (by norm_num)).le)
    (Real.rpow_nonneg (by linarith : 0 ≤ x) _)
  have hscale : (k:ℝ)*scale 2 ≤ scale x := by unfold scale; linarith only [hprod]
  have h0 : (0:ℝ) ≤ scale x := (scale_pos (by linarith)).le
  calc
    (k:ℝ) ≤ optimal * scale x := by
      unfold optimal
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀ hs).2 hscale
    _ ≤ _ := mul_le_mul_of_nonneg_right hc h0

theorem small_interval {x C : ℝ} (hx : 2 ≤ x) (hu : x < 3001) (hc : optimal ≤ C) : Good C x := by
  let n := ⌊x⌋₊
  have hn : (n:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hnext : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  have hlo : 2 ≤ n := (Nat.le_floor hx)
  have hh : n < 3001 := by exact_mod_cast (show (n:ℝ)<3001 by linarith)
  have he := List.all_eq_true.mp small_certificate n (List.mem_range.mpr hh)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at he
  have hv := he.resolve_left (by omega)
  obtain ⟨i, hi, hv⟩ := List.any_eq_true.mp hv
  change i ∈ List.range _ at hi
  have hi' := List.mem_range.mp hi
  change i < (if n < 4 then 1 else if n < 16 then 2 else 4) at hi'
  have hi4 : i < 4 := by split at hi' <;> grind
  refine ⟨n+i+1, testFree_sound (by omega) (by omega) hv, ?_, ?_⟩
  · push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i]
  · have hb : (i:ℝ)+1 ≤ C*scale x := by
      by_cases h4 : n<4
      · simp [h4] at hi'
        subst i
        simpa using budget (k:=1) hx (by simpa using hx) hc
      · by_cases h16 : n<16
        · simp [h4,h16] at hi'
          have hn4 : (4:ℝ) ≤ n := by exact_mod_cast (show 4≤n by omega)
          have h := budget (k:=2) hx (by norm_num; linarith) hc
          have hi1 : (i:ℝ) ≤ 1 := by exact_mod_cast (show i≤1 by omega)
          norm_num at h
          linarith
        · have hn16 : (16:ℝ) ≤ n := by exact_mod_cast (show 16≤n by omega)
          have h := budget (k:=4) hx (by norm_num; linarith) hc
          have hi3 : (i:ℝ) ≤ 3 := by exact_mod_cast (show i≤3 by omega)
          norm_num at h
          linarith
    push_cast
    linarith
end Cubefree
namespace Cubefree
theorem shape_kernel (a z : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hz : 0 ≤ z) :
    ((1+a*z)^3-a^5*(1+z)^3-(1-a)^5) /
      ((1+z)^3*(1+a*z)^3) ≤ 15/16 := by
  let c := 1-a^5-(1-a)^5
  have hb : 0 ≤ 1-a := by linarith
  have hone : 1-a ≤ 1 := by linarith
  have hpow (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) : x^(n+1) ≤ x := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hx hx') hx
  have h5 := hpow (1-a) hb hone 4
  have h2 := hpow a ha ha1 1
  have h3 := hpow a ha ha1 2
  norm_num at h5 h2 h3
  have h1' : a-a^5 ≤ c := by dsimp [c]; linarith
  have h2' : a^2-a^5 ≤ c := by linarith
  have h3' : a^3-a^5 ≤ c := by linarith
  have U : (1+a*z)^3-a^5*(1+z)^3-(1-a)^5 ≤ c*(1+z)^3 := by
    have x1 := mul_le_mul_of_nonneg_right h1' hz
    have x2 := mul_le_mul_of_nonneg_right h2' (sq_nonneg z)
    have x3 := mul_le_mul_of_nonneg_right h3' (pow_nonneg hz 3)
    dsimp [c] at *
    linarith only [x1,x2,x3]
  have hm : 1 ≤ (1+a*z)^3 := one_le_pow₀ (by nlinarith [mul_nonneg ha hz])
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ c*(1+z)^3 := U
    _ ≤ (15/16)*(1+z)^3 := mul_le_mul_of_nonneg_right (shape a) (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ 15/16*(1+z)^3 by positivity)]
end Cubefree

namespace Cubefree

def AllIntervals (C : ℝ) : Prop := ∀ x : ℝ, 2 ≤ x → Good C x

theorem necessary_all {C : ℝ} (h : AllIntervals C) : optimal ≤ C :=
  necessary (h 2 le_rfl)

theorem small_iff (C : ℝ) :
    (∀ x : ℝ, 2 ≤ x → x < 3001 → Good C x) ↔ optimal ≤ C := by
  constructor
  · intro h
    exact necessary (h 2 le_rfl (by norm_num))
  · intro h x hx hmax
    exact small_interval hx hmax h
end Cubefree
