import Rows
open Complex
noncomputable section
namespace RMap
open G
def polyOK (z p : G) (n : ℕ) (B E : ℚ) : Prop :=
  size z ≤ B ∧ B/((n:ℚ)+1) ≤ 1/2 ∧ B^n / n.factorial * 2 + size (sub (poly z n) p) ≤ E
lemma fromPoly {z p n B E} (h : polyOK z p n B E) :
    ‖Complex.exp (val z)-val p‖ ≤ (E:ℝ) := near_poly _ _ _ _ _ h.1 h.2.1 h.2.2
def valid (n : ℕ) : Prop :=
  let r := row n
  let z := scale (-r.q) centerG
  0≤r.q ∧ r.q+1/10^9≤4 ∧ size r.w ≤ 2 ∧
  polyOK (r.q,0) ((n:ℚ),0) 29 4 (1/10^9) ∧
  z.1 ≤ 0 ∧ r.p.1^2+r.p.2^2 ≤ 1 ∧
  polyOK (scale (1/16) z) r.p 25 (5/2) (1/10^10) ∧
  16*(1/10^10:ℚ) + size (sub (powG r.p 16) r.w) ≤ 1/10^8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rows_valid {n : ℕ} (hn : 1≤n) (hm : n≤30) : valid n := by
  interval_cases n <;> unfold valid polyOK <;> decide +kernel
theorem row_bounds {n : ℕ} (hn : 1≤n) (hm : n≤30) :
    |Real.log n - (row n).q| ≤ 1/10^9 ∧ ‖wt n center-val (row n).w‖ ≤ 1/10^7 ∧
    0 ≤ (row n).q ∧ (row n).q+1/10^9 ≤ 4 ∧ size (row n).w ≤ 2 := by
  obtain ⟨hq,h4,hw,hl,hz,hp,he,ht⟩ := rows_valid hn hm
  have hlog := log_near hn _ hq (fromPoly hl)
  exact ⟨hlog,wt_near hq hlog (exp16 _ _ _ _ _ hz hp (fromPoly he) ht),hq,h4,hw⟩
def A (n : ℕ) := scale (coeffQ n) (row n).w
def B (n : ℕ) := scale (-(row n).q) (A n)
def K (n : ℕ) : ℚ := (size (A n)+1/10^6)*((row n).q+1/10^9)^2
def sumG (g : ℕ → G) : ℕ → G
| 0 => (0,0)
| n+1 => add (sumG g n) (g (n+1))
lemma val_sumG (g : ℕ → G) (n : ℕ) :
    val (sumG g n) = ∑ i ∈ Finset.range n, val (g (i+1)) := by
  induction n with
  | zero => simp [sumG,val,Complex.ext_iff]
  | succ n ih => simp [sumG,ih,Finset.sum_range_succ]
set_option maxRecDepth 20000 in
theorem totals : size (sumG A 30) < 1/10000 ∧ 4/5 < (sumG B 30).1 ∧
    (∑ i ∈ Finset.range 30, K (i+1)) < 2 := by decide +kernel
end RMap
