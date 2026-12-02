import MR5AdditiveTransfer

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Finset
namespace MR2016

def smoothingLoss (X h s R E : ℝ) := (18*s*X+4)/h+3*((2*E+1)/(X*R))+4*s

private lemma boundary_card {X h R : ℝ} (h1 : 1≤h) (hx : h≤X*R) (rp : 0<R) (ru : R≤1/10) :
    (((dyadicNaturals X).filter (fun n : ℕ => 2*X<(n+h)*Real.exp R)).card:ℝ) ≤ 10*X*R+1 := by
  have hr : 0<X*R := zero_lt_one.trans_le (h1.trans hx)
  have xp := pos_of_mul_pos_left hr rp.le
  have e := (div_le_iff₀ rp).mp (exp_window_bound rp (by linarith)).2.1
  let W := dyadicNaturals X
  let a := 2*X-10*X*R
  let d := 10*X*R
  have dr : 1≤d := by dsimp [d]; linarith
  have an : 0≤a := by dsimp [a]; nlinarith only [mul_le_mul_of_nonneg_left ru xp.le,xp]
  have sub : W.filter (fun n : ℕ => 2*X<(n+h)*Real.exp R) ⊆ window a d := by
    intro n m; obtain ⟨nW,hi⟩ := Finset.mem_filter.mp m
    have dy := (mem_dyadic X xp.le n).mp nW
    have xr : X*R≤X := mul_le_of_le_one_right xp.le (by linarith)
    have v : (n:ℝ)+h≤3*X := by linarith [dy.2]
    have ew := mul_le_mul e v (show 0≤(n:ℝ)+h by positivity) (show 0≤3*R by positivity)
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by dsimp [a]; nlinarith only [hi,ew,hx]),
      Nat.le_floor (by dsimp [a,d]; linarith [dy.2])⟩
  apply (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card sub) |>.trans
  linarith [(abs_le.mp (window_card an dr)).2]

/-- Convert the two relative-window mean squares into the original integer
exception count, making the discarded dyadic endpoint explicit. -/
theorem exceptions_by_log_gap {X h s R δ E : ℝ} (x1 : 1≤X) (h1 : 1≤h) (hx : h≤X*R)
    (sp : 0<s) (sr : s≤R) (ru : R≤1/10) (dp : 0<δ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ)
    (fb : ∀ n : ℕ,0<n → |f n|≤1)
    (center : ∀ g ∈ [sift B f,sift B (fun _ => 1)],∃ A : ℝ,∀ x y : ℝ, X≤x → x≤y → y≤4*X →
      |intervalSum g x y-(y-x)*A|≤E)
    (th : δ/10+2*smoothingLoss X h s R E+2*omitted X B/X+2/h ≤ δ+20000*Real.log (Real.log h)/Real.log h) :
    ((exceptions f X h δ).card:ℝ) ≤ 10*X*R+1+
      32400*X/δ^2*((∫ z : ℝ,logGap X (sift B f) s R z^2)+(∫ z : ℝ,logGap X (sift B (fun _ => 1)) s R z^2)) := by
  classical
  let W := dyadicNaturals X
  let S := exceptions f X h δ
  let good := fun n : ℕ => (n+h)*Real.exp R≤2*X
  let G := S.filter good
  let a := sift B f
  let b := sift B (fun _ => 1)
  let amp := fun (g : ℕ → ℝ) (n : ℕ) => X/h*(∫ z in Real.log n..Real.log (n+h),logGap X g s R z)
  let Eint := fun g : ℕ → ℝ => ∫ z : ℝ,logGap X g s R z^2
  have xp := zero_lt_one.trans_le x1
  have rp := sp.trans_le sr
  have hX := hx.trans (mul_le_of_le_one_right xp.le (by linarith))
  have subset : S⊆W := Finset.filter_subset ..
  have small (g : ℕ → ℝ) (m : g∈[a,b]) (n : ℕ) (hn : n∈G) : |deviation g X h n|≤9*amp g n+smoothingLoss X h s R E := by
    have nn := (mem_dyadic X xp.le n).mp (subset (Finset.mem_filter.mp hn).1)
    have bound (k : ℕ) (kp : 0<k) : |g k|≤1 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · dsimp [a,sift]; split_ifs <;> first | exact fb _ kp | simp
      · dsimp [b,sift]; split_ifs <;> norm_num
    obtain ⟨A,ca⟩ := center g m
    have d := additive_deviation x1 h1 nn.1 sp sr (by linarith) (Finset.mem_filter.mp hn).2 g bound ca
    dsimp [amp,smoothingLoss]; linarith
  have sum (g : ℕ → ℝ) : (∑ n ∈ G,amp g n^2)≤2*X*Eint g := by
    have ints := log_window_gap_integrable (dyadicNaturals X) (fun n => (g n:ℂ)) sp rp
    apply (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset ..).trans subset) (fun _ _ _ => sq_nonneg _)).trans
    exact sample_log_means h1 hX (logGap X g s R) ints.1 ints.2
  have hit (n : ℕ) (hn : n∈G) : δ^2≤16200*(amp a n^2+amp b n^2) := by
    have en := (Finset.mem_filter.mp hn).1
    have low := (mem_dyadic X xp.le n).mp (subset en)
    have cmp := unsift_deviation X h n h1 hX low.1 B f fb
    have bad := (Finset.mem_filter.mp en).2
    change δ+20000*Real.log (Real.log h)/Real.log h < |deviation f X h n| at bad
    have da := small a (by simp) n hn
    have db := small b (by simp) n hn
    change _≤|deviation a X h n|+|deviation b X h n|+_+_ at cmp
    have d : δ≤90*(amp a n+amp b n) := by linarith
    nlinarith only [pow_le_pow_left₀ dp.le d 2,sq_nonneg (amp a n-amp b n)]
  have total := Finset.sum_le_sum hit
  rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,Finset.sum_add_distrib] at total
  have goodN : (G.card:ℝ)≤32400*X/δ^2*(Eint a+Eint b) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos dp)]; nlinarith only [total,sum a,sum b]
  have ext : S.filter (fun n => ¬good n) ⊆ W.filter (fun n : ℕ => 2*X<(n+h)*Real.exp R) := by
    intro n m; obtain ⟨e,h⟩ := Finset.mem_filter.mp m; exact Finset.mem_filter.mpr ⟨subset e,lt_of_not_ge h⟩
  have bd := ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card ext)).trans (boundary_card h1 hx rp ru)
  have split : (G.card:ℝ)+((S.filter (fun n => ¬good n)).card:ℝ)=(S.card:ℝ) := by exact_mod_cast S.card_filter_add_card_filter_not (p := good)
  change (S.card:ℝ)≤10*X*R+1+32400*X/δ^2*(Eint a+Eint b)
  linarith only [split,bd,goodN]
end MR2016
