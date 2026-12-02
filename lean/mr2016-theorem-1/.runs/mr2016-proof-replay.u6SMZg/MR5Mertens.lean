import MR5Partial

noncomputable section
set_option autoImplicit false
open Finset Set Filter
namespace MR2016
theorem mertens_window_precise : ∃ C : ℝ, 0≤C ∧ ∀ᶠ L : ℝ in atTop, ∀ l h : ℝ,
    L^((49:ℝ)/64)≤l → l≤h → h≤L → Real.log (h/l)-C/l ≤ ∑ p ∈ primes (cutoff L) l h, (p:ℝ)⁻¹ := by
  obtain ⟨K,kn,H⟩ := prime_log_block_mass
  refine ⟨2*K,by linarith,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with L hK L1
  intro l h low lh up
  let a := L^((49:ℝ)/64)
  have l1 : 1≤l := (Real.one_le_rpow L1 (by norm_num : (0:ℝ)≤49/64)).trans low
  have lp := zero_lt_one.trans_le l1
  have eq (t : ℝ) (lt : l≤t) : primeLogMass (cutoff L) a t =
      primeLogMass (cutoff L) a l+primeLogMass (cutoff L) l t := by
    have discr : Disjoint (primes (cutoff L) a l) (primes (cutoff L) l t) := Finset.disjoint_left.mpr
      fun p h1 h2 => (Finset.mem_filter.mp h2).2.2.1.not_ge (Finset.mem_filter.mp h1).2.2.2
    have union : primes (cutoff L) a l ∪ primes (cutoff L) l t=primes (cutoff L) a t := by
      ext p; simp only [Finset.mem_union,primes,Finset.mem_filter]; constructor
      · rintro (⟨n,pr,z,k⟩|⟨n,pr,z,k⟩); exact ⟨n,pr,z,k.trans lt⟩; exact ⟨n,pr,low.trans_lt z,k⟩
      · rintro ⟨n,pr,z,k⟩; by_cases v : Real.log p≤l
        · exact Or.inl ⟨n,pr,z,v⟩
        · exact Or.inr ⟨n,pr,lt_of_not_ge v,k⟩
    rw [primeLogMass,←union,Finset.sum_union discr]; rfl
  apply reciprocal_sharp_from_prefix (cutoff L) l h (2*K) lp lh (by positivity) (fun t ht => by
    have u := (abs_le.mp (hK t ⟨low.trans ht.1,ht.2.trans up⟩)).1
    have v := (abs_le.mp (hK l ⟨low,lh.trans up⟩)).2
    rw [←show a=L^((49:ℝ)/64) from rfl,eq t ht.1] at u
    dsimp only [a] at *; linarith)
def primeRecip (l h : ℝ) := ∑ p ∈ primes (cutoff h) l h, (p:ℝ)⁻¹

lemma primes_stable (l h : ℝ) {N : ℕ} (hn : cutoff h≤N) :
    primes N l h=primes (cutoff h) l h := by
  ext p
  simp only [primes,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨_,pr,lo,hi⟩
    have u := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr pr.pos)).mp hi
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor u),pr,lo,hi⟩
  · rintro ⟨m,rest⟩; exact ⟨m.trans_le hn,rest⟩

lemma primeRecip_add {l m h : ℝ} (lm : l≤ m) (mh : m≤h) :
    primeRecip l h=primeRecip l m+primeRecip m h := by
  let N := cutoff h
  have ne : Disjoint (primes N l m) (primes N m h) := Finset.disjoint_left.mpr fun p hx hy =>
    (Finset.mem_filter.mp hy).2.2.1.not_ge (Finset.mem_filter.mp hx).2.2.2
  have eq : primes N l h=primes N l m∪primes N m h := by
    ext p; simp only [primes,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ⟨n,pr,lo,hi⟩; by_cases b : Real.log p≤ m
      · exact .inl ⟨n,pr,lo,b⟩
      · exact .inr ⟨n,pr,lt_of_not_ge b,hi⟩
    · rintro (⟨n,pr,lo,k⟩|⟨n,pr,k,hi⟩); exact ⟨n,pr,lo,k.trans mh⟩; exact ⟨n,pr,lm.trans_lt k,hi⟩
  change (∑ p ∈ primes N l h,_) = _
  rw [eq,Finset.sum_union ne, primes_stable l m (show cutoff m≤N from Nat.succ_le_succ (Nat.floor_le_floor (Real.exp_le_exp.mpr mh)))]
  rfl

/-- Uniform sharp Mertens lower bound for every log-prime interval, with
an error depending only on its lower endpoint. -/
theorem mertens_all_intervals : ∃ C : ℝ, 0≤C ∧ ∀ᶠ l : ℝ in atTop, ∀ h : ℝ, l≤h →
    Real.log (h/l)-C/l ≤ primeRecip l h := by
  obtain ⟨K,kn,H⟩ := mertens_window_precise
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp H
  have ev := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<15/64)).eventually_ge_atTop 2
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp ev
  let N := max 1 (max L₀ Z)
  have one : 1≤N := le_max_left ..
  have localBound {l h : ℝ} (large : N≤l) (lh : l≤h) (short : h≤2*l) :
      Real.log (h/l)-K/l≤primeRecip l h := by
    have pos := zero_lt_one.trans_le ((one.trans large).trans lh)
    have hr := hZ h ((((le_max_right L₀ Z).trans (le_max_right 1 _)).trans large).trans lh)
    have id : h^((49:ℝ)/64)*h^((15:ℝ)/64)=h := by rw [←Real.rpow_add pos]; norm_num
    have sm := mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg pos.le ((49:ℝ)/64))
    rw [id] at sm
    exact h₀ h ((((le_max_left L₀ Z).trans (le_max_right 1 _)).trans large).trans lh) l h (by linarith) lh le_rfl
  refine ⟨2*K,by linarith,eventually_atTop.mpr ⟨N,?_⟩⟩
  intro l large h lh
  have inductionStep (k : ℕ) : ∀ a : ℝ, N≤a → a≤h → h≤(2:ℝ)^k*a →
      Real.log (h/a)-2*K/a≤primeRecip a h := by
    induction k with
    | zero =>
      intro a al ah ub
      have ap := zero_lt_one.trans_le (one.trans al)
      apply le_trans _ (localBound al ah (by simpa only [pow_zero,one_mul] using ub.trans (by simp; linarith : (2:ℝ)^0*a≤2*a)))
      rw [mul_div_assoc]; linarith [div_nonneg kn ap.le]
    | succ k ih =>
      intro a al ah ub
      have ap := zero_lt_one.trans_le (one.trans al)
      by_cases sh : h≤2*a
      · apply le_trans _ (localBound al ah sh); rw [mul_div_assoc]; linarith [div_nonneg kn ap.le]
      have le : 2*a≤h := le_of_not_ge sh
      have ah' : a≤2*a := by linarith
      have c1 := localBound al ah' le_rfl
      have c2 := ih (2*a) (al.trans ah') le (by rw [pow_succ] at ub; linarith only [ub,show (2:ℝ)^k*2*a=2^k*(2*a) by ring])
      rw [primeRecip_add ah' le]
      have hp := ap.trans_le ah
      have p2 : 0<2*a := by positivity
      rw [Real.log_div hp.ne' ap.ne']
      rw [Real.log_div p2.ne' ap.ne'] at c1
      rw [Real.log_div hp.ne' p2.ne'] at c2
      rw [show 2*K/(2*a)=K/a by ring] at c2
      rw [mul_div_assoc]; linarith only [c1,c2]
  have ap := zero_lt_one.trans_le (one.trans large)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (h/l) (by norm_num : (1:ℝ)<2)
  exact inductionStep k l large lh ((div_le_iff₀ ap).mp hk.le)
end MR2016
