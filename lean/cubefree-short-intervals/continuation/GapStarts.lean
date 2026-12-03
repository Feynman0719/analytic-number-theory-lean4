import Shell
namespace Cubefree

private noncomputable def nth (S : Finset ℕ) (i : ℕ) :=
  if h : i<S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0

private theorem nth_mem {S : Finset ℕ} {i : ℕ} (h : i<S.card) : nth S i∈S := by
  simp [nth,h]

private theorem nth_lt {S : Finset ℕ} {i j : ℕ} (h : i<j) (hj : j<S.card) : nth S i<nth S j := by
  simp only [nth,dite_eq_left hj,dite_eq_left (h.trans hj)]
  exact (S.orderEmbOfFin rfl).strictMono h

noncomputable def evenRank (S : Finset ℕ) (i : ℕ) := nth S (2*i)
noncomputable def stride (S : Finset ℕ) (i : ℕ) := evenRank S (i+1)-evenRank S i
noncomputable def gapIndices (S : Finset ℕ) (a : ℕ) := (Finset.range ((S.card-1)/2)).filter fun i => stride S i=a
noncomputable def starts (S : Finset ℕ) (a : ℕ) := (gapIndices S a).image (evenRank S)

private theorem valid_next {S : Finset ℕ} {a i : ℕ} (hi : i∈gapIndices S a) : 2*(i+1)<S.card := by
  have H := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  omega

private theorem step_at {S : Finset ℕ} {a i : ℕ} (hi : i∈gapIndices S a) :
    evenRank S i + a = evenRank S (i+1) := by
  have H := nth_lt (S:=S) (show 2*i<2*(i+1) by omega) (valid_next hi)
  have G := (Finset.mem_filter.mp hi).2
  change evenRank S i < evenRank S (i+1) at H
  change evenRank S (i+1)-evenRank S i=a at G
  omega

theorem starts_card (S : Finset ℕ) (a : ℕ) : (starts S a).card=(gapIndices S a).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((nth_lt (S:=S) (show 2*i<2*j by omega) (by have := valid_next hj; omega)).ne he)
  · exact h
  · exact False.elim ((nth_lt (S:=S) (show 2*j<2*i by omega) (by have := valid_next hi; omega)).ne he.symm)

theorem starts_ends {S : Finset ℕ} {a u : ℕ} (hu : u∈starts S a) : u∈S ∧ u+a∈S := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  have H := valid_next hi
  rw [step_at hi]
  exact ⟨nth_mem (by omega),nth_mem H⟩

theorem starts_disjoint {S : Finset ℕ} {a u v : ℕ} (hu : u∈starts S a) (hv : v∈starts S a)
    (hlt : u<v) : u+a≤v := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
  rw [step_at hi]
  have H := valid_next hi
  have J := valid_next hj
  by_cases h : i<j
  · rcases (show i+1≤j by omega).eq_or_lt with eq|lt
    · rw [eq]
    · exact (nth_lt (S:=S) (show 2*(i+1)<2*j by omega) (by omega)).le
  rcases (Nat.le_of_not_gt h).eq_or_lt with eq|lt
  · exact False.elim ((ne_of_lt hlt) (congrArg (evenRank S) eq.symm))
  · exact False.elim ((nth_lt (S:=S) (show 2*j<2*i by omega) (by omega)).not_gt hlt)

theorem shell_weighted (x h M B : ℝ) (hM : 0≤M) (hB : 0<B) :
    let S := shell x h M
    let G := (Finset.range ((S.card-1)/2)).image (stride S)
    (S.card:ℝ) ≤ 2+2*(26/25*M-M)/B+
      2*∑ a ∈ G.filter (fun a : ℕ => (a:ℝ)<B), (1-(a:ℝ)/B)*((starts S a).card:ℝ) := by
  dsimp only
  let S := shell x h M
  let n := (S.card-1)/2
  by_cases hz : S.card=0
  · change ((S.card:ℕ):ℝ)≤2+2*(26/25*M-M)/B+2*∑ a ∈ ((Finset.range ((S.card-1)/2)).image _).filter _, _
    rw [hz]
    simp
    linarith [div_nonneg (show 0≤2*(26/25*M-M) by linarith) hB.le]
  have hn : 2*n<S.card := by dsimp [n]; omega
  have hc : S.card≤2+2*n := by dsimp [n]; omega
  have C : (S.card:ℝ)≤2+2*(n:ℝ) := by exact_mod_cast hc
  have w := weighted_gap_count (evenRank S) n hB (fun i hi =>
    (nth_lt (S:=S) (show 2*i<2*(i+1) by omega) (by omega)).le)
  have lo := (mem_shell.mp (nth_mem (S:=S) (i:=2*0) (by omega))).1
  have hi := (mem_shell.mp (nth_mem (S:=S) hn)).2.1
  change M < (evenRank S 0:ℝ) at lo
  change (evenRank S n:ℝ) ≤ 26/25*M at hi
  have hw := div_le_div_of_nonneg_right (show (evenRank S n:ℝ)-evenRank S 0≤26/25*M-M by linarith) hB.le
  simp_rw [starts_card]
  dsimp only at w
  rw [show 2*(26/25*M-M)/B=2*((26/25*M-M)/B) by ring]
  let U : ℝ := ∑ a ∈ ((Finset.range n).image (stride S)).filter (fun a : ℕ => (a:ℝ)<B),
    (1-(a:ℝ)/B)*((gapIndices S a).card:ℝ)
  change (S.card:ℝ)≤2+2*((26/25*M-M)/B)+2*U
  change (n:ℝ)≤((evenRank S n:ℝ)-evenRank S 0)/B+U at w
  linarith only [C,w,hw]
end Cubefree

namespace Cubefree
theorem shell_equal_gap_bound {x h M : ℝ} {d : ℕ}
    (hx : 0<x) (hs : h≤3*x^(2/3:ℝ)) (hm : 8*h≤M) (hM : 8000≤M) (hd : 0<d) (hh : 0≤h) :
    let a := 2*(d:ℝ)
    let K := x*a^5
    let step := ((664/10000*M^7)/(x*a^3))^(1/3:ℝ)
    let span := 2*(26/25)^9*h*M^6/K
    let band := (M/3-2*(26/25)^2*h)*M^6/K
    ((starts (shell x h M) (2*d)).card:ℝ) ≤ (1+(26/25*M-M)/band)*(1+span/step) := by
  apply equal_gap_count _ hx hs hm hM hd _ _ _ _ hh
  · intro u hu
    obtain ⟨p,q⟩ := starts_ends hu
    refine ⟨(mem_shell.mp p).1.le,?_⟩
    exact_mod_cast (mem_shell.mp q).2.1
  · intro u hu
    obtain ⟨p,q⟩ := starts_ends hu
    exact ⟨(mem_shell.mp p).2.2.2,(mem_shell.mp q).2.2.2⟩
  · exact fun _ hu => (mem_shell.mp (starts_ends hu).1).2.2.1
  · exact fun _ hu _ hv => starts_disjoint hu hv
end Cubefree

namespace Cubefree
theorem shell_gap_support {x h M : ℝ} {a i : ℕ}
    (hx : 0<x) (hs : h≤3*x^(2/3:ℝ)) (hm : 4*h≤M) (hM : 1000≤M)
    (hi : i∈gapIndices (shell x h M) a) :
    Even a ∧ 0<a ∧ 16*(2*M-329/2500*h)*M^5 ≤ 15*(a:ℝ)^5*x := by
  let S := shell x h M
  let u := nth S (2*i)
  let v := nth S (2*i+1)
  let w := nth S (2*(i+1))
  have N : 2*(i+1)<S.card := valid_next hi
  have hu := mem_shell.mp (nth_mem (S:=S) (i:=2*i) (by omega))
  have hv := mem_shell.mp (nth_mem (S:=S) (i:=2*i+1) (by omega))
  have hw := mem_shell.mp (nth_mem (S:=S) N)
  change M<(u:ℝ) ∧ (u:ℝ)≤26/25*M ∧ Odd u ∧ Hit x h u at hu
  change M<(v:ℝ) ∧ (v:ℝ)≤26/25*M ∧ Odd v ∧ Hit x h v at hv
  change M<(w:ℝ) ∧ (w:ℝ)≤26/25*M ∧ Odd w ∧ Hit x h w at hw
  have huv : u<v := nth_lt (by omega) (by omega)
  have hvw : v<w := nth_lt (by omega) N
  have eu : u+a=w := step_at hi
  obtain ⟨k,ek⟩ := hu.2.2.1
  obtain ⟨l,el⟩ := hv.2.2.1
  obtain ⟨j,ej⟩ := hw.2.2.1
  let d := l-k
  let e := j-k
  have ev : v=u+2*d := by dsimp [d]; omega
  have ee : a=2*e := by dsimp [e]; omega
  have ew : w=u+2*e := by omega
  refine ⟨⟨e,by omega⟩,by omega,?_⟩
  have H := three_point_spacing (u:=u) (d:=d) (e:=e) hx hs hm hM hu.1.le
    (by dsimp [d]; omega) (by dsimp [d,e]; omega)
    (by exact_mod_cast (show ((u+2*e:ℕ):ℝ)≤26/25*M from ew ▸ hw.2.1))
    hu.2.2.2 (ev ▸ hv.2.2.2) (ew ▸ hw.2.2.2)
  rw [ee]
  push_cast
  exact H
end Cubefree
