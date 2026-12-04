import MR5RelativeEnergy
import MR5Compact

noncomputable section
set_option autoImplicit false
open Set Finset MeasureTheory Filter
namespace MR2016

def mainError (X p q : ℝ) :=
  (Real.log q)^((1:ℝ)/3)/p^((4:ℝ)/25)+(Real.log X)^(-(1/50):ℝ)

/-- Proposition 1 on the polynomial belonging to the actual sifted window,
with all three frequency ranges integrated. -/
theorem relative_main_energy : ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ (P Q : ℕ → ℝ) (J : ℕ),
    SectionTwo X (1/150) P Q J → ∀ f : ℕ → ℝ, PositiveMultiplicative f →
    ∀ r R : ℝ, 0<r → r≤R → R≤1 → Q 1≤X*r → (Real.log X)^((1:ℝ)/15)≤1/r →
      let B := paperBlocks J P Q
      let g := fun n => (sift B f n:ℂ)
      (∫ x : ℝ, ‖logWindow (dyadicNaturals X) g r x-logWindow (dyadicNaturals X) g R x‖^2) ≤
        36*((Real.log X)^((1:ℝ)/15))^3*R^2+C*mainError X (P 1) (Q 1) := by
  obtain ⟨C,cp,E⟩ := parseval_frequency_budget (η := (1/150:ℝ)) (by norm_num) (by norm_num)
  refine ⟨192*C,by positivity,?_⟩
  filter_upwards [E,eventually_ge_atTop (2:ℝ)] with X H X2
  intro P Q J sec f hf r R rp rr R1 hq height B a
  have xp : 0<X := by linarith
  have pn (n : ℕ) (m : n∈dyadicNaturals X) : 0<n := Nat.cast_pos.mp (xp.trans_le ((mem_dyadic X xp.le n).mp m).1)
  have pos := sec.pq le_rfl sec.nonempty
  have q1 := (sec.endpoints 1 le_rfl (by have := sec.nonempty; omega)).1.trans pos.2
  have L := Real.log_pos (by linarith : 1<X)
  have g := sift B f
  have eq : X/(X*r)=1/r := by field_simp
  have budget := H P Q J sec f hf (X*r) hq
  dsimp only at budget
  rw [eq] at budget
  have Epos : 0≤ mainError X (P 1) (Q 1) := by
    have := Real.log_nonneg q1; have := pos.1
    dsimp [mainError]; positivity
  let g0 := fun n : ℕ => if n=0 then 0 else sift B f n
  have gb (n : ℕ) : |g0 n|≤1 := by
    by_cases nz : n=0
    · simp [g0,nz]
    · dsimp [g0,sift]; split_ifs <;> first | exact hf.2.2 n (Nat.pos_of_ne_zero nz) | simp_all
  have bd (t : ℝ) : ‖dirBlock (dyadicNaturals X) (fun n => (sift B f n:ℂ)) t‖≤3 := by
    have same : dirBlock (dyadicNaturals X) (fun n => (sift B f n:ℂ)) t=dyadicF X t g0 := by
      apply Finset.sum_congr rfl; intro n m; simp [g0,(pn n m).ne']
    rw [same]; exact dyadicF_trivial X t (by linarith) g0 gb
  have work := relative_energy (dyadicNaturals X) (sift B f) pn rp rr R1
    (Real.rpow_nonneg L.le ((1:ℝ)/15)) height (mul_nonneg cp.le Epos) bd (fun T ut => by
      have b := budget height T ut
      norm_num only [show (1/6:ℝ)-1/150=4/25 by norm_num] at b
      exact b)
  change _≤36*((Real.log X)^((1:ℝ)/15))^3*R^2+(192*C)*mainError X (P 1) (Q 1)
  exact work.trans_eq (by ring)
end MR2016
