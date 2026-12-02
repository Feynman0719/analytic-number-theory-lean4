import MR4First
import MR4RegularMain

noncomputable section
set_option autoImplicit false
open Set Filter Finset
namespace MR2016

/-- Finite part of the increasing interval sequence of §2, including the
first endpoint beyond the cutoff (needed when applying (2) at J+1). -/
structure SectionTwo (X η : ℝ) (P Q : ℕ → ℝ) (J : ℕ) : Prop where
  nonempty : 1 ≤ J
  endpoints : ∀ i, 1 ≤ i → i ≤ J+1 → 1 ≤ P i ∧ P i ≤ Q i
  increasingP : MonotoneOn P (Set.Icc 1 (J+1))
  increasingQ : MonotoneOn Q (Set.Icc 1 (J+1))
  last : Q J ≤ Real.exp (Real.sqrt (Real.log X))
  beyond : Real.exp (Real.sqrt (Real.log X)) < Q (J+1)
  upperGap : ∀ j, 2 ≤ j → j ≤ J+1 → Real.log (Real.log (Q j))/(Real.log (P (j-1))-1)≤η/(4*(j:ℝ)^2)
  lowerGap : ∀ j, 2 ≤ j → j ≤ J+1 → 8*Real.log (Q (j-1))+16*Real.log j≤η/(j:ℝ)^2*Real.log (P j)

def firstScale (η p q : ℝ) := p^((1:ℝ)/6-η)/(Real.log q)^((1:ℝ)/3)
def paperScale (η : ℝ) (P Q : ℕ → ℝ) (j : ℕ) := (j:ℝ)^2*firstScale η (P 1) (Q 1)

section
variable {X η : ℝ} {P Q : ℕ → ℝ} {J : ℕ} (s : SectionTwo X η P Q J)
include s

lemma SectionTwo.pq {j : ℕ} (jl : 1 ≤ j) (ju : j ≤ J) : 0 < P j ∧ P j ≤ Q j := by
  have a := s.endpoints j jl (by omega); exact ⟨zero_lt_one.trans_le a.1,a.2⟩

lemma SectionTwo.logp {j : ℕ} (jl : 1 ≤ j) (ju : j ≤ J) (p4 : 4 ≤ Real.log (P 1)) : 4 ≤ Real.log (P j) :=
  p4.trans (Real.log_le_log (s.pq le_rfl s.nonempty).1 (s.increasingP ⟨le_rfl,by have := s.nonempty; omega⟩ ⟨jl,by omega⟩ jl))

lemma SectionTwo.qmax {j : ℕ} (jl : 1 ≤ j) (ju : j ≤ J) : Real.log (Q j) ≤ Real.sqrt (Real.log X) := by
  have pq := s.pq jl ju
  exact (Real.log_le_iff_le_exp (pq.1.trans_le pq.2)).mpr ((s.increasingQ ⟨jl,by omega⟩ ⟨s.nonempty,by omega⟩ ju).trans s.last)

lemma SectionTwo.nextScale (p4 : 4 ≤ Real.log (P 1)) (ep : 0<η) (eu : η < 1/6) {j : ℕ} (jl : 2 ≤ j) (ju : j ≤ J) :
    Real.log (Q (j-1))+1 ≤ Real.log (P j) ∧ (j:ℝ)^2 ≤ Real.log (P j) ∧
    (j:ℝ)^2*P 1 ≤ P j := by
  have jl' : 1 ≤ j-1 := by omega
  have ju' : j-1 ≤ J := by omega
  have pq := s.pq jl' ju'
  have lp := s.logp jl' ju' p4
  have lq := lp.trans (Real.log_le_log pq.1 pq.2)
  have jp : (2:ℝ) ≤ j := by exact_mod_cast jl
  have jlog := Real.log_nonneg (by linarith : 1 ≤ (j:ℝ))
  have gain := s.lowerGap j jl (by omega)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (j:ℝ)^2)] at gain
  have lpos : 0 ≤ Real.log (P j) := by linarith [s.logp (by omega) ju p4]
  have j2 : 1 ≤ (j:ℝ)^2 := by nlinarith
  have gm : (8*Real.log (Q (j-1))+16*Real.log j) ≤ η*Real.log (P j) :=
    (le_mul_of_one_le_right (by positivity : 0 ≤ 8*Real.log (Q (j-1))+16*Real.log j) j2).trans gain
  have e1 : η ≤ 1 := by linarith
  have ed := mul_le_mul_of_nonneg_right e1 lpos
  have h1 : Real.log (P 1) ≤ Real.log (Q (j-1)) := Real.log_le_log (s.pq le_rfl s.nonempty).1 ((s.increasingP ⟨le_rfl,by omega⟩ ⟨jl',by omega⟩ jl').trans pq.2)
  refine ⟨by linarith,by nlinarith only [gain,ed,mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 8*Real.log (Q (j-1))+16*Real.log j) (sq_nonneg (j:ℝ))],?_⟩
  have p1 := (s.pq le_rfl s.nonempty).1
  have pj := (s.pq (by omega) ju).1
  have jp' : 0 < (j:ℝ) := by linarith
  apply (Real.log_le_log_iff (mul_pos (sq_pos_of_pos jp') p1) pj).mp
  rw [Real.log_mul (pow_pos jp' 2).ne' p1.ne',Real.log_pow]; push_cast; linarith

lemma SectionTwo.scales (L1 : 1 ≤ Real.log X) (p4 : 4 ≤ Real.log (P 1)) (ep : 0<η) (eu : η < 1/6)
    {j : ℕ} (jl : 1 ≤ j) (ju : j ≤ J) :
    paperScale η P Q j ≤ Real.exp (Real.sqrt (Real.log X)) ∧
    firstScale η (P 1) (Q 1) ≤ P 1 := by
  let w := Real.sqrt (Real.log X)
  let H := firstScale η (P 1) (Q 1)
  have p1 := (s.pq le_rfl s.nonempty).1
  have p := (s.endpoints 1 le_rfl (by have := s.nonempty; omega)).1
  have pq := (s.pq le_rfl s.nonempty).2
  have q4 := p4.trans (Real.log_le_log p1 pq)
  have qden := Real.one_le_rpow (by linarith : 1 ≤ Real.log (Q 1)) (by norm_num : (0:ℝ) ≤ 1/3)
  have Hup : H ≤ (P 1)^((1:ℝ)/6-η) := div_le_self (Real.rpow_nonneg p1.le _) qden
  have H1 := Hup.trans ((Real.rpow_le_rpow_of_exponent_le p (by linarith : (1:ℝ)/6-η ≤ 1)).trans_eq (Real.rpow_one _))
  have j2 : (j:ℝ)^2 ≤ w := by
    rcases eq_or_lt_of_le jl with rfl|h
    · norm_num; exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using L1)
    · exact (s.nextScale p4 ep eu h ju).2.1.trans ((Real.log_le_log (s.pq jl ju).1 (s.pq jl ju).2).trans (s.qmax jl ju))
  have base : H ≤ Real.exp (w/6) := Hup.trans (by
    rw [Real.rpow_def_of_pos p1]; apply Real.exp_le_exp.mpr
    have r := (Real.log_le_log p1 pq).trans (s.qmax le_rfl s.nonempty)
    nlinarith only [r,mul_nonneg (by linarith : 0 ≤ Real.log (P 1)) ep.le])
  have wexp : w ≤ Real.exp (w/2) := by
    have ww := Real.sqrt_nonneg (Real.log X)
    have b := Real.add_one_le_exp (w/4)
    have eq : Real.exp (w/2)=Real.exp (w/4)^2 := by rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [eq]; nlinarith only [pow_le_pow_left₀ (by dsimp [w]; positivity : 0 ≤ w/4+1) b 2,sq_nonneg (w-4)]
  refine ⟨(mul_le_mul (j2.trans wexp) base (by dsimp [H,firstScale]; positivity) (Real.exp_pos _).le).trans ?_,H1⟩
  rw [←Real.exp_add]; apply Real.exp_le_exp.mpr; dsimp [w]; linarith [Real.sqrt_nonneg (Real.log X)]

lemma SectionTwo.last_lower (p4 : 4 ≤ Real.log (P 1)) (ep : 0<η) (L1 : 1 ≤ Real.log X) :
    (8/η)*Real.log (Real.log X) ≤ Real.log (P J)-1 := by
  have j := s.nonempty
  have pp := s.logp j le_rfl p4
  have endp := s.endpoints (J+1) (by omega) le_rfl
  have qp : 0 < Q (J+1) := zero_lt_one.trans_le (endp.1.trans endp.2)
  have lq := (Real.lt_log_iff_exp_lt qp).mpr s.beyond
  have lp : 0 < Real.log X := by linarith
  have lb := Real.log_le_log (Real.sqrt_pos.mpr lp) lq.le
  rw [Real.log_sqrt lp.le] at lb
  have u := s.upperGap (J+1) (by omega) le_rfl
  rw [Nat.add_sub_cancel,div_le_iff₀ (by linarith : 0 < Real.log (P J)-1),div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 4*((J+1:ℕ):ℝ)^2)] at u
  have j2 : 4 ≤ ((J+1:ℕ):ℝ)^2 := by
    have k : (2:ℝ) ≤ ((J+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ j
    nlinarith
  have lg := Real.log_nonneg L1
  rw [div_mul_eq_mul_div,div_le_iff₀ ep]
  nlinarith only [u,mul_le_mul (by linarith only [lb] : Real.log (Real.log X)/2 ≤ Real.log (Real.log (Q (J+1)))) (by linarith only [j2] : (16:ℝ) ≤ 4*((J+1:ℕ):ℝ)^2) (by positivity) (by linarith only [lb,lg] : 0 ≤ Real.log (Real.log (Q (J+1))))]
end
end MR2016
