import MR4Parameters
import MR4Partition
import MR4Auxiliary
import MR4RoughMean

noncomputable section
set_option autoImplicit false
open Set Filter Finset MeasureTheory Complex
namespace MR2016

def paperGood (η : ℝ) (P Q : ℕ → ℝ) (f : ℕ → ℝ) (j : ℕ) :=
  regularSet η j (P j) (Q j) (paperScale η P Q j) f

section
variable {X η : ℝ} {P Q : ℕ → ℝ} {J : ℕ} (s : SectionTwo X η P Q J)
include s

lemma SectionTwo.outside (p4 : 4≤Real.log (P 1)) (ep : 0<η) (eu : η<1/6) {j : ℕ} (jl : 1≤j) (ju : j≤J) :
    ∀ p ∈ intervalPrimes (P j) (Q j), ∀ r ∈ otherBlocks (paperBlocks J P Q) (P j,Q j), ¬(r.1≤(p:ℝ) ∧ (p:ℝ)≤r.2) := by
  intro p hp r hr inside
  have info := List.mem_filter.mp hr
  obtain ⟨i,il,iu,rfl⟩ := mem_paperBlocks.mp info.1
  have ne : i≠j := fun eq => (of_decide_eq_true info.2) (by rw [eq])
  have pq := s.pq jl ju
  have pp := (mem_intervalPrimes (pq.1.trans_le pq.2).le).mp hp
  have sorted {u v : ℕ} (ul : 1≤u) (uv : u<v) (vu : v≤J) : Q u<P v := by
    have l := (s.nextScale p4 ep eu (by omega : 2≤v) vu).1
    have mid := s.pq (j := v-1) (by omega) (by omega)
    have hi := (Real.log_lt_log_iff (mid.1.trans_le mid.2) (s.pq (by omega) vu).1).mp (by linarith : Real.log (Q (v-1)) < Real.log (P v))
    exact (s.increasingQ ⟨ul,by omega⟩ ⟨by omega,by omega⟩ (by omega : u≤v-1)).trans_lt hi
  rcases lt_or_gt_of_ne ne with l|l
  · exact (sorted il l ju).not_ge (pp.2.1.trans inside.2)
  · exact (sorted jl l iu).not_ge (inside.1.trans pp.2.2)

lemma SectionTwo.scaleX (L1 : 1≤Real.log X) (xp : 0<X) (p4 : 4≤Real.log (P 1)) (ep : 0<η) (eu : η<1/6) {j : ℕ} (jl : 1≤j) (ju : j≤J) :
    paperScale η P Q j ≤ X := by
  have l := (s.scales L1 p4 ep eu jl ju).1
  apply l.trans ((Real.le_log_iff_exp_le xp).mp ?_)
  exact (Real.sqrt_le_iff).mpr ⟨by linarith,by nlinarith [sq_nonneg (Real.log X-1)]⟩

end

theorem paper_regular_mean {η : ℝ} (ep : 0<η) (eu : η<1/6) : ∃ C : ℝ, 0<C ∧
    ∀ (X T : ℝ) (P Q : ℕ → ℝ) (J : ℕ) (_s : SectionTwo X η P Q J), 0<X → 1≤Real.log X → 0≤T →
    4≤Real.log (P 1) → 2≤firstScale η (P 1) (Q 1) →
    ∀ (f : ℕ → ℝ), PositiveMultiplicative f → ∀ j : ℕ, 1≤j → j≤J →
    ∀ U : Set ℝ, MeasurableSet U → U⊆Set.Ioc (-T) T → U⊆frequencyClass (paperGood η P Q f) J j →
    (∫ t in U, ‖mainPoly X t (paperBlocks J P Q) f‖^2) ≤
      C*(1+T*Q 1/X)/firstScale η (P 1) (Q 1)*(1/(j:ℝ)^2) := by
  obtain ⟨A,ap,first⟩ := first_main_mean η ep eu
  obtain ⟨D,dp,regular⟩ := regular_main_mean
  refine ⟨A+3*D,by positivity,?_⟩
  intro X T P Q J s xp L1 tp p4 two f hf j jl ju U mu sub inClass
  let H := firstScale η (P 1) (Q 1)
  let B := paperBlocks J P Q
  let R := otherBlocks B (P j,Q j)
  have hpos : 0<H := by change 2≤H at two; linarith
  have pq1 := s.pq le_rfl s.nonempty
  have q1 := (s.endpoints 1 le_rfl (by have := s.nonempty; omega)).1.trans pq1.2
  have q4 := p4.trans (Real.log_le_log pq1.1 pq1.2)
  have q1n := zero_le_one.trans q1
  have tj : 0≤T*Q 1/X := by positivity
  have nz : j≠0 := by omega
  have subr := s.outside p4 ep eu jl ju
  change (∫ t in U, ‖mainPoly X t B f‖^2) ≤ _
  simp_rw [reindex_main X _ B (P j,Q j) (mem_paperBlocks.mpr ⟨j,jl,ju,rfl⟩) f]
  by_cases one : j=1
  · subst j
    have sm (t : ℝ) (ht : t∈U) := inClass ht
    have b := first X T (P 1) (Q 1) (s.endpoints 1 le_rfl (by omega)).1 pq1.2 (by linarith) tp two
      (by simpa only [paperScale,firstScale,Nat.cast_one,one_pow,one_mul] using s.scaleX L1 xp p4 ep eu le_rfl ju) R f hf subr U mu sub (fun t ht => by simpa [frequencyClass,paperGood,paperScale,firstScale,regularSet] using sm t ht)
    simp only [Nat.cast_one,one_pow,div_one,mul_one]
    change _ ≤ A*(1+T*Q 1/X)/H at b
    exact b.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : A≤A+3*D) (by linarith)) hpos.le)
  · have j2 : 2≤j := by omega
    have jl' : 1≤j-1 := by omega
    have ju' : j-1≤J := by omega
    have pq := s.pq jl ju
    have pq' := s.pq jl' ju'
    have p4' := s.logp jl' ju' p4
    have qprev : P 1≤Q (j-1) := (s.increasingP ⟨le_rfl,by omega⟩ ⟨jl',by omega⟩ jl').trans pq'.2
    have sep := s.nextScale p4 ep eu j2 ju
    have Hbase := (s.scales L1 p4 ep eu jl ju).2
    have j1r : 1≤(j:ℝ) := by exact_mod_cast jl
    have jpr : 0<(j:ℝ) := by linarith
    have jr : 0<((j-1:ℕ):ℝ) := by exact_mod_cast jl'
    have dpos : 0<Real.log (Q 1) := by linarith
    have ls : Real.log H≤Real.log (Q (j-1))/6 := by
      dsimp [H,firstScale]; rw [Real.log_div (Real.rpow_pos_of_pos pq1.1 _).ne' (Real.rpow_pos_of_pos dpos _).ne',Real.log_rpow pq1.1,Real.log_rpow dpos]
      nlinarith only [Real.log_le_log pq1.1 qprev,Real.log_nonneg (by linarith : 1≤Real.log (Q 1)),mul_nonneg ep.le (by linarith : 0≤Real.log (P 1))]
    have scaleLog : Real.log (paperScale η P Q j)≤2*Real.log j+Real.log (Q (j-1))/6 := by
      rw [paperScale,Real.log_mul (pow_pos jpr _).ne' hpos.ne',Real.log_pow]; push_cast; linarith
    have hprev : H≤paperScale η P Q (j-1) := by
      have m : (1:ℝ)≤((j-1:ℕ):ℝ) := by exact_mod_cast jl'
      exact le_mul_of_one_le_left hpos.le (by nlinarith)
    have hle : paperScale η P Q (j-1)≤paperScale η P Q j := by
      apply mul_le_mul_of_nonneg_right _ hpos.le; exact pow_le_pow_left₀ jr.le (by exact_mod_cast Nat.sub_le j 1) 2
    have upper := s.upperGap j j2 (by omega)
    rw [div_le_iff₀ (by linarith : 0<Real.log (P (j-1))-1)] at upper
    have cls (t : ℝ) (ht : t∈U) : t∈paperGood η P Q f j ∧ t∉paperGood η P Q f (j-1) := by simpa [frequencyClass,nz,one] using inClass ht
    have b := regular X T η j (paperScale η P Q (j-1)) (paperScale η P Q j) (P (j-1)) (Q (j-1)) (P j) (Q j)
      tp ep eu (by exact_mod_cast j2) (two.trans hprev) hle (s.scaleX L1 xp p4 ep eu jl ju) pq'.1 pq'.2 pq.1 pq.2
      (by linarith) (by linarith [sep.1]) upper (s.lowerGap j j2 (by omega)) scaleLog R f hf subr U mu sub
      (fun t ht => (cls t ht).1) (fun t ht => by simpa only [Nat.cast_sub jl,Nat.cast_one] using not_regular (cls t ht).2)
    let W := 1/((j:ℝ)^2*H)
    have Wp : 0≤W := by dsimp [W]; positivity
    have b2 : 1/P j≤W := one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos jpr) hpos) ((mul_le_mul_of_nonneg_left Hbase (sq_nonneg _)).trans sep.2.2)
    have b3 : 1/((j:ℝ)^2*Q (j-1))≤W := one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos jpr) hpos) (mul_le_mul_of_nonneg_left (Hbase.trans qprev) (sq_nonneg _))
    have par : 1/paperScale η P Q j+1/P j+1/((j:ℝ)^2*Q (j-1))≤3*W := by change W+_+_≤_; linarith
    have fac : 1+T/X≤1+T*Q 1/X := by gcongr; exact le_mul_of_one_le_right tp q1
    apply b.trans
    have pp := pq.1
    have qp := pq'.1.trans_le pq'.2
    have hs := hpos.trans_le (hprev.trans hle)
    apply (mul_le_mul (mul_le_mul_of_nonneg_left fac dp.le) par (by positivity) (by positivity)).trans
    change D*(1+T*Q 1/X)*(3*W)≤(A+3*D)*(1+T*Q 1/X)/H*(1/(j:ℝ)^2)
    have id : (A+3*D)*(1+T*Q 1/X)/H*(1/(j:ℝ)^2)=(A+3*D)*(1+T*Q 1/X)*W := by dsimp [W]; ring
    rw [id]; nlinarith only [mul_nonneg (mul_nonneg ap.le (by linarith : 0≤1+T*Q 1/X)) Wp]
end MR2016
