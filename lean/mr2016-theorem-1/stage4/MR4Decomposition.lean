import MR4Endpoints
import MR4Square

noncomputable section
set_option autoImplicit false
open Finset Set Complex MeasureTheory
namespace MR2016

def binIndex (H : ℝ) (p : ℕ) := ⌊H*Real.log p⌋₊
def binBase (H : ℝ) (v : ℕ) := Real.exp ((v:ℝ)/H)
def binSet (lo hi H : ℝ) := (intervalPrimes lo hi).image (binIndex H)
def binPrimes (lo hi H : ℝ) (v : ℕ) := (intervalPrimes lo hi).filter (fun p => binIndex H p=v)
def binPoly (lo hi H : ℝ) (f : ℕ → ℝ) (v : ℕ) := dirBlock (binPrimes lo hi H v) (fun p => (f p:ℂ))
def binProduct (X lo hi H : ℝ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (v : ℕ) (t : ℝ) :=
  binPoly lo hi H f v t*cofactorPoly (X/binBase H v) lo hi t B f

lemma bin_geometry (H : ℝ) (hH : 0<H) {p : ℕ} (pp : p.Prime) :
    binBase H (binIndex H p)≤(p:ℝ) ∧ (p:ℝ)<Real.exp (1/H)*binBase H (binIndex H p) := by
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  have lg := Real.log_nonneg (show 1≤(p:ℝ) by exact_mod_cast pp.pos)
  unfold binBase binIndex
  constructor
  · apply (Real.le_log_iff_exp_le pr).mp
    exact (div_le_iff₀ hH).mpr (by linarith only [Nat.floor_le (mul_nonneg hH.le lg),mul_comm H (Real.log p)])
  · rw [←Real.exp_add]; apply (Real.log_lt_iff_lt_exp pr).mp
    rw [←add_div,lt_div_iff₀ hH]; linarith only [Nat.lt_floor_add_one (H*Real.log p),mul_comm H (Real.log p)]

lemma bin_ratio {H : ℝ} (h : 2≤H) : Real.exp (1/H)≤2 ∧ Real.exp (1/H)-1≤2/H := by
  have hp : 0<H := by linarith
  have b : 1/H≤1/2 := one_div_le_one_div_of_le (by norm_num) h
  have e := Real.add_one_le_exp (-(1/H)); rw [Real.exp_neg] at e
  have lhs := (le_div_iff₀ (Real.exp_pos (1/H))).mp (show -(1/H)+1≤1/Real.exp (1/H) by simpa only [one_div] using e)
  have small : Real.exp (1/H)≤2 := by nlinarith only [lhs,mul_le_mul_of_nonneg_right b (Real.exp_pos (1/H)).le]
  refine ⟨small,?_⟩
  have v := mul_le_mul_of_nonneg_right small (by positivity : 0≤1/H)
  nlinarith only [lhs,v,show (2:ℝ)*(1/H)=2/H by ring]

lemma bin_sum (X lo hi H t : ℝ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ) :
    (∑ v ∈ binSet lo hi H, binProduct X lo hi H B f v t)=
      ∑ p ∈ intervalPrimes lo hi, ((f p:ℂ)/(p:ℂ)^(1+(t:ℂ)*I))*
        cofactorPoly (X/binBase H (binIndex H p)) lo hi t B f := by
  let P := intervalPrimes lo hi
  let w := fun p : ℕ => ((f p:ℂ)/(p:ℂ)^(1+(t:ℂ)*I))*cofactorPoly (X/binBase H (binIndex H p)) lo hi t B f
  apply Eq.trans _ (Finset.sum_fiberwise_of_maps_to (s := P) (t := binSet lo hi H)
    (f := w) (g := binIndex H) (fun p hp => Finset.mem_image_of_mem _ hp))
  apply Finset.sum_congr rfl; intro v _
  unfold binProduct binPoly dirBlock; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p h => ?_
  dsimp [w]; rw [(Finset.mem_filter.mp h).2]

lemma decomposition_identity (X lo hi H t : ℝ) (xp : 0<X) (hhi : 0≤hi) (H2 : 2≤H)
    (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (hf : PositiveMultiplicative f)
    (outside : ∀ p ∈ intervalPrimes lo hi, ∀ r ∈ B, ¬(r.1≤(p:ℝ) ∧ (p:ℝ)≤r.2)) :
    mainPoly X t ((lo,hi)::B) f =
      (∑ v ∈ binSet lo hi H, binProduct X lo hi H B f v t) +
      edgePoly X lo hi (Real.exp (1/H)) B f (fun p => binBase H (binIndex H p)) t +
      dirBlock (dyadicNaturals X) (repeatedCoeff lo hi B f) t := by
  let R := Real.exp (1/H)
  let Y := fun p => binBase H (binIndex H p)
  let S := natWindow X (2*X*R)
  have Hpos : 0<H := by linarith
  have r1 : 1≤R := Real.one_le_exp (by positivity)
  have rp := Real.exp_pos (1/H)
  have kernel (Z : ℕ → ℝ) (hZ : ∀ p ∈ intervalPrimes lo hi, 0<Z p ∧ Z p≤(p:ℝ) ∧ (p:ℝ)≤R*Z p) :=
    rect_group X lo hi t B f Z S hhi (fun p hp m hm => (mem_natWindow (by positivity)).mpr
      (rectangle_support X lo hi R xp hhi Z hZ p hp m hm))
  have trueK := kernel (fun p => (p:ℝ)) (fun p hp => by
    have pp : 0<(p:ℝ) := Nat.cast_pos.mpr (((mem_intervalPrimes hhi).mp hp).1.pos)
    exact ⟨pp,le_rfl,le_mul_of_one_le_left pp.le r1⟩)
  have binK := kernel Y (fun p hp => by
    have g := bin_geometry H Hpos ((mem_intervalPrimes hhi).mp hp).1
    exact ⟨Real.exp_pos _,g.1,g.2.le⟩)
  rw [main_ramare_exact X lo hi t xp hhi B f hf outside,bin_sum,trueK,binK]; congr 1
  unfold edgePoly dirBlock; simp only [sub_div,Finset.sum_sub_distrib]; ring

/-- The error after factoring the main polynomial into fixed prime bins, with
both endpoint and repeated-prime terms estimated in mean square. -/
theorem main_bin_error : ∃ C : ℝ, 0<C ∧ ∀ X lo hi H T : ℝ, 2≤H → H≤X → 0<lo → 0≤hi → 0≤T →
    ∀ (B : List (ℝ × ℝ)) (f : ℕ → ℝ), PositiveMultiplicative f →
    (∀ p ∈ intervalPrimes lo hi, ∀ r ∈ B, ¬(r.1≤(p:ℝ) ∧ (p:ℝ)≤r.2)) →
    (∫ t in (-T)..T, ‖mainPoly X t ((lo,hi)::B) f - ∑ v ∈ binSet lo hi H, binProduct X lo hi H B f v t‖^2) ≤
      C*(1+T/X)*(1/H+1/lo) := by
  obtain ⟨A,ap,edge⟩ := ramare_endpoint_mean
  obtain ⟨D,dp,rep⟩ := ramare_repeat_mean
  refine ⟨6*A+2*D,by positivity,?_⟩
  intro X lo hi H T H2 hx lop hip tp B f hf outside
  have Hpos : 0<H := by linarith
  have xp : 0<X := Hpos.trans_le hx
  let Y := fun p => binBase H (binIndex H p)
  let R := Real.exp (1/H)
  let E := edgePoly X lo hi R B f Y
  let G := dirBlock (dyadicNaturals X) (repeatedCoeff lo hi B f)
  have r1 : 1≤R := Real.one_le_exp (by positivity)
  have rp : 0<R := Real.exp_pos _
  have ec : Continuous E := dirBlock_continuous _ _ (fun n h => Nat.cast_pos.mp (xp.trans_le ((mem_natWindow (by positivity : 0≤2*X*R)).mp h).1))
  have gc : Continuous G := dirBlock_continuous _ _ (fun n h => Nat.cast_pos.mp (xp.trans_le ((mem_dyadic X xp.le n).mp h).1))
  have id (t : ℝ) : mainPoly X t ((lo,hi)::B) f - ∑ v ∈ binSet lo hi H, binProduct X lo hi H B f v t = E t+G t := by
    rw [decomposition_identity X lo hi H t xp hip H2 B f hf outside]; dsimp only [E,G,R,Y]; abel
  simp_rw [id]
  have ori : -T≤T := by linarith
  have eI := (ec.norm.pow 2).intervalIntegrable (μ := volume) (-T) T
  have gI := (gc.norm.pow 2).intervalIntegrable (μ := volume) (-T) T
  have h := intervalIntegral.integral_mono_on ori (((ec.add gc).norm.pow 2).intervalIntegrable (μ := volume) _ _)
    ((eI.add gI).const_mul 2) (fun t _ => (sq_le_sq' (by linarith [norm_nonneg (E t+G t),norm_nonneg (E t),norm_nonneg (G t)]) (norm_add_le (E t) (G t))).trans
      (by nlinarith [sq_nonneg (‖E t‖-‖G t‖)] : (‖E t‖+‖G t‖)^2≤2*(‖E t‖^2+‖G t‖^2)))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add eI gI] at h
  apply h.trans
  have ed := edge X lo hi R T xp hip r1 (bin_ratio H2).1 tp B f Y hf (fun p hp => by
    have b := bin_geometry H Hpos ((mem_intervalPrimes hip).mp hp).1
    exact ⟨Real.exp_pos _,b.1,b.2.le⟩)
  have re := rep X lo hi T xp lop hip tp B f hf
  have er : R-1+1/X≤3/H := (add_le_add (bin_ratio H2).2 (one_div_le_one_div_of_le Hpos hx)).trans_eq (by ring)
  let F := 1+T/X
  have fp : 0≤F := by dsimp [F]; positivity
  apply (mul_le_mul_of_nonneg_left (add_le_add (ed.trans (mul_le_mul_of_nonneg_left er (by positivity))) re) (by norm_num : (0:ℝ)≤2)).trans
  change 2*(A*F*(3/H)+D*F/lo)≤(6*A+2*D)*F*(1/H+1/lo)
  ring_nf
  nlinarith only [show 0≤A*F*lo⁻¹ by positivity,show 0≤D*F*H⁻¹ by positivity]
end MR2016
