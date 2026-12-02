import MR4Restriction

noncomputable section
set_option autoImplicit false
open Finset Set MeasureTheory Complex
namespace MR2016

lemma finite_cover (I : Finset ℕ) (U : Set ℝ) (A : ℕ → Set ℝ) (g : ℝ → ℝ)
    (mU : MeasurableSet U) (mA : ∀ i ∈ I, MeasurableSet (A i)) (gi : IntegrableOn g U)
    (gn : ∀ t, 0≤ g t) (cover : ∀ t ∈ U, ∃ i ∈ I, t∈A i) :
    (∫ t in U, g t)≤∑ i ∈ I, ∫ t in U∩A i, g t := by
  classical
  have ii (i : ℕ) (hi : i∈I) : IntegrableOn ((A i).indicator g) U := gi.indicator (mA i hi)
  calc
    _ ≤ ∫ t in U, ∑ i ∈ I, (A i).indicator g t := by
      apply setIntegral_mono_on gi (integrable_finsetSum I ii) mU
      intro t ht; obtain ⟨i,hi,ha⟩ := cover t ht
      exact ((Set.indicator_of_mem ha g).symm.le).trans
        (Finset.single_le_sum (f := fun i => (A i).indicator g t) (fun j _ => Set.indicator_nonneg (fun t _ => gn t) _) hi)
    _ = _ := by
      rw [integral_finsetSum I ii]; refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_indicator (mA i hi),Measure.restrict_restrict (mA i hi),inter_comm]

lemma bin_log_range {lo hi H : ℝ} (lp : 0< lo) (hip : 0≤ hi) (H1 : 1≤ H) {v : ℕ} (hv : v∈binSet lo hi H) :
    Real.log lo-1≤(v:ℝ)/H ∧ (v:ℝ)/H≤ Real.log hi := by
  have hh : 0< H := by linarith
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
  have pp := (mem_intervalPrimes hip).mp hp
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pp.1.pos
  have g := bin_geometry H hh pp.1
  have l := (Real.log_lt_iff_lt_exp pr).mpr (show (p:ℝ)< Real.exp (1/H+(binIndex H p:ℝ)/H) by rw [Real.exp_add]; exact g.2)
  have u := (Real.le_log_iff_exp_le pr).mpr g.1
  exact ⟨by linarith [Real.log_le_log lp pp.2.1,(div_le_one hh).mpr H1],u.trans (Real.log_le_log pr pp.2.2)⟩

/-- The actual main polynomial on a regular frequency class with j≥2.
The two threshold conditions are the defining properties of T_j in (21).
All previous-prime cells and all current-prime bins have been summed. -/
theorem regular_main_mean : ∃ C : ℝ, 0< C ∧ ∀ X T η j h H p₀ q₀ p q : ℝ,
    0≤ T → 0<η → η<1/6 → 2≤ j → 2≤ h → h≤ H → H≤ X →
    0< p₀ → p₀≤ q₀ → 0< p → p≤ q → 2≤ Real.log p₀ → Real.log q₀≤ Real.log p-1 →
    Real.log (Real.log q)≤η/(4*j^2)*(Real.log p₀-1) →
    8*Real.log q₀+16*Real.log j≤η/j^2*Real.log p →
    Real.log H≤2*Real.log j+Real.log q₀/6 →
    ∀ (B : List (ℝ × ℝ)) (f : ℕ → ℝ), PositiveMultiplicative f →
    (∀ l ∈ intervalPrimes p q, ∀ r ∈ B, ¬(r.1≤(l:ℝ) ∧ (l:ℝ)≤ r.2)) →
    ∀ U : Set ℝ, MeasurableSet U → U ⊆ Set.Ioc (-T) T →
    (∀ t ∈ U, ∀ v ∈ binSet p q H, ‖binPoly p q H f v t‖≤ Real.exp (-(mrAlpha η j)*((v:ℝ)/H))) →
    (∀ t ∈ U, ∃ r ∈ binSet p₀ q₀ h, Real.exp (-(mrAlpha η (j-1))*((r:ℝ)/h))≤‖binPoly p₀ q₀ h f r t‖) →
    (∫ t in U, ‖mainPoly X t ((p,q)::B) f‖^2) ≤ C*(1+T/X)*(1/H+1/p+1/(j^2*q₀)) := by
  obtain ⟨K,kp,E⟩ := main_bin_restriction
  obtain ⟨D,dp,C⟩ := section_eight_two_quantitative
  refine ⟨K+16*D,by positivity,?_⟩
  intro X T η j h H p₀ q₀ p q tp ep eu j2 h2 hH HX p0 pq0 pp pq logp gap sep gain scale B f hf outside U mU sub small large
  have H2 : 2≤ H := h2.trans hH
  have Hpos : 0< H := by linarith
  have hpos : 0< h := by linarith
  have xp : 0< X := Hpos.trans_le HX
  have qp := pp.trans_le pq
  have qp0 := p0.trans_le pq0
  have jpos : 0< j := by linarith
  let m := Real.log q₀
  let d := Real.log q
  let G := H*d
  have m2 : 2≤ m := logp.trans (Real.log_le_log p0 pq0)
  have md : m≤ d := by dsimp [m,d]; linarith [Real.log_le_log pp pq]
  have d1 : 1≤ d := by linarith
  have G1 : 1≤ G := one_le_mul_of_one_le_of_one_le (by linarith) d1
  have gp : 0< G := by linarith
  let I := binSet p q H
  let I₀ := binSet p₀ q₀ h
  let F := 1+T/X
  have fp : 0< F := by dsimp [F]; positivity
  let A := fun (r : ℕ) => {t : ℝ | Real.exp (-(mrAlpha η (j-1))*((r:ℝ)/h))≤‖binPoly p₀ q₀ h f r t‖}
  have mA (r : ℕ) : MeasurableSet (A r) := measurableSet_le measurable_const (bin_cont _ _ _ qp0.le _ _).norm.measurable
  have qi : 1≤ q := (Real.log_nonneg_iff qp).mp (zero_le_one.trans d1)
  have qi0 : 1≤ q₀ := (Real.log_nonneg_iff qp0).mp (by linarith : 0≤ m)
  have cardI : (I.card:ℝ)≤2*G := (bin_card qi Hpos).trans (by dsimp [G,d] at *; linarith)
  have cardI₀ : (I₀.card:ℝ)≤2*G := (bin_card qi0 hpos).trans (by
    have hm : h*m≤ G := mul_le_mul hH md (by linarith) Hpos.le
    change h*m+1≤2*G; linarith)
  have cells (v : ℕ) (hv : v∈I) (r : ℕ) (hr : r∈I₀) :
      ∫ t in U∩A r, ‖binProduct X p q H B f v t‖^2 ≤ (D*F/(j^2*q₀))/G^3 := by
    let y := (r:ℝ)/h
    let z := (v:ℝ)/H
    have yr := bin_log_range p0 qp0.le (by linarith : 1≤ h) hr
    have zr := bin_log_range pp qp.le (by linarith : 1≤ H) hv
    have by' : 1≤ y := by dsimp [y]; linarith [yr.1]
    have yz : y≤ z := yr.2.trans (gap.trans zr.1)
    have ds : Real.log d≤η/(4*j^2)*y := sep.trans (mul_le_mul_of_nonneg_left yr.1 (by positivity))
    have gain' : 8*m+16*Real.log j≤η/j^2*(z+1) := gain.trans (mul_le_mul_of_nonneg_left (by dsimp [z]; linarith [zr.1]) (by positivity))
    apply (le_div_iff₀ (pow_pos gp _)).mpr
    rw [mul_comm]
    have ca (n : ℕ) (hn : n∈binPrimes p₀ q₀ h r) : n.Prime ∧ Real.exp y≤(n:ℝ) ∧ (n:ℝ)≤2*Real.exp y := by
      obtain ⟨hn,eq⟩ := Finset.mem_filter.mp hn
      have pr := ((mem_intervalPrimes qp0.le).mp hn).1
      have b := bin_geometry h hpos pr; rw [eq] at b
      exact ⟨pr,b.1,b.2.le.trans (mul_le_mul_of_nonneg_right (bin_ratio h2).1 (Real.exp_pos _).le)⟩
    have res := C X T η j H m d y z p q xp tp ep eu j2 Hpos by' yr.2 yz zr.2 ds gain' scale
      (binPrimes p₀ q₀ h r) (binPrimes p q H v) (fun n => (f n:ℂ)) (fun n => (f n:ℂ)) B f ca
      (fun n hn => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hf.2.2 n (ca n hn).1.pos)
      (fun n hn => ((mem_intervalPrimes qp.le).mp (Finset.mem_filter.mp hn).1).1.pos) hf (U∩A r) (mU.inter (mA r))
      (fun _ ht => sub ht.1) (fun t ht => ⟨ht.2,small t ht.1 v hv⟩)
    simpa only [m,Real.exp_log qp0,G,F,z,binProduct,binPoly,binBase] using res
  have vs (v : ℕ) (hv : v∈I) :
      ∫ t in U, ‖binProduct X p q H B f v t‖^2 ≤ (I₀.card:ℝ)*((D*F/(j^2*q₀))/G^3) := by
    apply (finite_cover I₀ U A (fun t => ‖binProduct X p q H B f v t‖^2) mU (fun r _ => mA r) (((bin_product_cont X p q H xp qp.le B f v).norm.pow 2).integrableOn_Icc.mono_set (sub.trans Set.Ioc_subset_Icc_self)) (fun _ => sq_nonneg _) large).trans
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (cells v hv)
  have sum := Finset.sum_le_sum vs
  rw [Finset.sum_const,nsmul_eq_mul] at sum
  have extract := E X p q H T H2 HX pp qp.le tp B f hf outside U mU sub
  apply extract.trans
  have acc : 2*(I.card:ℝ)*(∑ v ∈ I, ∫ t in U, ‖binProduct X p q H B f v t‖^2)≤16*D*F/(j^2*q₀) := by
    apply (mul_le_mul_of_nonneg_left sum (by positivity : 0≤2*(I.card:ℝ))).trans
    calc
      _ ≤ 2*(2*G)*((2*G)*((2*G)*((D*F/(j^2*q₀))/G^3))) := by gcongr
      _ = _ := by field_simp; ring
  apply (add_le_add acc le_rfl).trans
  change 16*D*F/(j^2*q₀)+K*F*(1/H+1/p)≤(K+16*D)*F*(1/H+1/p+1/(j^2*q₀))
  have left := mul_nonneg (by positivity : 0≤16*D*F) (by positivity : 0≤1/H+1/p)
  have right := div_nonneg (mul_nonneg kp.le fp.le) (by positivity : 0≤ j^2*q₀)
  simp only [div_eq_mul_inv] at left right ⊢; nlinarith only [left,right]
end MR2016
