import MR4Restriction

noncomputable section
set_option autoImplicit false
open Finset Filter Set Complex MeasureTheory
namespace MR2016

lemma geometric_bins (p q H a : ℝ) (pp : 0<p) (qp : 0≤q) (hh : 1≤H) (ap : 0<a) :
    (∑ v ∈ binSet p q H, Real.exp (-a*((v:ℝ)/H))) ≤ Real.exp a*(1+1/a)*H*p^(-a) := by
  have hp : 0<H := by linarith
  let n := ⌊H*Real.log p⌋₊
  let I := binSet p q H
  let r := Real.exp (-a/H)
  have rp : 0<r := Real.exp_pos _
  have r1 : r<1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (div_pos ap hp))
  have below {v : ℕ} (hv : v∈I) : n≤v := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hv
    have b := (mem_intervalPrimes qp).mp hs
    exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left (Real.log_le_log pp b.2.1) hp.le)
  have shift (v : ℕ) (hv : v∈I) : Real.exp (-a*((v:ℝ)/H)) = r^n*r^(v-n) := by
    rw [←pow_add,Nat.add_sub_of_le (below hv),←Real.exp_nat_mul]; congr 1; ring
  have geometric : (∑ v ∈ I, r^(v-n)) ≤ (1-r)⁻¹ := by
    let S := I.image (fun v => v-n)
    have inj : ∀ x ∈ I, ∀ y ∈ I, x-n=y-n → x=y := by intro x hx y hy h; have := below hx; have := below hy; omega
    have e : (∑ v ∈ I, r^(v-n)) = ∑ u ∈ S, r^u := (Finset.sum_image inj).symm
    rw [e,←tsum_geometric_of_lt_one rp.le r1]; exact (summable_geometric_of_lt_one rp.le r1).sum_le_tsum S (fun _ _ => by positivity)
  have inv : (1-r)⁻¹≤1+H/a := by
    have one := Real.add_one_le_exp (a/H)
    have er : r=(Real.exp (a/H))⁻¹ := by dsimp [r]; rw [neg_div,Real.exp_neg]
    rw [←one_div,div_le_iff₀ (by linarith),er]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right one hp.le,div_mul_cancel₀ a hp.ne']
  have expn : r^n≤Real.exp a*p^(-a) := by
    rw [←Real.exp_nat_mul,Real.rpow_def_of_pos pp,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have bound := Nat.lt_floor_add_one (H*Real.log p)
    have k : Real.log p≤(n:ℝ)/H+1 := by
      rw [show (n:ℝ)/H+1=((n:ℝ)+H)/H by field_simp,le_div_iff₀ hp]; dsimp [n]; nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left k ap.le,show (n:ℝ)*(-a/H)= -a*((n:ℝ)/H) by ring]
  rw [Finset.sum_congr rfl shift,←Finset.mul_sum]
  apply (mul_le_mul expn (geometric.trans inv) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).trans
  have bump : 1+H/a≤(1+1/a)*H := by rw [add_mul]; linarith only [hh,show 1/a*H=H/a by ring,one_mul H]
  apply (mul_le_mul_of_nonneg_left bump (by positivity : 0≤Real.exp a*p^(-a))).trans_eq
  ring

lemma cofactor_mean : ∃ C : ℝ, 0<C ∧ ∀ x p q T : ℝ, 0<x → 0≤T →
    ∀ (B : List (ℝ × ℝ)) (f : ℕ → ℝ), PositiveMultiplicative f →
    (∫ t in (-T)..T, ‖cofactorPoly x p q t B f‖^2)≤C*(1+T/x) := by
  obtain ⟨K,kp,M⟩ := dirBlock_mean
  refine ⟨4*(K+1),by positivity,?_⟩
  intro x p q T xp tp B f hf
  let S := dyadicNaturals x
  have sub : S ⊆ Finset.Icc 1 ⌊2*x⌋₊ := fun n h => Finset.mem_Icc.mpr
    ⟨Nat.cast_pos.mp (xp.trans_le ((mem_dyadic _ xp.le n).mp h).1),(Finset.mem_Icc.mp h).2⟩
  simp_rw [cofactor_eq]; apply (M S _ _ sub _ _ (by linarith : -T≤T)).trans
  have mass : (∑ n ∈ S, ‖cofactorCoeff B f p q n‖^2/(n:ℝ)^2)≤2/x := by
    have tail := block_divisor_tail ∅ (by simp) S x xp (fun n h => ((mem_dyadic _ xp.le n).mp h).1)
    simp only [blockDivisors,Finset.filter_empty,Finset.card_empty,pow_zero,Finset.prod_empty,mul_one] at tail
    refine le_trans (Finset.sum_le_sum fun n h => div_le_div_of_nonneg_right ?_ (sq_nonneg _)) tail
    exact (pow_le_pow_left₀ (norm_nonneg _) (cofactor_bounded B f hf p q (Finset.mem_Icc.mp (sub h)).1) 2).trans_eq (one_pow _)
  have front : T-(-T)+K*(⌊2*x⌋₊:ℝ)≤2*T+2*K*x := by linarith [mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0≤2*x)) kp.le]
  apply (mul_le_mul front mass (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).trans
  field_simp; nlinarith [mul_nonneg kp.le tp]

/-- The first frequency class, with its original H₁ and α₁. -/
theorem first_main_mean (η : ℝ) (ep : 0<η) (eu : η<1/6) : ∃ C : ℝ, 0<C ∧ ∀ X T p q : ℝ,
    1≤p → p≤q → 1≤Real.log q → 0≤T →
    let H := p^((1:ℝ)/6-η)/(Real.log q)^((1:ℝ)/3)
    2≤H → H≤X → ∀ (B : List (ℝ × ℝ)) (f : ℕ → ℝ), PositiveMultiplicative f →
    (∀ l ∈ intervalPrimes p q, ∀ r ∈ B, ¬(r.1≤(l:ℝ) ∧ (l:ℝ)≤r.2)) →
    ∀ U : Set ℝ, MeasurableSet U → U ⊆ Set.Ioc (-T) T →
    (∀ t ∈ U, ∀ v ∈ binSet p q H, ‖binPoly p q H f v t‖≤Real.exp (-(mrAlpha η 1)*((v:ℝ)/H))) →
    (∫ t in U, ‖mainPoly X t ((p,q)::B) f‖^2) ≤ C*(1+T*q/X)/H := by
  obtain ⟨K,kp,extract⟩ := main_bin_restriction
  obtain ⟨D,dp,mean⟩ := cofactor_mean
  let a := 2*mrAlpha η 1
  have ap : 0<a := by dsimp [a,mrAlpha]; linarith
  let A := Real.exp a*(1+1/a)
  have Ap : 0<A := by dsimp [A]; positivity
  refine ⟨4*D*A+2*K,by positivity,?_⟩
  intro X T p q p1 pq ql tp H h2 hx B f hf outside U mu sub small
  have Hpos : 0<H := by linarith
  have xp : 0<X := Hpos.trans_le hx
  have pp := zero_lt_one.trans_le p1
  have qp := pp.trans_le pq
  let d := Real.log q
  have dpos : 0<d := by dsimp [d]; linarith
  let I := binSet p q H
  let F := 1+T*q/X
  have fp : 0<F := by dsimp [F]; positivity
  have e := extract X p q H T h2 hx pp qp.le tp B f hf outside U mu sub
  have each (v : ℕ) (hv : v∈I) : (∫ t in U, ‖binProduct X p q H B f v t‖^2) ≤
      Real.exp (-a*((v:ℝ)/H))*(D*F) := by
    let y := binBase H v
    let x := X/y
    let R := fun t => cofactorPoly x p q t B f
    have yp : 0<y := Real.exp_pos _
    have xx : 0<x := div_pos xp yp
    have rc : Continuous R := by dsimp [R]; simp_rw [cofactor_eq]; exact dirBlock_continuous _ _ (fun n h => Nat.cast_pos.mp (xx.trans_le ((mem_dyadic _ xx.le n).mp h).1))
    have ri := (rc.norm.pow 2).integrableOn_Icc (a := -T) (b := T) (μ := volume) |>.mono_set Set.Ioc_subset_Icc_self
    have pp' (t : ℝ) (h : t∈U) : ‖binProduct X p q H B f v t‖^2 ≤ Real.exp (-a*((v:ℝ)/H))*‖R t‖^2 := by
      rw [binProduct,norm_mul,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply (pow_le_pow_left₀ (norm_nonneg _) (small t h v hv) 2).trans_eq
      rw [←Real.exp_nat_mul]; dsimp [a]; congr 1; ring
    have v0 := setIntegral_mono_on (((bin_product_cont X p q H xp qp.le B f v).norm.pow 2).integrableOn_Icc.mono_set (sub.trans Set.Ioc_subset_Icc_self))
      ((ri.mono_set sub).const_mul _) mu pp'
    change _≤∫ t in U, Real.exp (-a*((v:ℝ)/H))*‖R t‖^2 at v0
    rw [integral_const_mul] at v0
    have res := setIntegral_mono_set ri (.of_forall fun t => sq_nonneg _) (.of_forall sub)
    rw [←intervalIntegral.integral_of_le (by linarith : -T≤T)] at res
    have yq : y≤q := (Real.le_log_iff_exp_le qp).mp (by
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hv
      have b := (mem_intervalPrimes qp.le).mp hn
      exact ((Real.le_log_iff_exp_le (Nat.cast_pos.mpr b.1.pos)).mpr (bin_geometry H Hpos b.1).1).trans
        (Real.log_le_log (Nat.cast_pos.mpr b.1.pos) b.2.2))
    apply v0.trans (mul_le_mul_of_nonneg_left (res.trans ((mean x p q T xx tp B f hf).trans _)) (Real.exp_pos _).le)
    apply mul_le_mul_of_nonneg_left _ dp.le
    dsimp [F,x]; rw [div_div_eq_mul_div]; gcongr
  have g := geometric_bins p q H a pp qp.le (by linarith) ap
  have sum := Finset.sum_le_sum each
  rw [←Finset.sum_mul] at sum
  have card := (bin_card (lo := p) (p1.trans pq) Hpos).trans (show H*Real.log q+1≤2*(H*d) by
    have hk := one_le_mul_of_one_le_of_one_le (by linarith : 1≤H) ql; dsimp [d]; linarith)
  have normH : H*d*(H*p^(-a))=1/H := by
    rw [eq_div_iff Hpos.ne']
    have q3 : (d^((1:ℝ)/3))^3=d := by rw [←Real.rpow_mul_natCast dpos.le]; norm_num
    have p3 : (p^((1:ℝ)/6-η))^3*p^(-a)=1 := by
      rw [←Real.rpow_mul_natCast pp.le,←Real.rpow_add pp]
      rw [show ((1:ℝ)/6-η)*((3:ℕ):ℝ)+ -a=0 by dsimp [a,mrAlpha]; ring,Real.rpow_zero]
    change (p^((1:ℝ)/6-η)/d^((1:ℝ)/3))*d*(p^((1:ℝ)/6-η)/d^((1:ℝ)/3)*p^(-a))*(p^((1:ℝ)/6-η)/d^((1:ℝ)/3))=1
    calc
      _ = ((p^((1:ℝ)/6-η))^3*p^(-a))*(d/(d^((1:ℝ)/3))^3) := by ring
      _ = _ := by rw [p3,q3,div_self dpos.ne',one_mul]
  have Hp : H≤p := by
    apply (div_le_self (Real.rpow_nonneg pp.le _) (Real.one_le_rpow ql (by norm_num))).trans
    exact (Real.rpow_le_rpow_of_exponent_le p1 (by linarith : (1:ℝ)/6-η≤1)).trans_eq (Real.rpow_one p)
  have F1 : 1+T/X≤F := by dsimp [F]; gcongr; exact le_mul_of_one_le_right tp (p1.trans pq)
  apply e.trans
  have acc : 2*(I.card:ℝ)*(∑ v ∈ I, ∫ t in U, ‖binProduct X p q H B f v t‖^2) ≤ 4*D*A*F/H := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_left card (by norm_num : (0:ℝ)≤2)) (sum.trans (mul_le_mul_of_nonneg_right g (by positivity))) (Finset.sum_nonneg fun v _ => integral_nonneg fun t => sq_nonneg _) (by positivity)).trans_eq
    change 2*(2*(H*d))*(A*H*p^(-a)*(D*F))=_
    rw [show 2*(2*(H*d))*(A*H*p^(-a)*(D*F))=4*D*A*F*(H*d*(H*p^(-a))) by ring,normH]; ring
  have tail : K*(1+T/X)*(1/H+1/p)≤2*K*F/H := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_left F1 kp.le) (add_le_add le_rfl (one_div_le_one_div_of_le Hpos Hp)) (by positivity) (by positivity)).trans_eq
    ring
  exact (add_le_add acc tail).trans_eq (by ring)
end MR2016
