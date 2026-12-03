import GapStarts
import Lattice
import Reciprocal
namespace Cubefree
open Finset

noncomputable def gapFloor (M h x : ℝ) := (16*(2*M-329/2500*h)*M^5/(15*x))^(1/5:ℝ)
noncomputable def coeffFive (M h x : ℝ) := (26/25*M-M)*x/((M/3-2*(26/25)^2*h)*M^6)
noncomputable def coeffInv (M h x : ℝ) :=
  2*(26/25)^9*h*M^6/(x*(((664/10000)*M^7/x)^(1/3:ℝ)))

theorem starts_polynomial {x h M : ℝ} (hx : 0<x) (hs : h≤3*x^(2/3:ℝ)) (hm : 8*h≤M)
    (hM : 8000≤M) (hh : 0≤h) (d : ℕ) (hd : 0<d) :
    let a := 2*(d:ℝ)
    ((starts (shell x h M) (2*d)).card:ℝ) ≤
      (1+coeffFive M h x*a^5)*(1+coeffInv M h x/a^4) := by
  dsimp only
  let a : ℝ := 2*d
  have m : 0<M := by linarith
  have ap : 0<a := by dsimp [a]; positivity
  have rp : 0<(664/10000:ℝ)*M^7/x := by positivity
  have Ep : 0<((664/10000:ℝ)*M^7/x)^(1/3:ℝ) := Real.rpow_pos_of_pos rp _
  have hsep : 0<M/3-2*(26/25)^2*h := by linarith only [hm,hM]
  have core : ((664/10000*M^7/(x*a^3))^(1/3:ℝ))=
      ((664/10000*M^7/x)^(1/3:ℝ))/a := by
    rw [←div_div, Real.div_rpow rp.le (pow_nonneg ap.le 3),← Real.rpow_natCast_mul ap.le]
    norm_num
  have H := shell_equal_gap_bound (d:=d) hx hs hm hM hd hh
  dsimp only at H
  change _ ≤ (1+_/_)*(1+_/((664/10000*M^7/(x*a^3))^(1/3:ℝ))) at H
  rw [core] at H
  apply H.trans_eq
  change _=(1+coeffFive M h x*a^5)*(1+coeffInv M h x/a^4)
  unfold coeffFive coeffInv
  congr 2 <;> field_simp <;> ring

private def evenVal (i : ℕ) := 2*(i+1)
noncomputable def weightedCost (M h x B a : ℝ) :=
  (1-a/B)*((1+coeffFive M h x*a^5)*(1+coeffInv M h x/a^4))

theorem shell_sum {x h M B : ℝ} (hx : 0<x) (hs : h≤3*x^(2/3:ℝ)) (hm : 8*h≤M)
    (hM : 8000≤M) (hh : 0≤h) (hB : 0<B) (r n : ℕ)
    (hr : 2*(r:ℝ)<gapFloor M h x) (hn : B≤2*((n:ℝ)+1)) (hnb : 2*(n:ℝ)≤B) :
    ((shell x h M).card:ℝ) ≤ 2+2*(26/25*M-M)/B+
      2*∑ i ∈ Ico r n, weightedCost M h x B (2*((i:ℝ)+1)) := by
  let S := shell x h M
  let G := ((range ((S.card-1)/2)).image (stride S)).filter (fun a : ℕ => (a:ℝ)<B)
  have m : 0<M := by linarith
  have nonneg (i : ℕ) (hi : i∈Ico r n) : 0≤weightedCost M h x B (evenVal i) := by
    have hiBound : evenVal i ≤ 2*n := Nat.mul_le_mul_left 2 (mem_Ico.mp hi).2
    have h' : ((evenVal i):ℝ)≤2*(n:ℝ) := by exact_mod_cast hiBound
    have w : 0≤1-((evenVal i):ℝ)/B := by rw [sub_nonneg,div_le_one hB]; exact h'.trans hnb
    have bp : 0<M/3-2*(26/25)^2*h := by linarith only [hm,hM]
    have wp : 0≤26/25*M-M := by linarith
    unfold weightedCost coeffFive coeffInv
    positivity
  have support (a : ℕ) (ha : a∈G) : ∃ i∈Ico r n, a=evenVal i := by
    obtain ⟨hg,hab⟩ := mem_filter.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
    let a := stride S j
    have hs' := shell_gap_support (a:=a) hx hs (by linarith) (by linarith)
      (show j∈gapIndices S a from mem_filter.mpr ⟨hj,rfl⟩)
    obtain ⟨⟨v,hv⟩,hpos,H⟩ := hs'
    have hR : gapFloor M h x ≤ (a:ℝ) := by
      apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by positivity)
      unfold gapFloor
      have rp : 0<2*M-329/2500*h := by linarith
      rw [←Real.rpow_mul_natCast (by positivity)]
      norm_num
      apply (div_le_iff₀ (show 0<15*x by positivity)).2
      linarith only [H]
    have hvr : r<v := by
      have := hr.trans_le hR
      exact_mod_cast (show (r:ℝ)<v by rw [hv] at this; push_cast at this; linarith)
    have hvn : v≤n := by
      change (a:ℝ)<B at hab
      rw [hv] at hab
      push_cast at hab
      have : (v:ℝ)<(n:ℝ)+1 := by linarith
      exact Nat.le_of_lt_succ (by exact_mod_cast this)
    exact ⟨v-1,mem_Ico.mpr ⟨by omega,by omega⟩,show a=2*((v-1)+1) by omega⟩
  have cmp : ∑ a ∈ G, (1-(a:ℝ)/B)*((starts S a).card:ℝ) ≤
      ∑ i ∈ Ico r n, weightedCost M h x B (evenVal i) := by
    calc
      _ ≤ ∑ a ∈ G, weightedCost M h x B a := by
        apply sum_le_sum
        intro a ha
        obtain ⟨i,_,rfl⟩ := support a ha
        unfold weightedCost
        apply mul_le_mul_of_nonneg_left _ (by rw [sub_nonneg,div_le_one hB]; exact (mem_filter.mp ha).2.le)
        simpa [evenVal] using starts_polynomial hx hs hm hM hh (i+1) (by omega)
      _ ≤ ∑ a ∈ (Ico r n).image evenVal, weightedCost M h x B a :=
        sum_le_sum_of_subset_of_nonneg (fun a ha => by obtain ⟨i,hi,rfl⟩ := support a ha; exact mem_image_of_mem _ hi)
          (by intro a ha _; obtain ⟨i,hi,rfl⟩ := mem_image.mp ha; exact nonneg i hi)
      _ = _ := sum_image (by intro i hi j hj h; unfold evenVal at h; omega)
  have bound := shell_weighted x h M B m.le hB
  dsimp only at bound
  apply bound.trans
  gcongr
  simpa [evenVal] using cmp
end Cubefree
