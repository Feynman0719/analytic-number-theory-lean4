import PairCount
import GapSum
namespace Cubefree

noncomputable def shell (x h M : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊26/25*M⌋₊+1)).filter fun u => M<(u:ℝ) ∧ (u:ℝ)≤26/25*M ∧ Odd u ∧ Hit x h u

theorem mem_shell {x h M : ℝ} {u : ℕ} : u∈shell x h M ↔ M<(u:ℝ) ∧ (u:ℝ)≤26/25*M ∧ Odd u ∧ Hit x h u := by
  classical
  unfold shell
  rw [Finset.mem_filter]
  exact ⟨And.right, fun H => ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor H.2.1)),H⟩⟩

theorem shell_pair_bound {x h M : ℝ} (hx : 0<x) (hs : h≤3*x^(2/3:ℝ)) (hM : 1000≤M) (hh : h≤M) :
    ((shell x h M).card:ℝ) ≤ 1+(26/25*M-M)/((3333/10000)*M^4/x) := by
  have m : 0<M := by linarith
  apply separated_count _ (by positivity) (by linarith)
    (fun i hi => ⟨(mem_shell.mp hi).1.le,(mem_shell.mp hi).2.1⟩)
  intro p hp q hq hpq
  obtain ⟨k,l₁,r₁⟩ := (mem_shell.mp hp).2.2.2
  obtain ⟨l,l₂,r₂⟩ := (mem_shell.mp hq).2.2.2
  apply (div_le_iff₀ hx).2
  simpa [mul_comm] using pair_spacing hx hs hpq hM hh (mem_shell.mp hp).1.le l₁ r₁ l₂ r₂

private theorem triple_count (S : Finset ℕ) {lo hi A : ℝ} (hA : 0<A) (hb : lo≤hi)
    (bound : ∀ u∈S, lo≤(u:ℝ) ∧ (u:ℝ)≤hi)
    (sep : ∀ u∈S, ∀ v∈S, ∀ w∈S, u<v → v<w → A≤(w:ℝ)-u) :
    (S.card:ℝ)≤2+2*(hi-lo)/A := by
  let f := S.orderEmbOfFin rfl
  have main (k : ℕ) (hk : 2*k<S.card) : lo+k*A≤ (f ⟨2*k,hk⟩:ℝ) := by
    induction k with
    | zero => simpa using (bound _ (S.orderEmbOfFin_mem rfl ⟨0,hk⟩)).1
    | succ k ih =>
      have h₀ : 2*k<S.card := by omega
      have h₁ : 2*k+1<S.card := by omega
      have inc := sep _ (S.orderEmbOfFin_mem rfl ⟨2*k,h₀⟩) _ (S.orderEmbOfFin_mem rfl ⟨2*k+1,h₁⟩)
        _ (S.orderEmbOfFin_mem rfl ⟨2*(k+1),hk⟩)
        (f.strictMono (show (⟨2*k,h₀⟩ : Fin S.card)<⟨2*k+1,h₁⟩ by exact Nat.lt_succ_self _))
        (f.strictMono (show (⟨2*k+1,h₁⟩ : Fin S.card)<⟨2*(k+1),hk⟩ from (by change 2*k+1<2*(k+1); omega)))
      dsimp only [f] at ih ⊢
      push_cast
      
      linarith only [ih h₀,inc]
  by_cases hn : S.card=0
  · rw [hn]; push_cast; linarith [div_nonneg (show 0≤2*(hi-lo) by linarith) hA.le]
  let k := (S.card-1)/2
  have hk : 2*k<S.card := by dsimp [k]; omega
  have hc : S.card≤2*k+2 := by dsimp [k]; omega
  have hc' : (S.card:ℝ)≤2*(k:ℝ)+2 := by exact_mod_cast hc
  have h := (main k hk).trans (bound _ (S.orderEmbOfFin_mem rfl ⟨2*k,hk⟩)).2
  have h' : 2*(k:ℝ)≤2*(hi-lo)/A := (le_div_iff₀ hA).2 (by linarith only [h])
  linarith

theorem shell_triple_bound {x h M : ℝ} (hx : 0<x) (hs : h≤3*x^(2/3:ℝ)) (hm : 4*h≤M)
    (hM : 1000≤M) :
    let A := (16*(2*M-329/2500*h)*M^5/(15*x))^(1/5:ℝ)
    ((shell x h M).card:ℝ) ≤ 2+2*(26/25*M-M)/A := by
  dsimp only
  let R := 16*(2*M-329/2500*h)*M^5/(15*x)
  have m : 0<M := by linarith
  have hh' : 0<2*M-329/2500*h := by linarith
  have r : 0<R := by dsimp [R]; positivity
  apply triple_count (A:=R^(1/5:ℝ)) _ (by positivity) (by linarith)
    (fun i hi => ⟨(mem_shell.mp hi).1.le,(mem_shell.mp hi).2.1⟩)
  intro u hu v hv w hw huv hvw
  obtain ⟨i,hi⟩ := (mem_shell.mp hu).2.2.1
  obtain ⟨j,hj⟩ := (mem_shell.mp hv).2.2.1
  obtain ⟨k,hk⟩ := (mem_shell.mp hw).2.2.1
  let d := j-i
  let e := k-i
  have vd : v=u+2*d := by dsimp [d]; omega
  have we : w=u+2*e := by dsimp [e]; omega
  have t := three_point_spacing hx hs hm hM (mem_shell.mp hu).1.le (d:=d) (e:=e)
    (by dsimp [d]; omega) (by dsimp [d,e]; omega)
    (by exact_mod_cast (show ((u+2*e:ℕ):ℝ)≤26/25*M from we ▸ (mem_shell.mp hw).2.1))
    (mem_shell.mp hu).2.2.2 (vd ▸ (mem_shell.mp hv).2.2.2) (we ▸ (mem_shell.mp hw).2.2.2)
  rw [we]
  push_cast
  rw [show (u:ℝ)+2*e-u=2*e by ring]
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by positivity)
  rw [←Real.rpow_mul_natCast r.le]
  norm_num
  apply (div_le_iff₀ (show 0<15*x by positivity)).2
  linarith only [t]
end Cubefree

namespace Cubefree
theorem shell_two_point_bound {x h M : ℝ} (hx : 0<x) (hs : h≤3*x^(2/3:ℝ)) (hm : 4*h≤M)
    (hM : 1000≤M) :
    ((shell x h M).card:ℝ) ≤ 1+(26/25*M-M)/((4995/10000*M^5/x)^(1/3:ℝ)) := by
  have m : 0<M := by linarith
  let R := 4995/10000*M^5/x
  have r : 0<R := by dsimp [R]; positivity
  apply separated_count (step:=R^(1/3:ℝ)) _ (by positivity) (by linarith)
    (fun i hi => ⟨(mem_shell.mp hi).1.le,(mem_shell.mp hi).2.1⟩)
  intro u hu v hv huv
  obtain ⟨k₁,l₁,r₁⟩ := (mem_shell.mp hu).2.2.2
  obtain ⟨k₂,l₂,r₂⟩ := (mem_shell.mp hv).2.2.2
  obtain ⟨i,ie⟩ := (mem_shell.mp hu).2.2.1
  obtain ⟨j,je⟩ := (mem_shell.mp hv).2.2.1
  let a := v-u
  have he : v=u+a := by dsimp [a]; omega
  have he' : (v:ℝ)=u+(a:ℝ) := by exact_mod_cast he
  have H := two_point_spacing (a:=a) hx hs hm hM (mem_shell.mp hu).1.le (by dsimp [a]; omega)
    (by linarith only [he',(mem_shell.mp hv).2.1]) l₁ r₁ (by rwa [←he'] ) (by rwa [←he'])
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by exact sub_nonneg.mpr (by exact_mod_cast huv.le))
  rw [←Real.rpow_mul_natCast r.le]
  norm_num
  apply (div_le_iff₀ hx).2
  rw [he']
  simpa [mul_comm] using H
end Cubefree
