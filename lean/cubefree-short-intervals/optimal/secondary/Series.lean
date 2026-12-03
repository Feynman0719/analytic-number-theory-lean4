import Params
namespace Cubefree.Improved
open Finset
local notation "λ₀" => (26/25:ℝ)
local notation "r₀" => (9871/10000:ℝ)

theorem Setup.rows {s : Setup} (valid : s.valid=true) {j : ℕ} (hj : j ≤ s.ds.length) : s.row j := by
  rw [Setup.valid,Bool.and_eq_true] at valid
  have H := valid.2
  exact of_decide_eq_true (List.all_eq_true.mp H j (List.mem_range.mpr (by omega)))

private theorem qstep (s : Setup) (j : ℕ) :
    (s.q (j+1):ℝ)=(s.q j:ℝ)*λ₀^s.step := by
  unfold Setup.q
  push_cast
  rw [Nat.mul_succ,pow_add]
  ring

theorem series_bound {s : Setup} (valid : s.valid=true) {y h p : ℝ} {n : ℕ} (hy : 0<y)
    (pp : 0<(s.P:ℝ)) (py : (s.P:ℝ) ≤ p) (eh : h=p*y^30)
    (hs : h ≤ 3*(y^210)^(2/3:ℝ)) (mn : 8 ≤ s.m) (big : 8000 ≤ (s.m:ℝ)*h)
    (ym : 1000000000000*(s.t:ℝ) ≤ y^30) (st : 0<s.t)
    (blocks : s.step*s.ds.length ≤ n)
    (near : ∀ j<n, (s.m:ℝ)*h*λ₀^j ≤ y^60)
    (endQ : (s.q s.ds.length:ℝ)*h ≤ y^60) :
    (∑ j∈range n,((shell (y^210) h (s.m*h*λ₀^j)).card:ℝ)) ≤
      (2+(s.a:ℝ)*y^30+20*h/y^10)*n+(s.mass:ℝ)*h := by
  have hp : 0<h := eh ▸ mul_pos (pp.trans_le py) (pow_pos hy 30)
  let f (j : ℕ) : ℝ := (shell (y^210) h (s.m*h*λ₀^j)).card
  let a : ℝ := 2+(s.a:ℝ)*y^30+20*h/y^10
  have castq (j : ℕ) : (s.q j:ℝ)=(s.m:ℝ)*λ₀^(s.step*j) := by
    unfold Setup.q; push_cast; rfl
  have mon : Monotone (fun j => (s.q j:ℝ)) := by
    intro i j hj; dsimp only; rw [castq,castq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hj)) (by positivity)
  have factor (j i : ℕ) : f (s.step*j+i)=
      (shell (y^210) h ((s.q j:ℝ)*h*λ₀^i)).card := by
    dsimp [f]; rw [castq,pow_add]; ring_nf
  have estimate (j N : ℕ) (hj : j ≤ s.ds.length) {U W G : ℝ}
      (up : 0 ≤ U) (um : U ≤ y^60) (wu : U ≤ W*(y^30*h))
      (ge : ∑ i∈range N,r₀^i ≤ G) (cap : ∀ i<N, (s.q j:ℝ)*h*λ₀^i ≤ U) :
      ∑ i∈range N,f (s.step*j+i) ≤ a*N+
        fee N (s.K j) (s.δ j) s.a s.P G (s.Z j) W*h := by
    obtain ⟨q,d,k,z,base,dB,ck⟩ := s.rows valid hj
    have qm : (s.m:ℝ) ≤ s.q j := by simpa [Setup.q] using mon (Nat.zero_le j)
    simp_rw [factor]
    exact block_fee N hy pp py eh hs (by exact_mod_cast q) (big.trans (mul_le_mul_of_nonneg_right qm hp.le))
      (by exact_mod_cast d) (by exact_mod_cast (show (0:ℚ) ≤ s.K j by linarith)) (by exact_mod_cast z)
      (by exact_mod_cast base) (by exact_mod_cast dB) (by simpa using (Rat.cast_le (K:=ℝ)).2 ck) (by simpa using (Rat.cast_le (K:=ℝ)).2 k)
      up um wu ge cap
  have early (j : ℕ) (hj : j<s.ds.length) :
      ∑ i∈range s.step,f (s.step*j+i) ≤ a*s.step+(s.F j:ℝ)*h := by
    let U := (s.q (j+1):ℝ)*h
    have qpos : 0 ≤ (s.q (j+1):ℝ) := by rw [castq]; positivity
    have E := estimate j s.step hj.le (U:=U) (W:=(s.W j:ℝ)) (G:=(s.G:ℝ))
      (mul_nonneg qpos hp.le) (mul_le_mul_of_nonneg_right (mon (by omega)) hp.le |>.trans endQ)
      (by
        have c : 0<(1000000000000:ℝ)*s.t := by positivity
        have V := mul_le_mul_of_nonneg_left ((one_le_div c).2 ym) qpos
        dsimp [U,Setup.W]; push_cast
        convert mul_le_mul_of_nonneg_right V hp.le using 1 <;> ring)
      (by rw [geometric_finite]; unfold Setup.G; push_cast; rfl)
      (fun i hi => by
        dsimp [U]; rw [qstep]
        have pos : 0 ≤ (s.q j:ℝ)*h := by rw [castq]; positivity
        have E := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ λ₀) hi.le) pos
        linarith only [E])
    apply E.trans_eq
    unfold fee alpha Setup.F Setup.A
    push_cast; rfl
  have accum (k : ℕ) (hk : k ≤ s.ds.length) :
      ∑ j∈range (s.step*k),f j ≤ a*(s.step*k:ℕ)+(∑ i∈range k,(s.F i:ℝ))*h := by
    induction k with
    | zero => simp
    | succ k ih =>
      have P := ih (by omega)
      have Q := early k (by omega)
      rw [Nat.mul_succ,sum_range_add,sum_range_succ]
      push_cast at P ⊢
      linarith only [P,Q]
  let k := s.ds.length
  let v := n-s.step*k
  have sumN : s.step*k+v=n := by dsimp [k,v]; omega
  have W : y^60 ≤ (1/(s.P:ℝ))*(y^30*h) := by
    rw [eh]
    have P := (one_le_div pp).2 py
    convert mul_le_mul_of_nonneg_right P (pow_nonneg hy.le 60) using 1 <;> ring
  have late := estimate k v le_rfl (U:=y^60) (W:=1/(s.P:ℝ)) (G:=78) (by positivity) le_rfl W
    (by rw [geometric_finite]; apply (div_le_iff₀ (by norm_num)).2; linarith only [show 0 ≤ r₀^v by positivity])
    (fun i hi => by
      rw [castq]; have e := near (s.step*k+i) (by omega)
      rw [pow_add] at e; linarith only [e])
  have A := accum k le_rfl
  have eq : fee v (s.K k) (s.δ k) s.a s.P 78 (s.Z k) (1/(s.P:ℝ))=(s.tailFee:ℝ) := by
    unfold fee Setup.tailFee
    have e : alpha (s.K k) (s.δ k)=(s.a:ℝ) := by unfold alpha Setup.a Setup.A; push_cast; rfl
    rw [e,sub_self,max_self]; push_cast; dsimp only [k]; ring
  rw [eq] at late
  change ∑ j∈range n,f j ≤ a*n+_*h
  rw [←sumN,sum_range_add]
  unfold Setup.mass
  push_cast at A ⊢
  linarith only [A,late]
end Cubefree.Improved
