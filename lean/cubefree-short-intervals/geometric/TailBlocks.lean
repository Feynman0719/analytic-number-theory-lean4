import TailShell
open Finset
namespace Cubefree
local notation "λ₀" => (26/25:ℝ)
local notation "r₀" => (9871/10000:ℝ)

private theorem sum_decay (J : ℕ) : ∑ j∈range J,r₀^j ≤ 80 := by
  have H := geom_sum_mul_neg r₀ J
  linarith only [H,show 0≤r₀^J by positivity]

private theorem rising (M U : ℝ) (n : ℕ) (hm : 0≤M) (hu : 0≤U)
    (cap : ∀ j<n, M*λ₀^j ≤ U) : ∑ j∈range n, M*λ₀^j ≤ 26*U := by
  cases n with
  | zero => simp; linarith
  | succ n =>
    rw [←mul_sum]
    have H := congrArg (M*·) (geom_sum_mul λ₀ (n+1))
    rw [pow_succ] at H
    nlinarith only [H,cap n (Nat.lt_succ_self _),hm]

theorem inner_block {y h M δ K Z : ℝ} (N : ℕ) (hy : 0<y) (hh : 0≤h)
    (hs : h≤3*(y^210)^(2/3:ℝ)) (hm : 8*h≤M) (hM : 8000≤M)
    (hδ : 0<δ) (hK : 0≤K) (hZ : 0<Z) (hbase : Z^3*y^30≤M)
    (hB : 100*y^30 ≤ δ*M)
    (hc : ∀ u≥M, u/25≤K*(u/3-2*(26/25)^2*h))
    (cap : ∀ j<N, M*λ₀^j ≤ y^60) :
    (∑ j∈range N, ((shell (y^210) h (M*λ₀^j)).card:ℝ)) ≤
      (2+(2/(25*δ)+K*δ^6/40)*y^30+20*h/y^10)*N+
      13*δ*y^30+(7/5)*K*δ^2*h*80/Z := by
  have mp : 0<M := by linarith
  let a := 2+(2/(25*δ)+K*δ^6/40)*y^30+20*h/y^10
  let b := δ/(2*y^30)
  let c := (7/5)*K*δ^2*h/Z
  have hpos : 0≤b := by dsimp [b]; positivity
  have cpos : 0≤c := by dsimp [c]; positivity
  have term (j : ℕ) (hj : j<N) :
      ((shell (y^210) h (M*λ₀^j)).card:ℝ) ≤ a + b*(M*λ₀^j)+c*r₀^j := by
    let u := M*λ₀^j
    let v := u^(1/15:ℝ)
    have ug : M≤u := le_mul_of_one_le_right mp.le (one_le_pow₀ (by norm_num : (1:ℝ)≤λ₀))
    have up := mp.trans_le ug
    have vp : 0<v := Real.rpow_pos_of_pos up _
    have ve : v^15=u := by dsimp [v]; rw [←Real.rpow_mul_natCast up.le]; norm_num
    have vu : v≤y^4 := by
      apply le_of_pow_le_pow_left₀ (n:=15) (by decide) (by positivity)
      rw [ve,←pow_mul]
      exact cap j hj
    have B : 100≤δ*u/y^30 := (le_div_iff₀ (pow_pos hy 30)).2 (hB.trans (mul_le_mul_of_nonneg_left ug hδ.le))
    have H := near_shell_scaled hy vp hh hs (ve ▸ hm.trans ug) (ve ▸ hM.trans ug) vu hδ hK
      (ve ▸ B) (ve ▸ hc u ug)
    rw [ve] at H
    have pp := one_le_pow₀ (n:=j) (by norm_num : 1≤λ₀*r₀^3)
    have base := hbase.trans (le_mul_of_one_le_right mp.le pp)
    have eq : M*(λ₀*r₀^3)^j=(v^5*r₀^j)^3 := by
      rw [mul_pow,mul_pow,show (v^5)^3=u by rw [←pow_mul]; exact ve,←pow_mul,←pow_mul,Nat.mul_comm 3 j]
      dsimp [u]
      ring
    rw [eq] at base
    have dec : Z*y^10≤v^5*r₀^j := by
      apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
      simpa [mul_pow,←pow_mul] using base
    have rr : y^10/v^5≤r₀^j/Z := by
      apply (div_le_div_iff₀ (pow_pos vp 5) hZ).2
      linarith only [dec]
    have rate := mul_le_mul_of_nonneg_left rr (show 0≤(7/5)*K*δ^2*h by positivity)
    apply H.trans
    dsimp only [a,b,c,u] at *
    calc
      _ = 2+(2/(25*δ)+K*δ^6/40)*y^30 + δ*(M*λ₀^j)/(2*y^30)+
        (7/5)*K*δ^2*h*(y^10/v^5)+20*h/y^10 := by ring
      _ ≤ _ := by
        rw [show 7/5*K*δ^2*h/Z*r₀^j=7/5*K*δ^2*h*(r₀^j/Z) by ring,
          show δ/(2*y^30)*(M*λ₀^j)=δ*(M*λ₀^j)/(2*y^30) by ring]
        linarith only [rate]
  have T := sum_le_sum (s:=range N) fun j hj => term j (mem_range.mp hj)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at T
  have S := mul_le_mul_of_nonneg_left (rising M (y^60) N mp.le (by positivity) cap) hpos
  have R := mul_le_mul_of_nonneg_left (sum_decay N) cpos
  have eq : b*(26*y^60)=13*δ*y^30 := by dsimp [b]; field_simp; ring
  rw [eq,←mul_sum] at S
  calc
    _ ≤ _ := T
    _ ≤ (N:ℝ)*a+13*δ*y^30+c*80 := add_le_add (add_le_add le_rfl S) R
    _ = _ := by dsimp [a,c]; ring

theorem outer_block {y h M : ℝ} (N : ℕ) (hy : 0<y) (hs : h≤3*(y^210)^(2/3:ℝ))
    (hm : h≤M) (hM : 1000≤M) (cap : y^60≤M) :
    (∑ j∈range N, ((shell (y^210) h (M*λ₀^j)).card:ℝ)) ≤ N+2*y^30 := by
  have mp : 0<M := by linarith
  let r := (1/λ₀)^3
  have term (j : ℕ) : ((shell (y^210) h (M*λ₀^j)).card:ℝ) ≤ 1+(y^30/8)*r^j := by
    let u := M*λ₀^j
    have ug : M≤u := le_mul_of_one_le_right mp.le (one_le_pow₀ (by norm_num : (1:ℝ)≤λ₀))
    have up := mp.trans_le ug
    have H := shell_pair_bound (by positivity : 0<y^210) hs (hM.trans ug) (hm.trans ug)
    change _≤1+(λ₀*u-u)/(3333/10000*u^4/y^210) at H
    apply H.trans
    apply add_le_add le_rfl
    have eq : (λ₀*u-u)/(3333/10000*u^4/y^210)=400/3333*(y^210/M^3)*r^j := by
      have er : r^j = (1/λ₀^j)^3 := by
        dsimp [r]
        rw [←pow_mul,Nat.mul_comm 3 j,pow_mul,one_div, inv_pow,one_div]
      rw [er]
      dsimp only [u]
      generalize hz : λ₀^j = z
      have zp : 0<z := hz ▸ (show 0<λ₀^j by positivity)
      field_simp
      ring
    rw [eq]
    apply mul_le_mul_of_nonneg_right _ (by dsimp [r]; positivity)
    have e := pow_le_pow_left₀ (by positivity) cap 3
    have E : y^210/M^3≤y^30 := by apply (div_le_iff₀ (pow_pos mp 3)).2; nlinarith only [mul_le_mul_of_nonneg_left e (show 0≤y^30 by positivity)]
    linarith only [E,show 0≤y^30 by positivity]
  have H := sum_le_sum (s:=range N) fun j _ => term j
  simp only [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one] at H
  have G := geom_sum_mul_neg r N
  have g : ∑ j∈range N,r^j≤16 := by
    have hn : 0≤r^N := by dsimp [r]; positivity
    have er : 1-r=1951/17576 := by norm_num [r]
    rw [er] at G
    generalize hv : ∑ i∈range N,r^i = v at *
    apply (le_of_mul_le_mul_right (b:=v) (c:=16) (a:=(1951/17576:ℝ)) _ (by norm_num))
    rw [G]
    calc
      _ ≤ 1 := sub_le_self _ hn
      _ ≤ _ := by norm_num
  apply H.trans
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left g (show 0≤y^30/8 by positivity)).trans_eq
  ring
end Cubefree
