import TailBlocks
namespace Cubefree
open Finset
local notation "λ₀" => (26/25:ℝ)

theorem tail_sum {t y h : ℝ} {n J : ℕ} (ht : 650≤t) (hy : 1≤y)
    (hy10 : 1000000*t≤y^10) (eh : h=(13/10)*t*y^30) (hs : h≤3*(y^210)^(2/3:ℝ))
    (hn : n≤J) (hnr : (n:ℝ)≤4*t+1) (hJ : (J:ℝ)≤10*t+1)
    (near : ∀ j<n, 10*h*λ₀^j≤y^60) (far : y^60≤10*h*λ₀^n) :
    (∑ j∈range J, ((shell (y^210) h (10*h*λ₀^j)).card:ℝ)) ≤ (62/100)*h := by
  have yp : 0<y := by linarith
  have pp : 845≤(13/10)*t := by linarith
  have tp : 0<t := by linarith
  have hp : 0<h := eh ▸ (by positivity : 0<(13/10)*t*y^30)
  have loss := mul_le_mul_of_nonneg_right pp (show 0≤y^30 by positivity)
  have YM : 845*y^30 ≤ h := by linarith only [eh,loss]
  have mg : 1000000*t≤h := hy10.trans ((pow_le_pow_right₀ hy (by decide : 10≤30)).trans (by linarith [show 0≤y^30 by positivity]))
  let p := min n 128
  let q := n-p
  let g := J-n
  have ep : p+q=n := by dsimp [p,q]; omega
  have eg : n+g=J := by dsimp [g]; omega
  have np : p≤128 := min_le_right .. 
  have ps : (p:ℝ)≤128 := by exact_mod_cast np
  have qs : (q:ℝ)≤n := by exact_mod_cast (Nat.sub_le n p)
  have gs : (g:ℝ)≤J := by exact_mod_cast (Nat.sub_le J n)
  have overhead {v : ℝ} (hv : 0≤v) (hv' : v≤10*t+1) :
      (2+20*h/y^10)*v≤ h/500 := by
    have H : 20*h/y^10*v ≤ h/1000 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (pow_pos yp 10)).2
      have b := mul_le_mul_of_nonneg_left (show 20000*v≤y^10 by linarith) hp.le
      linarith only [b]
    linarith only [H,mg,hv',ht]
  have Hp := overhead (Nat.cast_nonneg p) (by linarith only [ps,ht])
  have Hq := overhead (Nat.cast_nonneg q) (by linarith only [qs,hnr,ht])
  have P := inner_block (M:=10*h) (δ:=1/5) (K:=7/20) (Z:=20) p yp hp.le hs
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [YM,show 0≤y^30 by positivity]) (by linarith only [YM,show 0≤y^30 by positivity])
    (fun u hu => by linarith only [hu,hp.le])
    (fun j hj => near j (lt_of_lt_of_le hj (min_le_left ..)))
  have P' : (∑ j∈range p, ((shell (y^210) h (10*h*λ₀^j)).card:ℝ)) ≤ 16/100*h := by
    apply P.trans
    have V := mul_le_mul_of_nonneg_left ps (show 0≤y^30 by positivity)
    linarith only [V,YM,Hp,show 0≤y^30 by positivity]
  let M := 10*h*λ₀^p
  have Q' : (∑ j∈range q, ((shell (y^210) h (M*λ₀^j)).card:ℝ)) ≤ 45/100*h := by
    by_cases zero : q=0
    · rw [zero]; simp; positivity
    have pe : p=128 := by change n-min n 128 ≠ 0 at zero; dsimp [p]; omega
    have huge : 1300*h≤M := by
      dsimp [M]
      rw [pe]
      exact (by norm_num; linarith only [hp.le] : 1300*h ≤ 10*h*λ₀^128)
    have Q := inner_block (M:=M) (δ:=1) (K:=13/100) (Z:=100) q yp hp.le hs
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      (by have E := mul_le_mul_of_nonneg_right (show (1000000:ℝ)≤1300*(13/10)*t by linarith [show (0:ℝ)≤t-650 by linarith]) (show 0≤y^30 by positivity); linarith only [eh,huge,E])
      (by linarith only [YM,huge,show 0≤y^30 by positivity])
      (fun u hu => by linarith only [hu,huge,hp.le])
      (fun j hj => by dsimp [M]; rw [mul_assoc,←pow_add]; exact near _ (by omega))
    apply Q.trans
    have V := mul_le_mul_of_nonneg_left (qs.trans hnr) (show 0≤y^30 by positivity)
    linarith only [V,eh,YM,Hq,show 0≤y^30 by positivity]
  let U := 10*h*λ₀^n
  have um : 10*h≤U := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ)≤λ₀))
  have G := outer_block (M:=U) g yp hs (by linarith) (by linarith) far
  have G' : (∑ j∈range g, ((shell (y^210) h (U*λ₀^j)).card:ℝ)) ≤ 1/100*h := by
    apply G.trans
    linarith only [gs,hJ,mg,YM,ht]
  let f (j : ℕ) : ℝ := (shell (y^210) h (10*h*λ₀^j)).card
  have R : ∑ j∈range J, f j = (∑ j∈range p,f j) + (∑ j∈range q,f (p+j)) + ∑ j∈range g,f (n+j) := by
    calc
      _ = (∑ j∈range n,f j)+∑ j∈range g,f (n+j) := eg ▸ sum_range_add f n g
      _ = _ := congrArg (· + ∑ j∈range g,f (n+j)) (ep ▸ sum_range_add f p q)
  change ∑ j∈range J,f j ≤ _
  rw [R]
  dsimp [f]
  simp_rw [pow_add,←mul_assoc]
  exact (add_le_add (add_le_add P' Q') G').trans_eq (by ring)
end Cubefree
