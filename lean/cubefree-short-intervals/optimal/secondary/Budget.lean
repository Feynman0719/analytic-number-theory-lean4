import Expo
namespace Cubefree.Improved
def Setup.core (s : Setup) : Prop :=
  0<s.c ∧ s.c ≤ 2 ∧ 300 ≤ s.t ∧ 8 ≤ s.m ∧ 1 ≤ s.P ∧ 0<s.margin ∧ 0<s.logH ∧
    0 ≤ s.a ∧ 0<s.N ∧ s.c*s.q s.ds.length<1000000000000 ∧ s.total ≤ 1

theorem Setup.core_valid {s : Setup} (v : s.valid=true) : s.core := by
  rw [Setup.valid,Bool.and_eq_true] at v
  unfold Setup.core
  exact of_decide_eq_true v.1

theorem total_budget {s : Setup} (v : s.valid=true) {t Y ten h H n J : ℝ}
    (ht : (s.t:ℝ) ≤ t) (tp : 0<t) (yp : 0<Y) (eh : h=(s.c:ℝ)*t*Y) (eH : H=(s.m:ℝ)*h)
    (lg : (s.logH:ℝ) ≤ Real.log H) (ltY : 1000000000000*t ≤ Y)
    (et : (s.margin:ℝ)*t ≤ ten) (ns : n ≤ (s.N:ℝ)*t) (js : J ≤ 11*t) :
    (1748/10000-1/216)*h+2509+113/100*H/Real.log H+
      113/100*(13/10)*H/(Real.log H)^2+
      ((2+(s.a:ℝ)*Y+20*h/ten)*n+(s.mass:ℝ)*h+J+2*Y)+2 ≤ h := by
  obtain ⟨cc,_,tt,_,p1,mg,ll,aa,nn,_,all⟩ := s.core_valid v
  have cp : 0<(s.c:ℝ) := by exact_mod_cast cc
  have PP : 1 ≤ (s.P:ℝ) := by exact_mod_cast p1
  have Ppos : 0<(s.P:ℝ) := by linarith
  have np : 0<(s.N:ℝ) := by exact_mod_cast nn
  have ap : 0 ≤ (s.a:ℝ) := by exact_mod_cast aa
  have mp : 0<(s.margin:ℝ) := by exact_mod_cast mg
  have Lp : 0<(s.logH:ℝ) := by exact_mod_cast ll
  have rp : 0<(s.t:ℝ) := by exact_mod_cast (show 0<s.t by omega)
  have hp : 0<h := eh ▸ (mul_pos (mul_pos cp tp) yp)
  have Hp : 0 ≤ H := eH ▸ mul_nonneg (Nat.cast_nonneg _) hp.le
  have EP : (s.P:ℝ) ≤ (s.c:ℝ)*t := by unfold Setup.P; push_cast; exact mul_le_mul_of_nonneg_left ht cp.le
  have Yh : Y ≤ h := eh ▸ le_mul_of_one_le_left yp.le (PP.trans EP)
  have X := mul_le_mul_of_nonneg_right EP yp.le
  rw [←eh] at X
  have out : 2*Y ≤ 2/(s.P:ℝ)*h := by
    have E := mul_le_mul_of_nonneg_left X (show (0:ℝ) ≤ 2/s.P by positivity)
    calc
      _ = 2/(s.P:ℝ)*((s.P:ℝ)*Y) := by field_simp
      _ ≤ _ := E
  have costA : (s.a:ℝ)*Y*n ≤ (s.a:ℝ)*s.N/s.c*h := by
    rw [eh]
    have E := mul_le_mul_of_nonneg_left ns (show 0 ≤ (s.a:ℝ)*Y by positivity)
    apply E.trans_eq; field_simp
  have tenP := (mul_pos mp tp).trans_le et
  have ratio : n/ten ≤ (s.N:ℝ)/s.margin := (div_le_div_iff₀ tenP mp).2 (by
    nlinarith only [mul_le_mul_of_nonneg_right ns mp.le,mul_le_mul_of_nonneg_left et np.le])
  have costTen := mul_le_mul_of_nonneg_left ratio (show 0 ≤ 20*h by positivity)
  have log1 := div_le_div_of_nonneg_left (show 0 ≤ 113/100*H by positivity) Lp lg
  have log2 := div_le_div_of_nonneg_left (show 0 ≤ 113/100*(13/10)*H by positivity)
    (pow_pos Lp 2) (pow_le_pow_left₀ Lp.le lg 2)
  rw [eH] at log1 log2
  have remcoef : 0 ≤ 2*(s.N:ℝ)+11+2511/(s.t:ℝ) := by positivity
  have rem := mul_le_mul_of_nonneg_left (ltY.trans Yh)
    (show 0 ≤ (2*(s.N:ℝ)+11+2511/(s.t:ℝ))/1000000000000 by positivity)
  have ba := mul_le_mul_of_nonneg_left ((one_le_div rp).2 ht) (by norm_num : (0:ℝ) ≤ 2511)
  have allR := mul_le_mul_of_nonneg_right ((Rat.cast_le (K:=ℝ)).2 all) hp.le
  unfold Setup.total at allR
  push_cast at allR
  rw [eH]
  simp only [div_eq_mul_inv,←inv_pow] at log1 log2 costTen ba rem allR costA out ⊢
  linarith only [log1,log2,costTen,ba,rem,allR,costA,out,ns,js]
end Cubefree.Improved
