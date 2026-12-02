import Powers
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Real Gabriel Ingham Set Filter
open scoped Topology
namespace InghamFinish

theorem interior : ∃ F : ℝ, 0<F ∧ ∀ σ T : ℝ, 8≤T →
    1/2+2/log T≤σ → σ≤1 →
    (zeroCount σ T:ℝ)≤F*T^(exponent σ)*(log T)^3 := by
  obtain ⟨A,B,C,hA,hB,hC,rectangle⟩ := Stage6Check.rectangle_count 1 zero_lt_one
  obtain ⟨D,hD,masses⟩ := mass_bounds hA hB hC
  let E := 2/log 2+1+(38/log (30/29)+3)*π*4
  have lp : 0<log (30/29) := log_pos (by norm_num)
  have ep : 0<E := by dsimp [E];positivity
  let F := 2+3*(2*3^6:ℝ)^2*(exp 9*D)+E
  have dp : 0<D := by linarith
  refine ⟨F,by dsimp [F];positivity,?_⟩
  intro σ T ht hσ hs
  let l := log T
  let d := 1/l
  let X := ⌈T⌉₊-1
  let K := (X:ℝ)+1
  have hp : 0<T := by linarith
  have hceil : 2≤⌈T⌉₊ := by
    by_contra! h
    have t := Nat.le_ceil T
    have v : (⌈T⌉₊:ℝ)≤1 := by exact_mod_cast (show ⌈T⌉₊≤1 by omega)
    linarith
  have succ : X+1=⌈T⌉₊ := by dsimp [X];omega
  have kid : K=(⌈T⌉₊:ℝ) := by dsimp [K];exact_mod_cast succ
  have hk : T≤K := kid ▸ Nat.le_ceil T
  have hk' : K≤T+1 := by rw [kid];exact (Nat.ceil_lt_add_one hp.le).le
  have hl : 2≤l := log_large ht
  have hlog : 0<l := by linarith
  have hdk : l≤log K := log_le_log hp hk
  have dd : 0<d := one_div_pos.mpr hlog
  have β : 1+1/log K≤3/2 := by
    have v : 1/log K≤1/2 := one_div_le_one_div_of_le (by norm_num) (hl.trans hdk)
    linarith
  change 1/2+2/l≤σ at hσ
  rw [show 2/l=2*d by dsimp [d];ring] at hσ
  have hleft : 1/2<σ-d := by linarith
  have ev := rectangle X (by omega) (σ-d) σ T hleft (by linarith) hs (by linarith) β
  have window : ∀ᶠ e in 𝓝[>] (0:ℝ), 0<e ∧ e<d ∧ e<1 := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds dd).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with e hp hd h1
    exact ⟨hp,hd,h1⟩
  obtain ⟨e,ct,he',ed,e1⟩ := (ev.and window).exists
  let x := σ-d-e
  have hx : 1/2≤x := by dsimp [x];linarith
  let w := weight (1+1/log K) x
  obtain ⟨_,hu,hv,sum,pow₂,gain⟩ := power_control ht hk hs he'.le ed.le hx
  have lm : 0≤leftMass A B K T := by
    have lk : 0<log K := by linarith
    have kpos : 0<K := by linarith
    dsimp [leftMass,leftBudget];positivity
  have rm : 0≤rightMass C K T := by
    have kpos : 0<K := hp.trans_le hk
    dsimp [rightMass];positivity
  let H := D*l^2
  have hh : 0<H := by dsimp [H];positivity
  obtain ⟨left,right⟩ := masses K T ht hk hk'
  let P := T^(exponent σ)*l^2
  have qpos : 0≤exponent σ := by unfold exponent; exact div_nonneg (by linarith) (by linarith)
  have tpow : 1≤T^(exponent σ) := Real.one_le_rpow (by linarith) qpos
  have p1 : 1≤P := one_le_mul_of_one_le_of_one_le tpow (by nlinarith)
  have pl : l≤P := by
    apply le_trans (b:=l^2) (by nlinarith)
    exact le_mul_of_one_le_left (sq_nonneg _) tpow
  have mix : (leftMass A B K T)^(leftPower w)*(rightMass C K T)^(rightPower w) ≤ (exp 9*D)*P := calc
    _ ≤ (T*H)^(leftPower w)*H^(rightPower w) := mul_le_mul (rpow_le_rpow lm left hu)
      (rpow_le_rpow rm right hv) (rpow_nonneg rm _) (rpow_nonneg (mul_pos hp hh).le _)
    _ = T^(leftPower w)*H := by
      rw [Real.mul_rpow hp.le hh.le,mul_assoc,← Real.rpow_add hh,sum,Real.rpow_one]
    _ ≤ (exp 9*T^(exponent σ))*H := mul_le_mul_of_nonneg_right gain hh.le
    _ = _ := by dsimp [P,H];ring
  have fct := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2*3^6) pow₂
  rw [Real.rpow_two] at fct
  let m := (leftMass A B K T)^(leftPower w)*(rightMass C K T)^(rightPower w)
  have mp : 0 ≤ m := mul_nonneg (rpow_nonneg lm _) (rpow_nonneg rm _)
  have v := mul_le_mul (mul_le_mul_of_nonneg_left fct (by norm_num : (0:ℝ)≤3)) mix mp (by positivity)
  have bd := boundary_bound ht hk hk' he'.le e1.le hx
  change _≤E*l at bd
  change 2*π*((σ-x)*(zeroCount σ T:ℝ)) ≤ (2+3*(2*3^6:ℝ)^(order w)*m)+
    (2/log 2+1)+(2*log (100*(10+(T+e))^6*(1+(X:ℝ))^2)/log (30/29)+3)*π*(4-x) at ct
  rw [show 1+(X:ℝ)=K by dsimp [K];ring] at ct
  have coeff : d≤2*π*(σ-x)  := by
    calc
      d ≤ σ-x := by dsimp [x];linarith only [he']
      _ ≤ _ := le_mul_of_one_le_left (by dsimp [x];linarith only [he',dd]) (by linarith only [pi_gt_three])
  have low := mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg (α:=ℝ) (zeroCount σ T))
  have fin : d*(zeroCount σ T:ℝ)≤F*P := by
    dsimp only [F]
    change 3*(2*3^6:ℝ)^(order w)*m≤_ at v
    rw [mul_assoc] at low
    rw [add_assoc (2+3*(2*3^6:ℝ)^(order w)*m)] at ct
    apply (low.trans ct).trans
    have cb := bd.trans (mul_le_mul_of_nonneg_left pl ep.le)
    have two : 2≤2*P := by linarith only [p1]
    exact (add_le_add (add_le_add two v) cb).trans_eq (by ring)
  have key := mul_le_mul_of_nonneg_right fin hlog.le
  have eq : d*(zeroCount σ T:ℝ)*l=(zeroCount σ T:ℝ) := by dsimp [d];field_simp
  rw [eq] at key
  apply key.trans_eq; dsimp [P,l];ring
end InghamFinish
