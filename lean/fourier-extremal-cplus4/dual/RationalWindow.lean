import Mathlib.Tactic
namespace SplineGap.Dual
theorem quotientError {a q d h b c M : ℤ} (hq : 0<q) (hh : 0<h) (hc : 0<c) (hm : 0<M)
    (e : |a*h*c^2-q*d*b^2| *M ≤ q*h*c^2) :
    |(a:ℝ)/q - (d:ℝ)/h*((b:ℝ)/c)^2| ≤ 1/(M:ℝ) := by
  have qpos : (0:ℝ)<q := by exact_mod_cast hq
  have hpos : (0:ℝ)<h := by exact_mod_cast hh
  have cpos : (0:ℝ)<c := by exact_mod_cast hc
  have mpos : (0:ℝ)<M := by exact_mod_cast hm
  have ed : |(a:ℝ)*h*c^2-q*d*b^2| *M≤q*h*c^2 := by exact_mod_cast e
  rw [show (a:ℝ)/q-d/h*(b/c)^2=(a*h*c^2-q*d*b^2)/(q*h*c^2) by field_simp,
    abs_div,abs_of_pos (mul_pos (mul_pos qpos hpos) (sq_pos_of_pos cpos)),div_le_div_iff₀ (by positivity) mpos,one_mul]
  exact ed
theorem quotientEnvelope {a b z H ε : ℤ} (hb : 0<b) (hH : 0<H) (he : 0<ε)
    (e : a*(|z| *ε+H)*5319 < b*H*ε*6250) :
    ((a:ℝ)/b)*(|(z:ℝ)/H|+1/(ε:ℝ)) < 6250/5319 := by
  have hp : (0:ℝ)<b := by exact_mod_cast hb
  have hp' : (0:ℝ)<H := by exact_mod_cast hH
  have hp'' : (0:ℝ)<ε := by exact_mod_cast he
  have ed : (a:ℝ)*(|(z:ℝ)| *ε+H)*5319 < b*H*ε*6250 := by exact_mod_cast e
  rw [abs_div,abs_of_pos hp',show (a:ℝ)/b*(|(z:ℝ)| /H+1/ε)=a*(|(z:ℝ)| *ε+H)/(b*H*ε) by field_simp]
  apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2
  linarith
end SplineGap.Dual
