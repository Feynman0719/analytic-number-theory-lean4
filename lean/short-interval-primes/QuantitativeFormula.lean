import StripLog
import HorizontalEdge
noncomputable section
set_option autoImplicit false
open Complex Set
namespace ShortPrimes

/-- Uniform logarithmic-derivative bound on both horizontal edges, at a single
height chosen before the endpoints. -/
theorem good_horizontal_lines :
    ∃ C : ℝ, 0<C ∧ ∀ T : ℝ, 2≤T → ∃ U ∈ Ioo T (2*T),
    (∀ p : ℂ, riemannZeta p=0 → |p.im|≠U) ∧
    ∀ s : ℂ, -(1/2) ≤ s.re → s.re≤3 → |s.im|=U →
      ‖logDeriv riemannZeta s‖ ≤ C*(Real.log (3*T))^2 := by
  obtain ⟨G,hG,g⟩ := separated_common_height
  obtain ⟨B,hB,b⟩ := whole_strip_log
  refine ⟨8*B*(1+3*G),by positivity,?_⟩
  intro T ht
  obtain ⟨U,m,gap⟩ := g T ht
  let l := Real.log (3*T)
  have l1 : 1≤l := by
    have a := Real.log_le_log (by norm_num : (0:ℝ)<2*2) (by linarith : 2*2≤3*T)
    rw [Real.log_mul (by norm_num) (by norm_num)] at a
    dsimp [l]; linarith [Real.log_two_gt_d9]
  let D := 4*(1+3*G*l)
  have d1 : 1≤D := by dsimp [D]; nlinarith [mul_nonneg hG.le (by linarith : 0≤l)]
  have dp : 0<D := by linarith
  refine ⟨U,m,?_,?_⟩
  · intro p z eq
    have h := gap p z
    rw [eq,sub_self,abs_zero] at h
    exact (one_div_pos.mpr dp).not_ge h
  intro s lo hi si
  have H := b s (1/D) lo hi (by linarith [m.1]) (one_div_pos.mpr dp)
    ((div_le_iff₀ dp).mpr (by linarith)) (fun p hz => by rw [si]; exact gap p hz)
  rw [si, div_div_eq_mul_div,div_one] at H
  have inc : 1+Real.log (U+2)≤2*l := by
    have k := Real.log_le_log (by linarith [m.1] : 0<U+2) (by linarith [m.2] : U+2≤3*T)
    linarith
  have Dcap : D≤4*(1+3*G)*l := by dsimp [D]; nlinarith
  apply H.trans
  have pos := Real.log_nonneg (by linarith [m.1] : 1≤U+2)
  have both := mul_le_mul (mul_le_mul_of_nonneg_left inc hB.le) Dcap dp.le (by positivity : 0≤B*(2*l))
  nlinarith only [both]

/-- The quantitative common-height truncated Perron explicit formula, including
both real-endpoint errors and analytic multiplicities. -/
theorem truncated_explicit_formula : TruncatedExplicitFormula := by
  obtain ⟨B,hB,b⟩ := good_horizontal_lines
  obtain ⟨D,hD,left⟩ := left_edge_bound
  obtain ⟨A,hA,arith⟩ := arithmetic_remainder_bound
  let K := 32*Real.exp 2*B
  have kp : 0<K := by dsimp [K]; positivity
  have sn : scale≠0 := by simp [scale,Real.pi_ne_zero]
  have sp := norm_pos_iff.mpr sn
  refine ⟨(2*K+D+A)/‖scale‖,by positivity,?_⟩
  intro T ht
  obtain ⟨U,hu,clear,horiz⟩ := b T ht
  refine ⟨U,⟨hu.1.le,hu.2.le⟩,fun p _ _ => clear p,?_⟩
  intro x h hx hh hhx
  let L := Real.log (x*T)
  let c := 1+1/Real.log x
  let R := x*L^2/T
  have xp : 0<x := by linarith
  have tp : 0<T := by linarith
  have up : 0<U := by linarith [hu.1]
  have lx := Real.log_le_log (by norm_num : (0:ℝ)<2) (ht.trans hx)
  have l2 := Real.log_two_gt_d9
  have lp : 0<Real.log x := by linarith
  have c1 : 1<c := by dsimp [c]; linarith [one_div_pos.mpr lp]
  have c3 : c≤3 := by dsimp [c]; have : 1/Real.log x≤2 := (div_le_iff₀ lp).mpr (by linarith); linarith
  have Lp : 0<L := Real.log_pos (by nlinarith [mul_le_mul ht (ht.trans hx) (by norm_num : (0:ℝ)≤2) tp.le,mul_comm x T])
  have l3 : Real.log (3*T)≤2*L := by
    have l := Real.log_le_log (by positivity : 0<3*T) (show 3*T≤(x*T)^2 by
      have ax : 4≤x*T := by nlinarith [mul_le_mul (ht.trans hx) ht (by norm_num : (0:ℝ)≤2) xp.le]
      nlinarith [mul_nonneg tp.le (show 0≤x-2 by linarith),mul_nonneg (by linarith : 0≤x*T-4) (mul_nonneg xp.le tp.le)])
    rwa [Real.log_pow] at l
  have pos3 := Real.log_nonneg (by linarith : 1≤3*T)
  have line (t : ℝ) (he : |t|=U) :
      ‖HIntegral (fun s => -(weight x (x+h) s)*logDeriv riemannZeta s)
        (-(1/2)) c t‖ ≤ K*R := by
    have H := horizontal_edge_bound ht hx (show x≤x+h by linarith) (show x+h≤2*x by linarith)
      (by rw [he]; exact hu.1.le) (show 0≤B*(Real.log (3*T))^2 by positivity)
      (fun v hv => horiz _ (by simpa using hv.1) (by simpa using hv.2.trans c3) (by simpa using he))
    apply H.trans
    change _≤(32*Real.exp 2*B)*(x*L^2/T)
    rw [div_le_iff₀ (mul_pos tp lp)]
    have e0 := Real.exp_pos 2
    have bnd : (Real.log (3*T))^2≤4*L^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr l3) (by linarith : 0≤2*L+Real.log (3*T))]
    field_simp [tp.ne']
    nlinarith [mul_nonneg (sq_nonneg L) (by linarith : 0≤2*Real.log x-1)]
  have top := line U (abs_of_pos up)
  have bot := line (-U) (by simp [abs_of_pos up])
  have side := left x (x+h) T U ht hx (by linarith) up.le hu.2.le
  have ed : ‖edgeRemainder x (x+h) c U‖≤2*K*R+D*(Real.log x)^2 := by
    unfold edgeRemainder
    apply (norm_add_le ..).trans
    exact (add_le_add ((norm_sub_le ..).trans (add_le_add top bot)) side).trans_eq (by ring)
  obtain ⟨summ,ar⟩ := arith x h T U ht hx hh hhx hu.1.le hu.2.le
  have rem := (norm_tsum_le_tsum_norm summ).trans ar
  have eq := explicit_with_remainders xp (add_pos xp hh) c1 up (fun p _ _ => clear p)
  push_cast
  rw [eq]
  simp only [Complex.ofReal_add] 
  rw [show ∀ a b z E : ℂ, a+b-a-z+E-(b-z)=E by intros; ring,norm_div]
  apply (div_le_div_of_nonneg_right ((norm_add_le ..).trans (add_le_add ed rem)) sp.le).trans
  change (2*K*R+D*Real.log x^2+A*x*L^2/T)/‖scale‖ ≤ (2*K+D+A)/‖scale‖*(R+Real.log x^2)
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right sp]
  have rp : 0≤R := by dsimp [R]; positivity
  have id : A*x*L^2/T=A*R := by dsimp [R]; ring
  rw [id]
  nlinarith [mul_nonneg hD.le rp,mul_nonneg kp.le (sq_nonneg (Real.log x)),mul_nonneg hA.le (sq_nonneg (Real.log x))]
end ShortPrimes
