import LeftEdge
noncomputable section
set_option autoImplicit false
open Complex MeasureTheory Set Salt.MR
namespace ShortPrimes

/-- Horizontal-edge integral at either sign of the chosen height. -/
theorem horizontal_edge_bound {x y T t M : ℝ} (ht : 2≤T) (hx : T≤x)
    (hy : x≤y) (hu : y≤2*x) (height : T≤|t|) (hm : 0≤M)
    (H : ∀ v ∈ Icc (-(1/2):ℝ) (1+1/Real.log x),
      ‖logDeriv riemannZeta ((v:ℂ)+(t:ℂ)*I)‖≤M) :
    ‖HIntegral (fun s => -(weight x y s)*logDeriv riemannZeta s)
      (-(1/2)) (1+1/Real.log x) t‖ ≤
        (4*Real.exp 2)*x*M/(T*Real.log x) := by
  let a : ℝ := -(1/2)
  let c : ℝ := 1+1/Real.log x
  have xp : 0<x := by linarith
  have yp : 0<y := by linarith
  have tp : 0<T := by linarith
  have lp := Real.log_pos (by linarith : 1<x)
  have ac : a≤c := by dsimp [a,c]; linarith [one_div_pos.mpr lp]
  let s := fun v : ℝ => (v:ℂ)+(t:ℂ)*I
  have pt (v : ℝ) (hv : v ∈ Ioc a c) :
      ‖-(weight x y (s v))*logDeriv riemannZeta (s v)‖ ≤
        (M/T)*(y^v+x^v) := by
    have den : T≤‖s v‖ := height.trans (by simpa [s] using abs_im_le_norm (s v))
    have pow (u : ℝ) (up : 0<u) : ‖(u:ℂ)^(s v)‖=u^v := by
      rw [norm_cpow_eq_rpow_re_of_pos up]; simp [s]
    have num := norm_sub_le ((y:ℂ)^(s v)) ((x:ℂ)^(s v))
    rw [pow y yp,pow x xp] at num
    have w : ‖weight x y (s v)‖≤(y^v+x^v)/T := by
      rw [weight,norm_div]
      exact div_le_div₀ (by positivity) num tp den
    rw [norm_mul,norm_neg]
    exact (mul_le_mul w (H v ⟨hv.1.le,hv.2⟩) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have cp (u : ℝ) (up : 0<u) : Continuous (fun v : ℝ => u^v) := by
    simp_rw [Real.rpow_def_of_pos up]; fun_prop
  have single (u : ℝ) (h : x≤u) (b : u≤2*x) :
      (∫ v in a..c, u^v) ≤ ((2*Real.exp 2)*x)/Real.log x := by
    have up : 0<u := by linarith
    have l := Real.log_le_log xp h
    rw [integral_rpow_base up (by linarith)]
    apply (div_le_div₀ (by positivity : 0≤(2*Real.exp 2)*x) (le_refl _) lp l) |>.trans' 
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact (sub_le_self _ (Real.rpow_nonneg up.le _)).trans (upper_power (ht.trans hx) h b)
  unfold HIntegral
  apply (intervalIntegral.norm_integral_le_of_norm_le ac (ae_of_all _ pt)
    ((continuous_const.mul ((cp y yp).add (cp x xp))).intervalIntegrable ..)).trans
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((cp y yp).intervalIntegrable ..) ((cp x xp).intervalIntegrable ..)]
  exact (mul_le_mul_of_nonneg_left (add_le_add (single y hy hu) (single x le_rfl (by linarith)))
    (div_nonneg hm tp.le)).trans_eq (by ring)
end ShortPrimes
