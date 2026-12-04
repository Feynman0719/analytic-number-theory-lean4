module

public import W10GridSound

@[expose] public section

open W10DualFixedPoint
namespace W10GridSound
noncomputable section

/-- The integer checks on both rows allow a signed knot transform.
Multiplication by the interval upper endpoint is needed only for negative knots. -/
theorem signed_certificate {a v a₀ v₀ t f D b : ℝ}
    (ha : a₀ ≤ a) (hv : v₀ ≤ v) (ht : 0 ≤ t) (_hf : 0 ≤ f)
    (hd : 0 < D) (htf : t*D ≤ f)
    (h1 : b < a₀) (h2 : b*D < a₀*D + min v₀ 0*f) :
    b < a ∧ b < a+t*v := by
  refine ⟨h1.trans_le ha, ?_⟩
  have hc : min v₀ 0 * f ≤ min v₀ 0 * (t*D) :=
    mul_le_mul_of_nonpos_left htf (min_le_right _ _)
  have hk : min v₀ 0*(t*D) ≤ v*(t*D) :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hv) (mul_nonneg ht hd.le)
  apply (lt_of_mul_lt_mul_right (a:=D) (b:=b) (c:=a+t*v) ?_ hd.le)
  calc
    b*D < a₀*D+min v₀ 0*f := h2
    _ ≤ a*D+v*(t*D) := add_le_add (mul_le_mul_of_nonneg_right ha hd.le) (hc.trans hk)
    _ = (a+t*v)*D := by ring

def fnum (n : ℕ) (z : ℤ) : ℤ := 2*(scale-z+err)*((n:ℤ)*piDen)^2
def fden (r s : ℕ) : ℤ := (s:ℤ)*scale*(2*(r:ℤ)*piFloor)^2

/-- Read an encoded decision through an explicit equation. The Decidable
argument is taken from that equation, rather than reconstructed for a
second, definitionally equal presentation of the integer tests. -/
private theorem read_certified_decision {P : Prop} {b : Bool} {d : Decidable P}
    (encoding : b = @decide P d) (h : b = true) : P :=
  @of_decide_eq_true P d (encoding.symm.trans h)

/-- Extract the four integer certificate facts without any real casts or
trigonometric reductions. The original finiteMargin definition is unchanged. -/
theorem margin_integer_components (n r s den : ℕ) (a v : Array ℕ) (c : Array ℤ)
    (h : finiteMargin n s den a v c r = true) :
    0 < fden r s ∧ 0 ≤ fnum n c[r]! ∧
    1*(den:ℤ)*scale < 10^8*dotLower n r a c n ∧
    1*(den:ℤ)*scale*fden r s <
      10^8*(dotLower n r a c n*fden r s + min (dotLower n r v c n) 0*fnum n c[r]!) := by
  have facts := read_certified_decision (finiteMargin.eq_def n s den a v c r) h
  simpa only [fden, fnum] using facts

/-- Abstract real rescaling. Ring normalization sees only real parameters,
not the grid, recursive dot products, or the fixed-point scale. -/
theorem margin_scaled_core {a v a₀ v₀ t f D b S : ℝ}
    (hS : 0 < S) (ha : a₀ ≤ S*a) (hv : v₀ ≤ S*v)
    (ht : 0 ≤ t) (hf : 0 ≤ f) (hd : 0 < D) (htf : t*D ≤ f)
    (h1 : b*S < a₀) (h2 : b*S*D < a₀*D + min v₀ 0*f) :
    b < a ∧ b < a+t*v := by
  have hR := signed_certificate ha hv ht hf hd htf (b:=b*S) h1 h2
  constructor
  · apply lt_of_mul_lt_mul_left (a:=S) _ hS.le
    calc
      S*b = b*S := mul_comm _ _
      _ < S*a := hR.1
  · apply lt_of_mul_lt_mul_left (a:=S) _ hS.le
    calc
      S*b = b*S := mul_comm _ _
      _ < S*a+t*(S*v) := hR.2
      _ = S*(a+t*v) := by ring

/-- The cast and rational threshold arithmetic are proved for arbitrary
integer parameters before any concrete certificate expressions are supplied. -/
theorem margin_from_integer (den : ℕ) (S A V D F : ℤ) {a v t : ℝ}
    (hS : 0 < (S:ℝ)) (ha : (A:ℝ) ≤ (S:ℝ)*a) (hv : (V:ℝ) ≤ (S:ℝ)*v)
    (ht : 0 ≤ t) (hfac : t*(D:ℝ) ≤ (F:ℝ))
    (hd : 0 < D) (hf : 0 ≤ F)
    (hA : 1*(den:ℤ)*S < 10^8*A)
    (hB : 1*(den:ℤ)*S*D < 10^8*(A*D + min V 0*F)) :
    1*(den:ℝ)/10^8 < a ∧ 1*(den:ℝ)/10^8 < a+t*v := by
  have h₁ : 1*(den:ℝ)*(S:ℝ) < 10^8*(A:ℝ) := by exact_mod_cast hA
  have h₂ : 1*(den:ℝ)*(S:ℝ)*(D:ℝ) <
      10^8*((A:ℝ)*(D:ℝ)+min (V:ℝ) 0*(F:ℝ)) := by exact_mod_cast hB
  have hd' : 0 < (D:ℝ) := by exact_mod_cast hd
  have hf' : 0 ≤ (F:ℝ) := by exact_mod_cast hf
  apply margin_scaled_core (b:=1*(den:ℝ)/10^8) hS ha hv ht hf' hd' hfac
  · linarith only [h₁]
  · linarith only [h₂]

/-- Prove positivity of the concrete scale once, outside the abstract bridge. -/
theorem margin_scale_positive : 0 < (scale:ℝ) := by norm_num [scale]

theorem margin_real (n r s den : ℕ) (hn : 0<n) (a v : Array ℕ) (c : Array ℤ)
    (hc : ∀ j, 2*j ≤ n → (c[j]! : ℝ) - (err:ℝ) ≤ (scale:ℝ)*Real.cos (phase n j))
    {t : ℝ} (ht : 0≤t) (hfac : t*(fden r s:ℝ) ≤ (fnum n c[r]! : ℝ))
    (h : finiteMargin n s den a v c r = true) :
    1*(den:ℝ)/10^8 < realDot n r a n ∧
    1*(den:ℝ)/10^8 < realDot n r a n + t*realDot n r v n := by
  obtain ⟨hd,hf,hA,hB⟩ := margin_integer_components n r s den a v c h
  exact margin_from_integer den scale (dotLower n r a c n) (dotLower n r v c n)
    (fden r s) (fnum n c[r]!) margin_scale_positive
    (lower_dot n r hn a c hc n) (lower_dot n r hn v c hc n)
    ht hfac hd hf hA hB

end
end W10GridSound
