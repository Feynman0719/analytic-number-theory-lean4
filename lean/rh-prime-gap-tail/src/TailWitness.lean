import TailGrid
import TailProfile
import BoundPrimal
open MeasureTheory Real Set
namespace PrimeTail
noncomputable section
def pairG (a z x : ℝ) := green a (x-z)+green a (x+z)
def raw (a h : ℝ) (c : List ℤ) (n : ℕ) (x : ℝ) :=
  weighted c (fun k => pairG a (k*h) x) n

theorem raw_cons (a h : ℝ) (b : ℤ) (c : List ℤ) (n : ℕ) (x : ℝ) :
    raw a h (b::c) n x = b*pairG a (n*h) x + raw a h c (n+1) x := rfl

theorem raw_even (a h : ℝ) (c : List ℤ) (n : ℕ) (x : ℝ) :
    raw a h c n (-x) = raw a h c n x := by
  induction c generalizing n with
  | nil => rfl
  | cons b c ih =>
    rw [raw_cons,raw_cons,ih]
    have he : pairG a (n*h) (-x) = pairG a (n*h) x := by
      simp only [pairG,green,show -x-n*h = -(x+n*h) by ring,
        show -x+n*h = -(x-n*h) by ring,abs_neg]
      ring
    rw [he]

theorem raw_continuous (a h : ℝ) (c : List ℤ) (n : ℕ) : Continuous (raw a h c n) := by
  induction c generalizing n with
  | nil => exact continuous_const
  | cons b c ih =>
    simp_rw [show raw a h (b::c) n = fun x => b*pairG a (n*h) x + raw a h c (n+1) x from rfl]
    apply Continuous.add _ (ih _)
    unfold pairG green
    fun_prop

theorem raw_integrable {a : ℝ} (ha : 0<a) (h : ℝ) (c : List ℤ) (n : ℕ) :
    Integrable (raw a h c n) := by
  induction c generalizing n with
  | nil => exact integrable_zero _ _ _
  | cons b c ih =>
    apply Integrable.add _ (ih _)
    exact (((green_integrable ha).comp_sub_right _).add
      ((green_integrable ha).comp_add_right _)).const_mul _

theorem angular_add {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    angular (fun x => f x+g x) t = angular f t + angular g t := by
  simp only [angular,Complex.ofReal_add,mul_add]
  exact integral_add (phase_integrable hf _) (phase_integrable hg _)

theorem angular_mul (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    angular (fun x => c*f x) t = c*angular f t := by
  unfold angular
  rw [← integral_const_mul]
  congr 1
  funext x
  push_cast
  ring

theorem angular_pairG {a : ℝ} (ha : 0<a) (z t : ℝ) :
    angular (pairG a z) t = 2*(Real.cos (t*z):ℂ)*(2*a/(a^2+t^2):ℝ) := by
  change angular (fun u => green a (u-z) + green a (u+z)) t = _
  rw [angular_add ((green_integrable ha).comp_sub_right _)
    ((green_integrable ha).comp_add_right _)]
  simp_rw [← sub_neg_eq_add _ z]
  rw [angular_translate,angular_translate,angular_green ha,← add_mul]
  congr 1
  unfold phase
  have h1 : -(t:ℂ)*z = -((t*z:ℝ):ℂ) := by push_cast; ring
  have h2 : -(t:ℂ)*((-z:ℝ):ℂ) = ((t*z:ℝ):ℂ) := by push_cast; ring
  rw [h1,h2,Complex.exp_mul_I,Complex.exp_mul_I]
  simp [Complex.ofReal_cos]
  ring

theorem angular_raw {a : ℝ} (ha : 0<a) (h : ℝ) (c : List ℤ) (n : ℕ) (t : ℝ) :
    angular (raw a h c n) t = 2*(trigSum c (t*h) n : ℂ)*(2*a/(a^2+t^2):ℝ) := by
  induction c generalizing n with
  | nil => simp [raw,weighted,trigSum,angular]
  | cons b c ih =>
    change angular (fun x => (b:ℝ)*pairG a (n*h) x + raw a h c (n+1) x) t = _
    rw [angular_add _ (raw_integrable ha _ _ _),angular_mul,angular_pairG ha,ih]
    · simp only [trigSum,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast]
      rw [show t*(n*h) = n*(t*h) by ring]
      ring
    · exact (((green_integrable ha).comp_sub_right _).add
        ((green_integrable ha).comp_add_right _)).const_mul _

def witness (x : ℝ) := (1/(2*10000000000)) *
  raw primalA (step primalA primalR) primalTrig 0 x

theorem witness_cost (t : ℝ) : (6+t^2)*‖angular witness t‖ ≤ 7.44969616587 := by
  have ha : 0<primalA := by norm_num [primalA]
  have hden : 0 < primalA^2+t^2 := by positivity
  unfold witness
  rw [angular_mul,angular_raw ha]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have he : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [he,abs_of_nonneg (by norm_num : 0 ≤ (1:ℝ)/(2*10000000000)),
    abs_of_nonneg (by positivity : 0 ≤ 2*primalA/(primalA^2+t^2))]
  have hb := primal_spectrum (t*step primalA primalR)
  field_simp
  unfold primalA at *
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hb)]

end
end PrimeTail
