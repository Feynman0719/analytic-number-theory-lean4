import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open MeasureTheory Set Real
noncomputable section
set_option maxRecDepth 16000
namespace SplineGap
def digits : List ℤ := [691955037601880, 691172963231357, 688827370887054, 684919969524906, 679453080371374, 672429116204740, 663850304109930, 653718904131008, 642038000360318, 628812668073296, 614051032077732, 597764536909062, 579966759195555, 560670385068882, 539882564502038, 517599658014437, 493803225041994, 468459709925049, 441526393361493, 412965591382076, 382767730224901, 350981916903739, 317750282962556, 283340211728903, 248167177829607, 212800894759494, 177949122139892, 144416799573723, 113042679902176, 84620462612933, 59815472291758, 39090113235713, 22650930580627, 10426986811408, 2083964551682, -2927967614108, -5300560293498, -5780642201496, -5084403239560, -3826162270338, -2471407207561, -1318653448657, -508963408552, -57026499247, 105515231811, 84764929471, -13748187652, -110514143832, -162663307803, -161579360501, -121993267152, -68086789266, -21508255615, 5646185753, 12164524138, 4665000881, -7418767772, -16366550368, -18627304827, -14849701860, -8189549758, -2100816785, 1301375440, 1764004303, 406190218, -1252097559, -2139006316, -1987787290, -1180475733, -317684043, 179098743, 234522446, 38986079, -155546514, -206420649, -126340506, -15557773, 39975165, 25225262, -17626570, -40597861, -28551372, -116785, 17347148, 11522745, -9072709, -25592305, -24338535, -6755572, 11426996, 11389970, -14110548, -53453826, -83312803, -85846061, -61847522, -28528612, -4563360, 3433971, 1589672, -1039620, -926551, 170794, 321632, -134485, -223865, 15255, 80518, -36020, -63733, 3420, 20409, -8017, -8292, 5727, 1269, -4521, 196, 1660, -1168, -411, 714, -241, -386, 259, -12, -99, 78, -24, -25, 30, -15, -2, -1, 9, -15, 23, -27, 14, -7, 2, -1, 1, -1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def c : ℝ := 8510511196544499 / 10^16
def mHi : ℝ := 15625261073103132433821906973323 / 20000000000000000000000000000000
def tHi : ℝ := 2050055055083805114309670121439 / 100000000000000000000000000000000
def fZero : ℝ := 2800000000000001 / 2800000000000000
def kLo : ℝ := fZero - 4*tHi
theorem digitCount : digits.length = 157 := by decide
theorem digitSum : digits.head! + 2 * digits.tail!.sum = 28000000000000010 := by decide
theorem quotientBounds : 0 < kLo ∧ mHi / kLo < c := by norm_num [kLo,fZero,tHi,mHi,c]

def box : ℝ → ℝ := (Icc (-(1/2)) (1/2 : ℝ)).indicator (fun _ => 1)
def spline : ℕ → ℝ → ℝ
  | 0 => box
  | n+1 => convolution (spline n) box (ContinuousLinearMap.lsmul ℝ ℝ) volume
theorem boxIntegrable : Integrable box := by
  apply (integrable_indicator_iff measurableSet_Icc).2
  exact integrableOn_const (hs := measure_Icc_lt_top.ne)
theorem boxIntegral : ∫ x, box x = 1 := by
  simp [box, integral_indicator measurableSet_Icc]
  ; norm_num
theorem splineIntegrable (n : ℕ) : Integrable (spline n) := by
  induction n with
  | zero => exact boxIntegrable
  | succ n ih => exact ih.integrable_convolution _ boxIntegrable
theorem splineIntegral (n : ℕ) : ∫ x, spline n x = 1 := by
  induction n with
  | zero => exact boxIntegral
  | succ n ih =>
    rw [spline, integral_convolution _ (splineIntegrable n) boxIntegrable, ih, boxIntegral]
    simp
def shift (j : ℝ) (t : ℝ) := spline 13 (28*t-j)
def terms : List (ℤ × ℤ) := digits.zipIdx.flatMap fun (v,i) =>
  if i = 0 then [(0,v)] else [(i,v),(-(i:ℤ),v)]
def weight (a : ℤ × ℤ) (t : ℝ) : ℝ := (a.2:ℝ) / 10^15 * shift a.1 t
def W (t : ℝ) : ℝ := (terms.map (fun a => weight a t)).sum
def F (y : ℝ) : ℝ := ∫ t, W t * cos (2*π*y*t)
def M := ∫ y, |F y|
def T := ∫ t in {t : ℝ | 1 < |t|}, max (W t) 0
def K := F 0 - 4*T
theorem shiftIntegrable (j : ℝ) : Integrable (shift j) := by
  apply (integrable_comp_mul_left_iff (fun x : ℝ => spline 13 (x-j)) (by norm_num : (28:ℝ) ≠ 0)).2
  simpa [sub_eq_add_neg] using (splineIntegrable 13).comp_add_right (-j)
theorem shiftIntegral (j : ℝ) : ∫ t, shift j t = 1/28 := by
  change ∫ t, (fun x => spline 13 (x-j)) (28*t) = _
  rw [Measure.integral_comp_mul_left (fun x : ℝ => spline 13 (x-j))]
  simp [sub_eq_add_neg, integral_add_right_eq_self, splineIntegral]
theorem weightIntegrable (a : ℤ × ℤ) : Integrable (weight a) :=
  (shiftIntegrable _).const_mul _
private theorem termsIntegrable (l : List (ℤ × ℤ)) :
    Integrable (fun t => (l.map (fun a => weight a t)).sum) := by
  induction l with
  | nil => simp
  | cons a l ih => exact (weightIntegrable a).add ih
theorem W_integrable : Integrable W := termsIntegrable terms
theorem tailIntegrable : IntegrableOn (fun t => max (W t) 0) {t : ℝ | 1 < |t|} :=
  (W_integrable.pos_part).integrableOn
private theorem massList (l : List (ℤ × ℤ)) :
    ∫ t, (l.map (fun a => weight a t)).sum = (((l.map Prod.snd).sum : ℤ) : ℝ) / (28*10^15) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    rw [integral_add (weightIntegrable a) (termsIntegrable l), ih]
    simp [weight, integral_const_mul, shiftIntegral]
    ring
theorem F_at_zero : F 0 = fZero := by
  have h : (terms.map Prod.snd).sum = 28000000000000010 := by decide
  have e := massList terms
  rw [h] at e
  norm_num [F,W,fZero] at e ⊢
  exact e
end SplineGap
