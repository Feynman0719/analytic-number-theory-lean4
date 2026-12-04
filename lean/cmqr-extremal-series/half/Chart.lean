import ZPoly
open SplineGap
namespace CMQR
def linZ (l r : ℤ) (p : List ℤ) :=
  zadd (zmulC l p) (0::zmulC r p)
theorem linZSpec (l r : ℤ) (p : List ℤ) (x : ℝ) :
    zval (linZ l r p) x = (l+r*x)*zval p x := by
  simp [linZ,zaddSpec,zmulCSpec,zval]; ring

def chart (l r b : ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([],[1])
  | c::p => let (num,den) := chart l r b p
            let d := linZ b b den
            (zadd (zmulC c d) (linZ l r num),d)

theorem chartSpec (l r b : ℤ) (p : List ℤ) (x : ℝ) (hb : 0<(b:ℝ)+b*x) :
    zval (chart l r b p).1 x = zval p ((l+r*x)/(b+b*x))*zval (chart l r b p).2 x ∧
    0<zval (chart l r b p).2 x := by
  induction p with
  | nil => simp [chart,zval]
  | cons c p ih =>
    simp only [chart,zaddSpec,zmulCSpec,linZSpec,zval]
    constructor
    · rw [ih.1]
      have alg (c a d y w : ℝ) (hd : d≠0) : c*(d*w)+a*(y*w)=(c+(a/d)*y)*(d*w) := by field_simp
      exact alg _ _ _ _ _ hb.ne'
    · exact mul_pos hb ih.2

theorem positiveCoeffs (p : List ℤ) (ok : p.all (fun i => decide (0 ≤ i)) = true)
    {x : ℝ} (hx : 0≤x) : 0≤zval p x := by
  induction p with
  | nil => simp [zval]
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact add_nonneg (by exact_mod_cast ok.1) (mul_nonneg hx (ih ok.2))

theorem chartSound (p : List ℤ) (l r b : ℤ) (hb : 0<b)
    (ok : (chart l r b p).1.all (fun i => decide (0 ≤ i))=true)
    (u : ℝ) (hl : l≤u*b) (hr : u*b<r) : 0≤zval p u := by
  let x := (u*b-l)/(r-u*b)
  have hx : 0≤x := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)
  have b0 : (0:ℝ)<b := by exact_mod_cast hb
  have hden : 0<(b:ℝ)+b*x := by positivity
  have hxu : (l+r*x)/(b+b*x)=u := by
    apply (div_eq_iff hden.ne').2
    dsimp [x]; field_simp [sub_ne_zero.mpr hr.ne']; ring
  have h := chartSpec l r b p x hden
  rw [hxu] at h
  have pos := positiveCoeffs _ ok hx
  rw [h.1] at pos
  exact nonneg_of_mul_nonneg_left pos h.2
end CMQR
