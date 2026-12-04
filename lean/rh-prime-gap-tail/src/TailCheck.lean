import TailPacked
namespace PrimeTail.Packed
open W8Bernstein

theorem length_add (p q : List ℤ) : (add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons c cs ih => cases q <;> simp [add,ih]

theorem length_lin (a b : ℤ) (p : List ℤ) : (mulLinear a b p).length = p.length+1 := by
  simp [mulLinear,length_add,scale]

theorem transform_length (a b d : ℤ) (p : List ℤ) :
    (transform a b d d p).1.length ≤ p.length+1 ∧ (transform a b d d p).2.length = p.length+1 := by
  induction p with
  | nil => simp [transform]
  | cons c cs ih =>
    simp [transform,length_add,length_lin,scale,ih.2,ih.1]

def check (a b d base : ℤ) (p : List ℤ) :=
  good base (p.length+1) (hom (a+b*base) (d+d*base) p).1

theorem nonnegative_interval {p : List ℤ} (a b d base : ℤ) (hd : 0 < d)
    (hab : |a|+|b| ≤ 2*d) (hsize : 2*size p*(2*d)^p.length < base)
    (h : check a b d base p = true) {x : ℝ} (hl : a ≤ x*d) (hr : x*d < b) :
    0 ≤ eval p x := by
  have hs := (transform_size a b d (2*d) (by omega) hab (by rw [abs_of_pos hd]; omega) p).1
  have hb : 0 < base := by
    have := mul_nonneg (mul_nonneg (by decide : (0:ℤ) ≤ 2) (size_nonneg p))
      (pow_nonneg (show 0 ≤ 2*d by omega) p.length)
    omega
  unfold check at h
  rw [← (hom_val base a b d p).1] at h
  have hg := good_correct hb _ (transform_length a b d p).1
    (show 2*size (transform a b d d p).1 < base by linarith) h
  let u := (x*d-a)/(b-x*d)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hden := sub_pos.mpr hr
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hl) hden.le
  have hratio : (a:ℝ)+b*u = x*(d+d*u) := by dsimp [u]; field_simp; ring
  have ht := transform_correct a b d d p u x
    (add_pos_of_pos_of_nonneg hd' (mul_nonneg hd'.le hu)) hratio
  have hn := eval_nonneg hg hu
  rw [ht.2] at hn
  exact nonneg_of_mul_nonneg_right hn ht.1

end PrimeTail.Packed
