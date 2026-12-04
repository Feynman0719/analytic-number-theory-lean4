import TailPoly
open W8Bernstein
namespace PrimeTail.Packed

def val (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | c::cs => c+x*val x cs

def size : List ℤ → ℤ
  | [] => 0
  | c::cs => |c|+size cs

theorem size_nonneg (cs : List ℤ) : 0 ≤ size cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact add_nonneg (abs_nonneg _) ih

theorem val_add (x : ℤ) (p q : List ℤ) : val x (add p q) = val x p + val x q := by
  induction p generalizing q with
  | nil => simp [add,val]
  | cons c cs ih => cases q <;> simp [add,val,ih]; ring

theorem size_add (p q : List ℤ) : size (add p q) ≤ size p + size q := by
  induction p generalizing q with
  | nil => simp [add,size]
  | cons c cs ih =>
    cases q with
    | nil => simp [add,size]
    | cons b bs =>
      simp only [add,size]
      linarith [abs_add_le c b,ih bs]

theorem val_scale (x k : ℤ) (p : List ℤ) : val x (scale k p) = k * val x p := by
  induction p with
  | nil => simp [scale,val]
  | cons c cs ih => change k*c + x*val x (scale k cs) = k*(c+x*val x cs); rw [ih]; ring

theorem size_scale (k : ℤ) (p : List ℤ) : size (scale k p) = |k| *size p := by
  induction p with
  | nil => simp [scale,size]
  | cons c cs ih => change |k*c|+size (scale k cs) = |k| *(|c|+size cs); rw [ih,abs_mul]; ring

theorem val_lin (x a b : ℤ) (p : List ℤ) : val x (mulLinear a b p) = (a+b*x)*val x p := by
  rw [mulLinear,val_add,val_scale]; simp only [val,zero_add,val_scale]; ring

theorem size_lin (a b : ℤ) (p : List ℤ) : size (mulLinear a b p) ≤ (|a|+|b|)*size p := by
  apply (size_add _ _).trans
  simp [size,size_scale,add_mul]

def hom (x y : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0,1)
  | c::cs =>
    let (v,d) := hom x y cs
    (c*y*d+x*v,y*d)

theorem hom_val (x a b d : ℤ) (p : List ℤ) :
    val x (transform a b d d p).1 = (hom (a+b*x) (d+d*x) p).1 ∧
    val x (transform a b d d p).2 = (hom (a+b*x) (d+d*x) p).2 := by
  induction p with
  | nil => simp [hom,transform,val]
  | cons c cs ih =>
    simp only [hom,transform,val_add,val_scale,val_lin,ih.1,ih.2]
    ring_nf
    simp

theorem transform_size (a b d k : ℤ) (hk : 0 ≤ k) (hab : |a|+|b| ≤ k) (hd : |d|+|d| ≤ k)
    (cs : List ℤ) :
    size (transform a b d d cs).1 ≤ (size cs)*k^cs.length ∧
    size (transform a b d d cs).2 ≤ k^cs.length := by
  induction cs with
  | nil => simp [transform,size]
  | cons c cs ih =>
    let N := (transform a b d d cs).1
    let D := (transform a b d d cs).2
    have hn : size (mulLinear a b N) ≤ k*(size cs*k^cs.length) :=
      (size_lin a b N).trans (mul_le_mul hab ih.1 (size_nonneg _) hk)
    have hden : size (mulLinear d d D) ≤ k*k^cs.length :=
      (size_lin d d D).trans (mul_le_mul hd ih.2 (size_nonneg _) hk)
    refine ⟨?_,by simpa [transform,D,pow_succ,mul_comm] using hden⟩
    apply (size_add _ _).trans
    rw [size_scale]
    apply (add_le_add (mul_le_mul_of_nonneg_left hden (abs_nonneg c)) hn).trans
    simp only [size,List.length_cons,pow_succ]
    exact le_of_eq (by ring)

/-- A balanced radix expansion of an integral polynomial, checked at one integer. -/
def good (base : ℤ) : ℕ → ℤ → Bool
  | 0,_ => true
  | n+1,v => decide (2*(v%base)<base) && good base n (v/base)

theorem good_correct {base : ℤ} (hb : 0 < base) (p : List ℤ) {n : ℕ}
    (hn : p.length ≤ n) (hs : 2*size p < base) (hg : good base n (val base p) = true) :
    p.all (fun c => decide (0 ≤ c)) = true := by
  induction p generalizing n with
  | nil => simp
  | cons c cs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at hn
      change (decide (2*((c+base*val base cs)%base) < base) &&
        good base n ((c+base*val base cs)/base)) = true at hg
      rw [Bool.and_eq_true,decide_eq_true_eq] at hg
      have hmod : (c+base*val base cs)%base = c%base := by simp
      rw [hmod] at hg
      change 2*(|c|+size cs) < base at hs
      have hsize := size_nonneg cs
      have hc : 0 ≤ c := by
        by_contra! h
        have he : c%base = c+base := by
          calc
            c%base = (c+base)%base := by simp
            _ = c+base := Int.emod_eq_of_lt (by have := neg_abs_le c; omega) (by omega)
        rw [he] at hg
        have hh := le_abs_self (-c)
        rw [abs_neg] at hh
        omega
      have hlt : c < base := by have := le_abs_self c; omega
      have he : (c+base*val base cs)/base = val base cs := by
        rw [Int.add_mul_ediv_left _ _ hb.ne',Int.ediv_eq_zero_of_lt hc hlt,zero_add]
      rw [he] at hg
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨hc,ih hn (by have := abs_nonneg c; omega) hg.2⟩
end PrimeTail.Packed
