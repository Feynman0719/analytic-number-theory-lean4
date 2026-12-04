import Chart
open SplineGap
namespace CMQR
def pack : List ℤ → ℤ → ℤ
  | [],_ => 0
  | c::p,r => c+r*pack p r

theorem packAt (p : List ℤ) (r : ℤ) : zval p (r:ℝ)=(pack p r:ℝ) := by
  induction p with
  | nil => simp [zval,pack]
  | cons a p ih => simp [zval,pack,ih]

theorem sumAdd (p q : List ℤ) : zabsSum (zadd p q) ≤ zabsSum p + zabsSum q := by
  induction p generalizing q with
  | nil => simp [zadd,zabsSum]
  | cons a p ih =>
    cases q with
    | nil => simp [zadd,zabsSum]
    | cons b q =>
      simp only [zadd,zabsSum,List.map_cons,List.sum_cons] at ih ⊢
      have h := Int.natAbs_add_le a b
      have t := ih q
      omega

theorem sumScale (c : ℤ) (p : List ℤ) : zabsSum (zmulC c p)=c.natAbs*zabsSum p := by
  induction p with
  | nil => simp [zabsSum,zmulC]
  | cons a p ih =>
    simp only [zmulC,zabsSum,List.map_cons,List.sum_cons,Int.natAbs_mul,Nat.mul_add] at ih ⊢
    rw [ih]

private theorem sumLin (a b : ℤ) (p : List ℤ) :
    zabsSum (linZ a b p) ≤ (a.natAbs+b.natAbs)*zabsSum p := by
  apply (sumAdd _ _).trans
  simp only [show zabsSum (0::zmulC b p)=zabsSum (zmulC b p) by simp [zabsSum],sumScale,Nat.add_mul]
  rfl

def radixSize (a b d : ℤ) := max (a.natAbs+b.natAbs) (d.natAbs+d.natAbs)

private theorem chartMass (a b d : ℤ) (p : List ℤ) :
    zabsSum (chart a b d p).1 ≤ zabsSum p*(radixSize a b d)^p.length ∧
    zabsSum (chart a b d p).2 ≤ (radixSize a b d)^p.length := by
  induction p with
  | nil => simp [chart,zabsSum]
  | cons c p ih =>
    let m := radixSize a b d
    have hd : zabsSum (linZ d d (chart a b d p).2) ≤ m^(p.length+1) := by
      rw [pow_succ']; exact (sumLin _ _ _).trans (Nat.mul_le_mul (le_max_right _ _) ih.2)
    have hn := (sumLin a b (chart a b d p).1).trans (Nat.mul_le_mul (le_max_left _ (d.natAbs+d.natAbs)) ih.1)
    refine ⟨(sumAdd _ _).trans ?_,hd⟩
    rw [sumScale]; apply (Nat.add_le_add (Nat.mul_le_mul_left _ hd) hn).trans
    change _ ≤ (c.natAbs+zabsSum p)*m^(p.length+1)
    rw [pow_succ']; exact le_of_eq (by dsimp [m,radixSize]; ring)

theorem packZero (p : List ℤ) (r : ℤ) (hz : pack p r=0) (hm : zabsSum p<r.natAbs) (x : ℝ) :
    zval p x=0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change a+r*pack p r=0 at hz
    change a.natAbs+zabsSum p<r.natAbs at hm
    have hd : r∣a := ⟨-pack p r,by linarith only [hz,mul_neg r (pack p r)]⟩
    have ha := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    subst a
    have hr : r≠0 := fun e => by simp [e] at hm
    have ht : pack p r=0 := (mul_eq_zero.mp (by simpa using hz)).resolve_left hr
    simp [zval,ih ht (by simpa using hm)]

def homPack (a b : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0,1)
  | c::p => let (v,w) := homPack a b p
            (c*(b*w)+a*v,b*w)
private theorem homAt (l r b t : ℤ) (p : List ℤ) :
    (pack (chart l r b p).1 t,pack (chart l r b p).2 t) =
      homPack (l+r*t) (b+b*t) p := by
  have lin (a b : ℤ) (q : List ℤ) : pack (linZ a b q) t=(a+b*t)*pack q t := by
    have h := linZSpec a b q (t:ℝ); rw [packAt,packAt] at h; exact_mod_cast h
  have ad (a b : List ℤ) : pack (zadd a b) t=pack a t+pack b t := by
    have h := zaddSpec a b (t:ℝ); simp only [packAt] at h; exact_mod_cast h
  have sc (a : ℤ) (q : List ℤ) : pack (zmulC a q) t=a*pack q t := by
    have h := zmulCSpec q a (t:ℝ); simp only [packAt] at h; exact_mod_cast h
  induction p with
  | nil => simp [chart,pack,homPack]
  | cons c p ih => simp only [chart,homPack,←ih,ad,sc,lin]

theorem packedPositive (l r b t : ℤ) (p q : List ℤ)
    (mass : zabsSum p*(radixSize l r b)^p.length+zabsSum q<t.natAbs)
    (ident : (homPack (l+r*t) (b+b*t) p).1=pack q t)
    (ok : q.all (fun i => decide (0 ≤ i))=true) (x : ℝ) (hx : 0≤x) :
    0≤zval (chart l r b p).1 x := by
  let raw := (chart l r b p).1
  let diff := zadd raw (zmulC (-1) q)
  have bound : zabsSum diff<t.natAbs := by
    apply lt_of_le_of_lt (sumAdd _ _) ; rw [sumScale]; norm_num
    exact lt_of_le_of_lt (Nat.add_le_add_right (chartMass l r b p).1 _) mass
  have value : pack raw t=pack q t := (congrArg Prod.fst (homAt l r b t p)).trans ident
  have zero : pack diff t=0 := by
    have h : zval diff (t:ℝ)=0 := by
      change zval (zadd raw (zmulC (-1) q)) _=0
      rw [zaddSpec,zmulCSpec,packAt,packAt,value]; norm_num
    rw [packAt] at h; exact_mod_cast h
  have eq := packZero diff t zero bound x
  simp only [diff,zaddSpec,zmulCSpec,Int.cast_neg,Int.cast_one,neg_one_mul] at eq
  have h := positiveCoeffs q ok hx
  linarith

theorem chartPointSound (p : List ℤ) (l r b : ℤ) (hb : 0<b)
    (ok : ∀ x : ℝ, 0≤x → 0≤zval (chart l r b p).1 x)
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
  have pos := ok x hx
  rw [h.1] at pos
  exact nonneg_of_mul_nonneg_left pos h.2
end CMQR
