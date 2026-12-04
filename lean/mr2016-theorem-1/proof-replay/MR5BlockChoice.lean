import MR5Omitted

noncomputable section
set_option autoImplicit false
open Set Finset Filter
namespace MR2016

def blockQLog (u : ℝ) : ℕ → ℝ
  | 0 => u
  | k+1 => (blockQLog u k)^2

def blockPLog (l u : ℝ) : ℕ → ℝ
  | 0 => l
  | k+1 => blockPLog l u k*blockQLog u k/4

private lemma block_growth {u l : ℝ} (ul : 64≤u) (ll : 1≤l) (lu : l≤u) (k : ℕ) :
    u*16^k≤blockQLog u k ∧ l*16^k≤blockPLog l u k ∧ blockPLog l u k≤blockQLog u k ∧
    Real.log (blockQLog u k)=(2:ℝ)^k*Real.log u ∧
    blockPLog l u k/blockQLog u k=(l/u)/(4:ℝ)^k := by
  induction k with
  | zero => simp [blockQLog,blockPLog,lu]
  | succ k ih =>
    obtain ⟨qg,pg,pq,lq,rat⟩ := ih
    have pow : 1≤(16:ℝ)^k := one_le_pow₀ (by norm_num)
    have qu : u≤blockQLog u k := (le_mul_of_one_le_right (by linarith) pow).trans qg
    have pp := (le_mul_of_one_le_right (by linarith : 0≤l) pow).trans pg
    have qp : 0<blockQLog u k := by linarith
    simp only [blockQLog,blockPLog,pow_succ]
    refine ⟨?_,?_,?_,?_,?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_right qg (by norm_num : (0:ℝ)≤16),mul_nonneg qp.le (show 0≤blockQLog u k-16 by linarith)]
    · nlinarith only [mul_le_mul_of_nonneg_right pg (by norm_num : (0:ℝ)≤16),
        mul_nonneg (show 0≤blockPLog l u k by linarith) (show 0≤blockQLog u k-64 by linarith)]
    · nlinarith only [mul_le_mul_of_nonneg_right pq qp.le,sq_nonneg (blockQLog u k)]
    · simp only [pow_zero,one_mul]; rw [Real.log_mul qp.ne' qp.ne',lq]; ring
    · calc
        _ = (blockPLog l u k/blockQLog u k)/4 := by field_simp
        _ = _ := by rw [rat]; ring

private lemma index_square (k : ℕ) : ((k:ℝ)+2)^2≤4*(4:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast; rw [pow_succ (4:ℝ) k]
    nlinarith only [ih,sq_nonneg (k:ℝ),Nat.cast_nonneg k (α := ℝ)]

private lemma block_gaps {l u : ℝ} (ul : 64≤u) (ll : 60000≤l) (lu : l≤u)
    (logl : 6000*Real.log u+1≤l) (k : ℕ) :
    Real.log (blockQLog u (k+1))/(blockPLog l u k-1)≤(1/150:ℝ)/(4*((k:ℝ)+2)^2) ∧
    8*blockQLog u k+16*Real.log ((k:ℝ)+2) ≤ (1/150:ℝ)/((k:ℝ)+2)^2*blockPLog l u (k+1) := by
  obtain ⟨qg,pg,_,_,_⟩ := block_growth ul (by linarith : 1≤l) lu k
  have lq := (block_growth ul (by linarith : 1≤l) lu (k+1)).2.2.2.1
  have i0 : 0≤(k:ℝ) := Nat.cast_nonneg _
  have j0 : 0<(k:ℝ)+2 := by linarith
  have p16 : 1≤(16:ℝ)^k := one_le_pow₀ (by norm_num)
  have big := (le_mul_of_one_le_right (by linarith : 0≤l) p16).trans pg
  have logu := Real.log_nonneg (by linarith : 1≤u)
  have sq := index_square k
  have four : (4:ℝ)^k≤16^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have eight : (8:ℝ)^k≤16^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have qlarge : (k:ℝ)+2≤blockQLog u k := by
    have pow := one_add_mul_le_pow (by norm_num : -2≤(15:ℝ)) k
    norm_num at pow
    nlinarith only [pow,qg,mul_le_mul_of_nonneg_right ul (by positivity : 0≤(16:ℝ)^k),p16,i0]
  refine ⟨?_,?_⟩
  · rw [div_le_div_iff₀ (by linarith) (by positivity),lq,pow_succ]
    have m := mul_le_mul_of_nonneg_right sq (by positivity : 0≤(2:ℝ)^k)
    have powers : (4:ℝ)^k*2^k=8^k := by rw [←mul_pow]; norm_num
    have gain : ((k:ℝ)+2)^2*2^k≤4*16^k := by nlinarith only [m,powers,eight]
    have a := mul_le_mul_of_nonneg_right gain logu
    have b := mul_le_mul_of_nonneg_right logl (by positivity : 0≤(16:ℝ)^k)
    nlinarith only [a,b,pg,p16,mul_nonneg logu (by positivity : 0≤(16:ℝ)^k)]
  · rw [show (1/150:ℝ)/((k:ℝ)+2)^2*blockPLog l u (k+1)=
      blockPLog l u (k+1)/(150*((k:ℝ)+2)^2) by field_simp,le_div_iff₀ (by positivity),blockPLog]
    have logj := (Real.log_le_self j0.le).trans qlarge
    have coeff : 14400*((k:ℝ)+2)^2≤blockPLog l u k := by
      nlinarith only [sq,four,pg,mul_le_mul_of_nonneg_right ll (by positivity : 0≤(16:ℝ)^k)]
    have a := mul_le_mul_of_nonneg_left logj (sq_nonneg ((k:ℝ)+2))
    have b := mul_le_mul_of_nonneg_right coeff (j0.trans_le qlarge).le
    nlinarith only [a,b]

/-- Concrete increasing block endpoints. Log Q is squared at each step and
the ratio log P / log Q is divided by four. -/
theorem choose_section_two {X l u : ℝ} (ul : 64≤u) (ll : 60000≤l) (lu : l≤u)
    (logl : 6000*Real.log u+1≤l) (cap : u≤Real.sqrt (Real.log X)) :
    ∃ (P Q : ℕ → ℝ) (J : ℕ), SectionTwo X (1/150) P Q J ∧
      Real.log (P 1)=l ∧ Real.log (Q 1)=u ∧
      (∀ j : ℕ,1≤j → j≤J → l≤Real.log (P j)) ∧
      (∑ j ∈ Finset.Icc 1 J,Real.log (P j)/Real.log (Q j))≤(4/3:ℝ)*l/u := by
  classical
  let p := blockPLog l u
  let q := blockQLog u
  let P := fun j : ℕ => Real.exp (p (j-1))
  let Q := fun j : ℕ => Real.exp (q (j-1))
  let b := Real.sqrt (Real.log X)
  have gr := block_growth ul (by linarith : 1≤l) lu
  have pmin (k) : l≤p k := (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num : (1:ℝ)≤16))).trans (gr k).2.1
  have qmin (k) : u≤q k := (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num : (1:ℝ)≤16))).trans (gr k).1
  have mp : Monotone p := monotone_nat_of_le_succ (fun k => by
    change p k≤p k*q k/4
    nlinarith only [mul_nonneg (show 0≤p k by linarith [pmin k]) (show 0≤q k-4 by linarith [qmin k])])
  have mq : Monotone q := monotone_nat_of_le_succ (fun k => by
    change q k≤q k^2; nlinarith only [mul_nonneg (show 0≤q k by linarith [qmin k]) (show 0≤q k-1 by linarith [qmin k])])
  have beyond : ∃ k : ℕ,b<q k := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ)<16)
    exact ⟨k,hk.trans_le ((le_mul_of_one_le_left (by positivity) (by linarith : 1≤u)).trans (gr k).1)⟩
  let J := Nat.find beyond
  have hi : b<q J := Nat.find_spec beyond
  have jp : 1≤J := by
    by_contra! neg
    have z : J=0 := by omega
    rw [z] at hi; exact (not_lt_of_ge cap) hi
  have last : q (J-1)≤b := le_of_not_gt (Nat.find_min beyond (show J-1<J by omega))
  have rat (j) : Real.log (P j)/Real.log (Q j)=(l/u)/(4:ℝ)^(j-1) := by
    simp only [P,Q,Real.log_exp]; exact (gr (j-1)).2.2.2.2
  have series (n : ℕ) : (∑ j ∈ Finset.Icc 1 n,Real.log (P j)/Real.log (Q j)) =
      ((4/3:ℝ)*l/u)*(1-1/(4:ℝ)^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1≤n+1),ih,rat,pow_succ (4:ℝ)]
      simp only [Nat.add_sub_cancel]; ring
  refine ⟨P,Q,J,?_,by simp [P,p,blockPLog],by simp [Q,q,blockQLog],?_,?_⟩
  · constructor
    · exact jp
    · intro i _ _; exact ⟨Real.one_le_exp (by linarith [pmin (i-1)]),Real.exp_le_exp.mpr (gr (i-1)).2.2.1⟩
    · exact (Real.exp_monotone.comp (mp.comp (fun _ _ h => Nat.sub_le_sub_right h 1))).monotoneOn _
    · exact (Real.exp_monotone.comp (mq.comp (fun _ _ h => Nat.sub_le_sub_right h 1))).monotoneOn _
    · exact Real.exp_le_exp.mpr last
    · simpa [Q] using Real.exp_lt_exp.mpr hi
    · intro j j2 _; obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le j2
      simpa [P,Q,p,q,add_comm 2 k,blockPLog,blockQLog] using (block_gaps ul ll lu logl k).1
    · intro j j2 _; obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le j2
      simpa [P,Q,p,q,add_comm 2 k,blockPLog,blockQLog] using (block_gaps ul ll lu logl k).2
  · intro j _ _; simpa [P] using pmin (j-1)
  · rw [series]; apply mul_le_of_le_one_right (by positivity) (sub_le_self 1 (by positivity))

end MR2016
