import MR3Averaging

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Complex
namespace MR2016

private lemma multiples {N d : ℕ} (hd : 0<d) :
    (Finset.Ioc 0 N).filter (fun n => d∣n) = (Finset.Ioc 0 (N/d)).image (fun m => m*d) := by
  ext n
  constructor
  · intro h
    obtain ⟨hq,hh⟩ := Finset.mem_filter.mp h
    obtain ⟨hn,hu⟩ := Finset.mem_Ioc.mp hq
    have eq := Nat.div_mul_cancel hh
    exact Finset.mem_image.mpr ⟨n/d,Finset.mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hh) hd, Nat.div_le_div_right hu⟩,eq⟩
  · intro h
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨mp,mb⟩ := Finset.mem_Ioc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos mp hd,(Nat.le_div_iff_mul_le hd).mp mb⟩,dvd_mul_left ..⟩

private lemma twist_coprime (f : ℕ → ℝ) (fm : RealMultiplicative f) (t : ℝ) {m d : ℕ}
    (hm : 0 < m) (hd : 0<d) (cop : d.Coprime m) :
    twistedTerm f t (m*d)=twistedTerm f t d*twistedTerm f t m := by
  have m0 : (m:ℝ)≠0 := (Nat.cast_pos.mpr hm).ne'
  have d0 : (d:ℝ)≠0 := (Nat.cast_pos.mpr hd).ne'
  unfold twistedTerm phase
  rw [fm.2 m d cop.symm,Nat.cast_mul,Real.log_mul m0 d0,Complex.ofReal_add,mul_add,Complex.exp_add,Complex.ofReal_mul]
  ring

private lemma twist_norm_le (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) (t : ℝ) (n : ℕ) :
    ‖twistedTerm f t n‖≤1 := by simpa [twistedTerm,norm_mul,phase_norm,Real.norm_eq_abs] using hf n

private lemma count_div {k d : ℕ} (hd : 0<d) :
  ((Finset.Ioc 0 k).filter (fun n => d∣n)).card=k/d := by
  rw [multiples hd,Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hd h),Nat.card_Ioc,Nat.sub_zero]

private lemma rows (N : ℕ) (t : ℝ) (f : ℕ → ℝ) (fm : RealMultiplicative f) (hf : ∀ n, |f n|≤1)
    (d : ℕ) (hd : 0<d) :
    ArithmeticFunction.vonMangoldt d * ‖∑ m ∈ Finset.Ioc 0 (N/d), twistedTerm f t (m*d)‖ ≤
      ArithmeticFunction.vonMangoldt d*‖positiveSum f t ((N:ℝ)/d)‖+
      2*N*(lambdaError d+nonprime d) := by
  let lam := ArithmeticFunction.vonMangoldt d
  have lp : 0≤lam := ArithmeticFunction.vonMangoldt_nonneg
  let S := Finset.Ioc 0 (N/d)
  let g := twistedTerm f t
  have dp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have card_bd (k : ℕ) : ((k/d:ℕ):ℝ) ≤ (k:ℝ)/d := by
    rw [le_div_iff₀ dp]; exact_mod_cast Nat.div_mul_le_self k d
  have raw : ‖∑ m ∈ S, g (m*d)‖ ≤ (N:ℝ)/d := by
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun m _ => twist_norm_le f hf t (m*d))).trans
    simpa [S] using card_bd N
  have nz : 0≤nonprime d := by unfold nonprime; split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := d)]
  have ez : 0≤lambdaError d := mul_nonneg lp (Real.rpow_nonneg dp.le _)
  by_cases pp : d.Prime
  · let B := S.filter fun m => d∣m
    have corr : (∑ m ∈ S, g (m*d)) -g d*(∑ m ∈ S,g m) = ∑ m ∈ B, (g (m*d)-g d*g m) := by
      rw [Finset.mul_sum,←Finset.sum_sub_distrib,Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      split_ifs with h
      · rfl
      · rw [show g (m*d) = g d*g m from twist_coprime f fm t (Finset.mem_Ioc.mp hm).1 hd (pp.coprime_iff_not_dvd.mpr h),sub_self]
    have diff : ‖(∑ m ∈ S, g (m*d))-g d*∑ m ∈ S,g m‖ ≤ 2*(((N/d)/d:ℕ):ℝ) := by
      rw [corr,←count_div (k := N/d) hd]
      apply (norm_sum_le ..).trans
      apply (Finset.sum_le_sum (g := fun _ => (2:ℝ)) (fun m _ => (norm_sub_le ..).trans (by
        rw [norm_mul]; linarith [twist_norm_le f hf t (m*d),(mul_le_of_le_one_left (norm_nonneg (g m)) (twist_norm_le f hf t d)).trans (twist_norm_le f hf t m)]))).trans_eq
      simp [B,S,mul_comm]
    have ps : positiveSum f t ((N:ℝ)/d)=∑ m ∈ S,g m := by simp [positiveSum,Nat.floor_div_natCast,S,g]
    have delta := norm_le_norm_sub_add (∑ m ∈ S, g (m*d)) (g d*∑ m ∈ S, g m)
    rw [norm_mul] at delta
    have row : ‖∑ m ∈ S, g (m*d)‖ ≤ ‖positiveSum f t ((N:ℝ)/d)‖+2*((N:ℝ)/d/d) := by
      have count := (card_bd (N/d)).trans (div_le_div_of_nonneg_right (card_bd N) dp.le)
      rw [ps]; linarith [mul_le_of_le_one_left (norm_nonneg (∑ m ∈ S,g m)) (twist_norm_le f hf t d)]
    have pwr : (d:ℝ)^(-(2:ℝ))≤(d:ℝ)^(-(5/4):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)
    have id : (N:ℝ)/d/d = (N:ℝ)*(d:ℝ)^(-(2:ℝ)) := by rw [Real.rpow_neg dp.le,Real.rpow_two]; ring
    rw [id] at row
    have q := mul_le_mul_of_nonneg_left row lp
    dsimp only [lambdaError]; change lam*_ ≤ lam*_+2*N*(lam*_+_) 
    nlinarith only [q,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pwr (Nat.cast_nonneg N (α := ℝ))) lp,
      mul_nonneg (Nat.cast_nonneg N (α := ℝ)) nz]
  · have np : nonprime d=lam/d := by simp [nonprime,pp,lam]
    have a := mul_le_mul_of_nonneg_left raw lp
    change lam*_≤lam*_+2*N*(lambdaError d+nonprime d)
    have eq : lam*((N:ℝ)/d)=(N:ℝ)*nonprime d := by rw [np]; ring
    rw [eq] at a
    nlinarith only [a,mul_nonneg lp (norm_nonneg (positiveSum f t ((N:ℝ)/d))),mul_nonneg (Nat.cast_nonneg N (α := ℝ)) ez,
      mul_nonneg (Nat.cast_nonneg N (α := ℝ)) nz]

private lemma unfold_log_sum (N : ℕ) (t : ℝ) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc 0 N, ((Real.log n:ℝ):ℂ)*twistedTerm f t n) =
    ∑ d ∈ Finset.Ioc 0 N, (ArithmeticFunction.vonMangoldt d:ℂ)*(∑ m ∈ Finset.Ioc 0 (N/d), twistedTerm f t (m*d)) := by
  let S := Finset.Ioc 0 N
  let g := twistedTerm f t
  have eq (n : ℕ) (hn : n∈S) : ((Real.log n:ℝ):ℂ)*g n =
      ∑ d ∈ S, if d∣n then (ArithmeticFunction.vonMangoldt d:ℂ)*g n else 0 := by
    have np := (Finset.mem_Ioc.mp hn).1
    rw [←Finset.sum_filter,←Finset.sum_mul,←Complex.ofReal_sum,ArithmeticFunction.vonMangoldt_sum (n := n) |>.symm]
    congr 3
    ext d
    simp only [Finset.mem_filter,S,Finset.mem_Ioc,Nat.mem_divisors]
    constructor
    · rintro ⟨h,_⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos h np,(Nat.le_of_dvd np h).trans (Finset.mem_Ioc.mp hn).2⟩,h⟩
    · rintro ⟨_,h⟩; exact ⟨h,np.ne'⟩
  change (∑ n ∈ S, ((Real.log n:ℝ):ℂ)*g n)=_
  rw [Finset.sum_congr rfl eq,Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [←Finset.sum_filter,show S.filter (fun n => d∣n)=(Finset.Ioc 0 (N/d)).image (fun m => m*d) from multiples (Finset.mem_Ioc.mp hd).1,
    Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (Finset.mem_Ioc.mp hd).1 h),Finset.mul_sum]

/-- The elementary multiplicative convolution with full prime-power and coprimality errors. -/
theorem multiplicative_prefix_convolution : ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 1≤N → ∀ (t : ℝ) (f : ℕ → ℝ),
    RealMultiplicative f → (∀ n, |f n|≤1) →
    Real.log N*‖positiveSum f t N‖ ≤ (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d*‖positiveSum f t ((N:ℝ)/d)‖)+C*N := by
  let A := ∑' n, lambdaError n
  let B := ∑' n, nonprime n
  have ap (n : ℕ) : 0≤lambdaError n := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (by positivity) _)
  have bp (n : ℕ) : 0≤nonprime n := by unfold nonprime; split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  have a0 : 0≤A := tsum_nonneg ap
  have b0 : 0≤B := tsum_nonneg bp
  refine ⟨2+2*(A+B),by positivity,?_⟩
  intro N hn t f fm hf
  let S := Finset.Ioc 0 N
  let g := twistedTerm f t
  have np : 1≤(N:ℝ) := by exact_mod_cast hn
  have hp : 0<(N:ℝ) := by linarith
  have er : ‖((Real.log N:ℝ):ℂ)*positiveSum f t N - ∑ n ∈ S, ((Real.log n:ℝ):ℂ)*g n‖ ≤ 2*N := by
    rw [positiveSum,Nat.floor_natCast,Finset.mul_sum]
    change ‖(∑ n ∈ S, _)-_‖≤_
    rw [←Finset.sum_sub_distrib]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ n ∈ S, (Real.log N-Real.log n) := Finset.sum_le_sum fun n hn' => by
        have m := Finset.mem_Ioc.mp hn'
        have j := Real.log_le_log (Nat.cast_pos.mpr m.1) (by exact_mod_cast m.2 : (n:ℝ)≤N)
        rw [←sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr j)]
        exact mul_le_of_le_one_right (sub_nonneg.mpr j) (twist_norm_le f hf t n)
      _ ≤ _ := by
        rw [Finset.sum_sub_distrib,Finset.sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
        have e := Real.le_sum_log' np
        rw [Nat.floor_natCast] at e; linarith
  have w := norm_le_norm_sub_add (((Real.log N:ℝ):ℂ)*positiveSum f t N) (∑ n ∈ S,((Real.log n:ℝ):ℂ)*g n)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg np)] at w
  have el : 2*N*(∑ n ∈ S,(lambdaError n+nonprime n))≤2*N*(A+B) := by
    rw [Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (lambda_error_sum.sum_le_tsum S fun n _ => ap n) (nonprime_sum.sum_le_tsum S fun n _ => bp n)) (by positivity)
  have bound : ‖∑ n ∈ S,((Real.log n:ℝ):ℂ)*g n‖ ≤ (∑ d ∈ S, ArithmeticFunction.vonMangoldt d*‖positiveSum f t ((N:ℝ)/d)‖)+2*N*(A+B) := by
    rw [show (∑ n ∈ S,((Real.log n:ℝ):ℂ)*g n)=_ from unfold_log_sum N t f]
    apply (norm_sum_le ..).trans
    simp_rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    apply (Finset.sum_le_sum (fun d (hd : d∈S) => rows N t f fm hf d (Finset.mem_Ioc.mp hd).1)).trans
    rw [Finset.sum_add_distrib,←Finset.mul_sum]; linarith
  have eq : S=Finset.Icc 1 N := by ext n; simp [S]; omega
  rw [←eq]
  linarith only [w,er,bound]
end MR2016
