import ShiftedMoment

noncomputable section
open Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology
namespace Levinson.Young
open private kernelMass initialAt projected_error kernel_mass from DiagonalShift
open private coeff_bounded branchSum branchShift branchWeight pairSum degreeSum pairSum_transpose branch_split residue_uniform dual_mass_estimates log_absorb shift_base six_errors from ShiftedMoment

/-- Retain the Perron saving attached to the maximum length exponent. -/
theorem residue_window_length {θ K : ℝ} (hθ : 0<θ) (hθ' : θ<1/2) (kp : 0<K) (i j : ℕ) :
    let ν := (1-2*θ)/64
    0<ν ∧ ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ {κ : ℝ}, κ≤θ → ∀ (α β : ℂ) (w : ℝ → ℂ) (W : ℝ),
      ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X → 1/(K*Real.log X)≤‖α+β‖ → 0≤W →
      (∀ t ∈ Icc (X/4) (2*X), ‖w t‖≤W) → ‖logDiagonalRemainder κ X α β w i j‖≤C*W*X^(1-ν) := by
  intro ν
  let d : ℝ := 1/16
  obtain ⟨ep,C,C0,dy⟩ := dyadic_shift_power hθ hθ' kp
  have conv : (1/16:ℝ)*(1-2*θ)/4=ν := by dsimp only [ν]; ring
  rw [conv] at ep dy
  let J := kernelMass d i*kernelMass d j
  have non (k : ℕ) : 0≤kernelMass d k := mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
  have J0 : 0≤J := mul_nonneg (non i) (non j)
  refine ⟨ep,2*J*C,by positivity,?_⟩
  filter_upwards [dy,Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (16*K)),eventually_ge_atTop (32:ℝ)] with X dy lg big
  intro κ kθ α β w W ha hb hq W0 win
  let M := X^κ
  let a : ℂ := 1/2+α
  let b : ℂ := 1/2+β
  have xp : 0<X := by linarith
  have mp : 0<M := Real.rpow_pos_of_pos xp _
  have lp : 0<Real.log X := by linarith [le_max_left 1 (16*K)]
  have cut : K/Real.log X≤1/16 := (div_le_iff₀ lp).mpr (by linarith [le_max_right 1 (16*K)])
  have an := abs_le.mp ((abs_re_le_norm α).trans (ha.trans cut))
  have bn := abs_le.mp ((abs_re_le_norm β).trans (hb.trans cut))
  have ar : a.re=1/2+α.re := by simp [a]
  have br : b.re=1/2+β.re := by simp [b]
  have qeq : a+b-1=α+β := by dsimp only [a,b]; ring
  have qn : a+b-1≠0 := by rw [qeq,← norm_pos_iff]; exact (by positivity : 0<1/(K*Real.log X)).trans_le hq
  have q1 : ‖a+b-1‖≤1 := by rw [qeq]; linarith [norm_add_le α β,ha.trans cut,hb.trans cut]
  let D := C*X^(1-ν)/(X*M^(2*d))
  have bd (t : ℝ) (ht : t∈Icc (X/4) (2*X)) (p : ℝ×ℝ) : ‖initialAt a b d t p-residueAt a b d p‖≤D := by
    have e := dy t α β (1/2+vertical d p.1) (1/2+vertical d p.2) ht ha hb hq
      (by simp [vertical,d]) (by simp [vertical,d])
    apply (le_div_iff₀ (mul_pos xp (Real.rpow_pos_of_pos mp _))).mpr
    change _*(X*M^(2*d))≤_; rw [mul_comm]
    apply le_trans _ e
    have len : M ≤ X^θ := Real.rpow_le_rpow_of_exponent_le (by linarith) kθ
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow mp.le len (by norm_num [d] : 0 ≤ 2*d)) xp.le) (norm_nonneg _)
  have point (t : ℝ) (ht : t∈Icc (X/4) (2*X)) :
      ‖w t*(logDiagonal M a b t i j-projectLines M d i j (residueAt a b d))‖ ≤ W*J*C*X^(1-ν)/X := by
    have e := projected_error mp (by norm_num [d] : 0<d) i j t (by linarith [an.1]) (by linarith [bn.1])
      (by dsimp only [d]; linarith [an.1]) (by dsimp only [d]; linarith [bn.1]) qn q1 (bd t ht)
    rw [norm_mul]
    apply (mul_le_mul (win t ht) e (norm_nonneg _) W0).trans_eq
    rw [kernel_mass mp,kernel_mass mp]
    have pow : M^(2*d)=M^d*M^d := by rw [two_mul,Real.rpow_add mp]
    dsimp only [D,J]; rw [pow]; field_simp [ne_of_gt (Real.rpow_pos_of_pos mp d)]
  apply (norm_setIntegral_le_of_norm_le_const (μ:=volume) isCompact_Icc.measure_lt_top point).trans
  rw [Real.volume_real_Icc_of_le (by linarith)]
  calc
    _ ≤ (W*J*C*X^(1-ν)/X)*(2*X) := by gcongr; linarith
    _ = _ := by field_simp

theorem dual_residue_window_length {θ K : ℝ} (hθ : 0<θ) (hθ' : θ<1/2) (kp : 0<K) (i j : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ {κ : ℝ}, κ≤θ → ∀ (α β : ℂ) (w : ℝ → ℂ),
      ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X → 1/(K*Real.log X)≤‖α+β‖ →
      (∀ t ∈ Icc (X/4) (2*X), ‖w t‖≤1) →
      ‖logDiagonalRemainder κ X (-β) (-α) (fun t ↦ w t*dualAt α β t) i j‖≤C*X^(1-(1-2*θ)/64) := by
  obtain ⟨_,C,C0,bd⟩ := residue_window_length hθ hθ' kp i j
  obtain ⟨J,J0,dual⟩ := dual_block_bound kp
  refine ⟨C*J,by positivity,?_⟩
  filter_upwards [bd,dual] with X bd dual
  intro κ kθ α β w ha hb hq win
  apply bd kθ _ _ _ J (by rwa [norm_neg]) (by rwa [norm_neg]) (by rwa [← neg_add,norm_neg,add_comm]) J0.le
  intro t ht
  exact (norm_mul ..).le.trans ((mul_le_of_le_one_left (norm_nonneg _) (win t ht)).trans (dual ht ha hb))

private theorem length_branch_error (P : Polynomial ℝ) {θ : ℝ} (th : θ<1/2) :
    ∃ J : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ {κ : ℝ}, 0<κ → κ≤θ → ∀ {W : ℝ} {w : ℝ → ℂ}, Window X W J w → 0≤W →
    ∀ R : ℝ, ∀ α β : ℂ, BaseShifts (1/2+α) (1/2+β) (1-(1/2+α)-(1/2+β)) → 12/X≤‖α+β‖ →
    ‖youngMoment X R κ P w α β-branchSum false P (X^κ) α β w-branchSum true P (X^κ) α β w‖≤C*W := by
  obtain ⟨J,K,k0,twist⟩ := twisted_diagonal th 2
  obtain ⟨B,b0,data⟩ := coeff_bounded P
  refine ⟨J,B^2*K,by positivity,?_⟩
  filter_upwards [twist,eventually_ge_atTop (32:ℝ)] with X twist big
  intro κ kp kθ W w win W0 R α β ba sep
  let M := X^κ
  let S := mollifierSupport M
  let c := fun h ↦ (mollifierCoeff P M h:ℂ)
  let a : ℂ := 1/2+α
  let b : ℂ := 1/2+β
  let Z := fun h k ↦ ∫ t,zetaWave a b h k w t
  let F := fun d h k ↦ diagonalPart d a b h k w
  have X1 : 1<X := by linarith
  have X0 : 0<X := by linarith
  have M1 : 1<M := Real.one_lt_rpow X1 kp
  have MX : M≤X := by simpa using Real.rpow_le_rpow_of_exponent_le X1.le (by linarith only [th,kθ] : κ≤1)
  have length {n : ℕ} (hn : n∈S) : (n:ℝ)≤M := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
  have len h (hh : h∈S) k (hk : k∈S) : (h:ℝ)*k≤X^(2*θ) := by
    have len' : M≤X^θ := Real.rpow_le_rpow_of_exponent_le X1.le kθ
    rw [two_mul,Real.rpow_add X0]; exact mul_le_mul ((length hh).trans len') ((length hk).trans len') (Nat.cast_nonneg _) (by linarith only [M1,len'])
  have ar : α.re<1/2 := by have := ba.ah; simp at this; linarith
  have br : β.re<1/2 := by have := ba.bh; simp at this; linarith
  have q := show a+b-1=α+β by dsimp [a,b]; ring
  have err h (hh : h∈S) k (hk : k∈S) : ‖Z h k-F false h k-F true h k‖≤K*W/X^2 :=
    twist win W0 ba (q ▸ sep) (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hk).1 (len h hh k hk)
  have nc : (S.card:ℝ)≤X := by
    simp only [S,mollifierSupport,Nat.card_Icc,Nat.add_sub_cancel]
    exact (Nat.floor_le (by linarith : 0≤M)).trans MX
  rw [moment_twisted_integrals X0 win R κ P α β ar br]
  change ‖(∑ h ∈ S, ∑ k ∈ S, c h*c k*Z h k)-(∑ h ∈ S, ∑ k ∈ S, c h*c k*F false h k)-
      (∑ h ∈ S, ∑ k ∈ S, c h*c k*F true h k)‖≤_
  simp_rw [←Finset.sum_sub_distrib,←mul_sub]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ h ∈ S, ∑ k ∈ S, B^2*(K*W/X^2) := Finset.sum_le_sum fun h hh ↦ (norm_sum_le ..).trans (Finset.sum_le_sum fun k hk ↦ by
      rw [norm_mul,norm_mul,pow_two]
      exact mul_le_mul (mul_le_mul (data M1 h hh) (data M1 k hk) (norm_nonneg _) b0) (err h hh k hk) (norm_nonneg _) (by positivity))
    _ = (S.card:ℝ)^2*(B^2*(K*W/X^2)) := by simp; ring
    _ ≤ X^2*(B^2*(K*W/X^2)) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) nc 2) (by positivity)
    _ = _ := by field_simp

private theorem length_branch_projection (dual : Bool) (P : Polynomial ℝ) (p₀ : P.eval 0=0)
    {θ K : ℝ} (tp : 0<θ) (th : θ<1/2) (kp : 0<K) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ {κ : ℝ}, θ/2≤κ → κ≤θ → ∀ {J : ℕ} {W : ℝ} {w : ℝ → ℂ}, Window X W J w → 0≤W →
    (∀ t∈Icc (X/4) (2*X), ‖w t‖≤1) → ∀ α β : ℂ, ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X →
    1/(K*Real.log X)≤‖α+β‖ → BaseShifts (1/2+α) (1/2+β) (1-(1/2+α)-(1/2+β)) →
    ‖branchSum dual P (X^κ) α β w-(∫ t, branchWeight dual α β w t)*
      polynomialProjection P (X^κ) (branchShift dual α β) (branchShift dual β α)‖≤C*X^(1-(1-2*θ)/64) := by
  let d := (1-2*θ)/64
  let S := Finset.range P.natDegree
  have one (i j : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ {κ : ℝ}, κ≤θ → ∀ (α β : ℂ) (w : ℝ → ℂ),
    ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X → 1/(K*Real.log X)≤‖α+β‖ → (∀ t∈Icc (X/4) (2*X), ‖w t‖≤1) →
    ‖logDiagonalRemainder κ X (branchShift dual α β) (branchShift dual β α) (branchWeight dual α β w) i j‖≤C*X^(1-d) := by
    cases dual
    · obtain ⟨_,C,cp,est⟩ := residue_window_length tp th kp i j
      refine ⟨C,cp,?_⟩; filter_upwards [est] with X est
      intro κ kθ α β w ha hb hq w1; change ‖logDiagonalRemainder κ X α β w i j‖≤_; simpa only [mul_one] using est kθ α β w 1 ha hb hq zero_le_one w1
    · exact dual_residue_window_length tp th kp i j
  choose C pos est using one
  let b := fun i j ↦ |P.coeff (i+1)| * |P.coeff (j+1)| * C i j
  refine ⟨∑ i ∈ S, ∑ j ∈ S, b i j,Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by dsimp only [b]; exact mul_nonneg (by positivity) (pos ..),?_⟩
  have all := (eventually_all_finset S).mpr fun i _ ↦ (eventually_all_finset S).mpr fun j _ ↦ est i j
  filter_upwards [all,eventually_ge_atTop (32:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (1/(θ/2))] with X bd big lg
  intro κ lo hkθ J W w win W0 w1 α β ha hb hq ba
  let M := X^κ
  let a := branchShift dual α β
  let β' := branchShift dual β α
  let v := branchWeight dual α β w
  let L := ∫ t,v t
  let F := fun i j ↦ projectLines M (1/16) i j (residueAt (1/2+a) (1/2+β') (1/16))
  let E := fun i j ↦ logDiagonalRemainder κ X a β' v i j
  let c := degreeWeight P M
  have xp : 0<X := by linarith
  have qp : 0<‖α+β‖ := (by have : 0<Real.log X := Real.log_pos (by linarith); positivity : 0<1/(K*Real.log X)).trans_le hq
  have m1 : 1≤Real.log M := by
    rw [Real.log_rpow xp]
    have lp := Real.log_pos (by linarith : 1<X)
    nlinarith only [(div_le_iff₀ (half_pos tp)).mp lg,mul_le_mul_of_nonneg_right lo lp.le]
  have weight (i) : ‖c i‖≤|P.coeff (i+1)| := by
    dsimp only [c,degreeWeight]; rw [norm_div,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by linarith : 0<Real.log M)]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ m1)
  have ident : branchSum dual P M α β w-L*polynomialProjection P M a β'=degreeSum P M E := by
    rw [branchSum,pairSum_transpose P p₀ (Real.rpow_pos_of_pos xp κ)]
    dsimp only [degreeSum,pairSum,polynomialProjection]
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    have one := branch_split (θ:=κ) dual i j big win W0 ba qp
    change c i*c j*(_)-L*(c i*c j*F i j)=c i*c j*E i j
    change (∑ h ∈ mollifierSupport M, ∑ k ∈ mollifierSupport M, cutCoeff M j h*cutCoeff M i k*diagonalPart dual (1/2+α) (1/2+β) h k w)=L*F i j+E i j at one
    rw [one]; ring
  rw [ident]; change ‖∑ i ∈ S, ∑ j ∈ S, c i*c j*E i j‖≤_; apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, b i j*X^(1-d) := Finset.sum_le_sum fun i hi ↦ (norm_sum_le ..).trans (Finset.sum_le_sum fun j hj ↦ by
      rw [norm_mul,norm_mul]; dsimp only [b]; rw [mul_assoc (|P.coeff (i+1)| * |P.coeff (j+1)|)]
      exact mul_le_mul (mul_le_mul (weight i) (weight j) (norm_nonneg _) (abs_nonneg _)) (bd i hi j hj hkθ α β w ha hb hq w1) (norm_nonneg _) (by positivity))
    _ = _ := by simp only [Finset.sum_mul]; rfl

theorem length_shifted_separated (P : Polynomial ℝ) (p₀ : P.eval 0=0) (p₁ : P.eval 1=1)
    {θ K : ℝ} (tp : 0<θ) (th : θ<1/2) (kp : 0<K) :
    ∃ J : ℕ, ∀ W : ℝ, 0≤W → ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ {κ : ℝ}, θ/2≤κ → κ≤θ → ∀ {w : ℝ → ℂ}, Window X W J w →
    (∀ t∈Icc (X/4) (2*X), ‖w t‖≤1) → ∀ R : ℝ, ∀ α β : ℂ, ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X →
    1/(K*Real.log X)≤‖α+β‖ →
    ‖youngMoment X R κ P w α β-momentConstant P (Real.log X) (Real.log (X^κ)) α β*(∫ t,w t)‖≤C*X/Real.log X := by
  let H := max (θ*K) (K/(θ/2))
  have hp : 0<H := lt_of_lt_of_le (mul_pos tp kp) (le_max_left ..)
  obtain ⟨j,A,ap,off⟩ := length_branch_error P th
  refine ⟨j,?_⟩
  intro W W0
  obtain ⟨B,bp,main⟩ := length_branch_projection false P p₀ tp th kp
  obtain ⟨D,dp,dual⟩ := length_branch_projection true P p₀ tp th kp
  obtain ⟨U,up,proj⟩ := polynomial_projection_main P p₀ p₁ hp
  obtain ⟨V,vp,reg⟩ := residue_uniform P hp
  obtain ⟨J,F,jp,fp,masses⟩ := dual_mass_estimates kp
  let d := (1-2*θ)/64
  have d0 : 0<d := by dsimp [d]; linarith
  let C := A*W+B+D+2*U/(θ/2)+2*J*U/(θ/2)+2*F*(V*H)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have delta := Real.isLittleO_log_id_atTop.bound (show (0:ℝ)<1/(12*K) by positivity)
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.1 proj
  filter_upwards [off,main,dual,(tendsto_rpow_atTop (half_pos tp)).eventually_ge_atTop M₀,masses,log_absorb d0,delta,
    eventually_ge_atTop (32:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (16*K)] with X off main dual proj mass powSaving delta big lg
  intro κ lo hi w win amp R α β ha hb sep
  let L := Real.log X
  let M := X^κ
  let m := Real.log M
  let q := α+β
  let T := X/L
  let z := ∫ t,w t
  let v := ∫ t,w t*dualAt α β t
  let e := Complex.exp (-(L:ℂ)*q)
  let a₀ := polynomialProjection P M α β
  let a₁ := polynomialProjection P M (-β) (-α)
  let r₀ := residuePolynomial P m α β/(q*(m:ℂ))
  let r₁ := residuePolynomial P m (-β) (-α)/((-q)*(m:ℂ))
  let b₀ := branchSum false P M α β w
  let b₁ := branchSum true P M α β w
  let y := youngMoment X R κ P w α β
  have xp : 0<X := by linarith
  have lp : 0<L := Real.log_pos (by linarith)
  have ml : m=κ*L := Real.log_rpow xp _
  have kp' : 0<κ := (half_pos tp).trans_le lo
  have proj := hM₀ M (proj.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) lo))
  have mp : 0 < m := ml ▸ mul_pos kp' lp
  have qo : 0<‖q‖ := (by positivity : 0<1/(K*L)).trans_le sep
  have qn := norm_pos_iff.mp qo
  have base : BaseShifts (1/2+α) (1/2+β) (1-(1/2+α)-(1/2+β)) :=
    shift_base (ha.trans ((div_le_iff₀ lp).mpr (by linarith only [lg]))) (hb.trans ((div_le_iff₀ lp).mpr (by linarith only [lg])))
  have sep' : 12/X≤‖α+β‖ := by
    apply le_trans _ sep
    simp only [Real.norm_eq_abs,abs_of_pos (show 0<Real.log X from lp),abs_of_pos xp,id_eq] at delta
    apply (div_le_div_iff₀ xp (mul_pos kp lp)).mpr
    have h : L≤X/(12*K) := by simpa only [one_div_mul_eq_div] using delta
    linarith only [(le_div_iff₀ (by positivity : 0<12*K)).mp h]
  have sr : K/L≤H/m := by
    rw [div_le_div_iff₀ lp mp,ml]; dsimp only [H]; nlinarith only [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hi kp.le).trans (le_max_left (θ*K) (K/(θ/2)))) lp.le]
  have sq : 1/(H*m)≤‖q‖ := by
    apply le_trans _ sep; apply one_div_le_one_div_of_le (mul_pos kp lp)
    rw [ml,←mul_assoc]; exact mul_le_mul_of_nonneg_right (((div_le_iff₀ (half_pos tp)).mp (le_max_right (θ*K) (K/(θ/2)))).trans (mul_le_mul_of_nonneg_left lo hp.le)) lp.le
  have qa : ‖α‖≤H/m := ha.trans sr
  have qb : ‖β‖≤H/m := hb.trans sr
  have nq : -β + -α= -q := by dsimp [q]; ring
  have negA : ‖-β‖≤H/m := by rwa [norm_neg]
  have negB : ‖-α‖≤H/m := by rwa [norm_neg]
  have neQ : 1/(H*m)≤‖-β + -α‖ := by rwa [nq,norm_neg]
  have b₀e : ‖b₀-z*a₀‖≤B*T := (main lo hi win W0 amp α β ha hb sep base).trans (mul_le_mul_of_nonneg_left powSaving bp)
  have b₁e : ‖b₁-v*a₁‖≤D*T := (dual lo hi win W0 amp α β ha hb sep base).trans (mul_le_mul_of_nonneg_left powSaving dp)
  have p₀e : ‖a₀-r₀‖≤U/m := proj α β qa qb sq
  have p₁e : ‖a₁-r₁‖≤U/m := by simpa only [nq] using proj (-β) (-α) negA negB neQ
  obtain ⟨zle,vle,ve⟩ := mass α β ha hb win amp base
  have rb : ‖r₁‖≤V*H := by
    dsimp only [r₁]; rw [norm_div,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp,div_le_iff₀ (mul_pos qo mp)]
    apply (reg mp (-β) (-α) negA negB).trans
    have a := (div_le_iff₀ (mul_pos hp mp)).mp sq
    nlinarith only [mul_le_mul_of_nonneg_left a vp]
  have zn : ‖z*(a₀-r₀)‖≤(2*U/(θ/2))*T := by
    rw [norm_mul]; apply (mul_le_mul zle p₀e (norm_nonneg _) (by positivity)).trans ?_
    dsimp only [T]; rw [ml]
    calc
      _ = (2*U/κ)*(X/L) := by ring
      _ ≤ _ := by gcongr
  have vn : ‖v*(a₁-r₁)‖≤(2*J*U/(θ/2))*T := by
    rw [norm_mul]; apply (mul_le_mul vle p₁e (norm_nonneg _) (by positivity)).trans ?_
    dsimp only [T]; rw [ml]
    calc
      _ = (2*J*U/κ)*(X/L) := by ring
      _ ≤ _ := by gcongr
  have en : ‖(v-e*z)*r₁‖≤(2*F*(V*H))*T := by
    rw [norm_mul]; apply (mul_le_mul ve rb (norm_nonneg _) (by positivity)).trans_eq
    dsimp only [T,L]; ring
  have comb : r₀+e*r₁=momentConstant P L m α β := by
    rw [←combine_main_dual p₀ p₁ L m mp.ne' α β qn]
    change _/(q*(m:ℂ))+e*(_/((-q)*(m:ℂ)))=(_-e*_)/(q*(m:ℂ))
    rw [neg_mul,div_neg,mul_neg,sub_div,mul_div_assoc,sub_eq_add_neg]
  have t1 : 1≤T := (one_le_div lp).mpr (Real.log_le_self xp.le)
  have o : ‖y-b₀-b₁‖≤(A*W)*T := (off kp' hi win W0 R α β base sep').trans (le_mul_of_one_le_right (by positivity) t1)
  change ‖y-momentConstant P L m α β*z‖≤C*X/L
  rw [←comb,show y-(r₀+e*r₁)*z=(y-b₀-b₁)+(b₀-z*a₀)+(b₁-v*a₁)+z*(a₀-r₀)+v*(a₁-r₁)+(v-e*z)*r₁ by ring]
  apply (six_errors _ _ _ _ _ _ o b₀e b₁e zn vn en).trans_eq
  dsimp only [C,T]; ring

/-- Uniformity for every mollifier length between the indicated fixed powers. -/
theorem young_lemma_three_length (P : Polynomial ℝ) (p₀ : P.eval 0=0) (p₁ : P.eval 1=1)
    {θ K : ℝ} (tp : 0<θ) (th : θ<1/2) (kp : 0<K) :
    ∃ J : ℕ, ∀ W : ℝ, 0≤W → ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ {κ : ℝ}, θ/2≤κ → κ≤θ → ∀ {w : ℝ → ℂ}, Window X W J w →
    (∀ t∈Icc (X/4) (2*X), ‖w t‖≤1) → ∀ R : ℝ, ∀ α β : ℂ, ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X →
    ‖youngMoment X R κ P w α β-momentConstant P (Real.log X) (Real.log (X^κ)) α β*(∫ t,w t)‖≤C*X/Real.log X := by
  let D := max K 1
  have D1 : 1≤D := le_max_right .. 
  have Dp : 0<D := by linarith only [D1]
  obtain ⟨J,sep⟩ := length_shifted_separated P p₀ p₁ tp th (by positivity : 0<2*D)
  refine ⟨J,?_⟩; intro W W0
  obtain ⟨C,cp,est⟩ := sep W W0
  refine ⟨C,cp,?_⟩
  filter_upwards [est,Real.tendsto_log_atTop.eventually_gt_atTop (4*D)] with X est lg
  intro κ lo hi w win amp R
  let L := Real.log X
  let r := D/L
  let s := 2*D/L
  have lp : 0<L := by linarith only [lg,Dp]
  have rp : 0<r := div_pos Dp lp
  have sp : 0<s := by dsimp only [s]; positivity
  have rs : r ≤ s := div_le_div_of_nonneg_right (by linarith only [Dp]) lp.le
  have sh : s < 1/2 := (div_lt_iff₀ lp).mpr (by linarith only [lg])
  have small : K/L≤r := div_le_div_of_nonneg_right (le_max_left ..) lp.le
  have edge (a : ℂ) (ha : a∈sphere 0 r) (b : ℂ) (hb : b∈sphere 0 s) :
      ‖youngMoment X R κ P w a b-momentConstant P L (Real.log (X^κ)) a b*(∫ t,w t)‖≤C*X/L := by
    have x := mem_sphere_zero_iff_norm.mp ha
    have y := mem_sphere_zero_iff_norm.mp hb
    apply est lo hi win amp R a b (x.le.trans rs) y.le
    have tri : ‖b‖≤‖a+b‖+‖a‖ := by simpa only [add_sub_cancel_left] using norm_sub_le (a+b) a
    have eql : s=r+r := by dsimp [s,r]; ring
    have sep : 1/(2*D*L)≤r := by
      dsimp only [r]; rw [div_le_div_iff₀ (by positivity) lp]
      nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ D1 (n:=2)) lp.le,lp]
    linarith only [x,y,tri,eql,sep]
  have whole := youngMoment_from_circles X R κ L (Real.log (X^κ)) P win.smooth.continuous (∫ t,w t) rp sp (rs.trans_lt sh) sh edge
  intro α β ha hb
  exact whole α (mem_closedBall_zero_iff.mpr (ha.trans small)) β (mem_closedBall_zero_iff.mpr ((hb.trans small).trans rs))

end Levinson.Young
