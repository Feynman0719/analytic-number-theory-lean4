import MR5LossBudget

noncomputable section
set_option autoImplicit false
open Filter Set
namespace MR2016

/-- The short range above the trivial tolerance, with one absolute constant
for all real multiplicative functions and all window parameters. -/
theorem theorem_one_short_range : ∃ K H : ℝ, 1<K ∧ 4≤H ∧ ∀ᶠ X : ℝ in atTop,
    ∀ h δ : ℝ,H≤h → h≤X*refLength X → (Real.log X)^(-(1/100):ℝ)≤δ → δ≤3 →
    ∀ f : ℕ → ℝ, PositiveMultiplicative f →
    ((exceptions f X h δ).card:ℝ)≤K*X*errorFactor X h δ := by
  obtain ⟨l₀,_,om⟩ := omitted_by_blocks
  obtain ⟨C,cp,wm⟩ := masked_window_center
  obtain ⟨D,dp,db⟩ := block_center_envelope
  obtain ⟨V,vpos,sm⟩ := relative_main_energy
  obtain ⟨H,h4,choose⟩ := capped_parameter_bounds l₀
  let Z := 36+2*V
  let K := 99+64800*Z
  have zp : 0<Z := by dsimp [Z]; positivity
  refine ⟨K,H,by dsimp [K]; linarith,h4,?_⟩
  filter_upwards [om,wm,sm,choose,ref_scales (D*C)] with X om wm sm params scales
  intro h δ hH hx da d3 f hf
  let L := Real.log X
  let v := Real.log h
  let R := refLength X
  let b := L^(-(1/50):ℝ)
  let u := chosenQLog L v
  let l := chosenPLog u δ
  let s := Real.exp u/X
  obtain ⟨X1,L1,Rp,Ru,Rb,unit,height,low,save⟩ := scales
  have xp := zero_lt_one.trans_le X1
  have lp := zero_lt_one.trans_le L1
  have del : 0<δ := (Real.rpow_pos_of_pos lp _).trans_le da
  have hp : 0<h := by linarith
  have h1 : 1≤h := by linarith
  have su : 0<s := div_pos (Real.exp_pos u) xp
  have vpos' : 0<v := Real.log_pos (by linarith)
  have hlog : 1≤v := by
    have g := Real.log_le_log (by norm_num : (0:ℝ)<4) (h4.trans hH)
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at g; norm_num at g; dsimp [v]; linarith [Real.log_two_gt_d9]
  obtain ⟨u64,lbig,lpu,lgu,endp,invh,vlog,ratio,main⟩ := params h δ hH da d3
  change 64≤u at u64
  change max 60000 l₀≤l at lbig; change l≤u at lpu
  have cap : u≤Real.sqrt L := min_le_right ..
  obtain ⟨P,Q,J,sec,p1,q1,lmin,ssum⟩ := choose_section_two u64 ((le_max_left ..).trans lbig) lpu lgu cap
  let B := paperBlocks J P Q
  let E := (2^B.length:ℝ)*C*X*L^(-(19/100):ℝ)
  let m := v^((1:ℝ)/3)/h^(δ/25)
  have sp : s*X=Real.exp u := by dsimp [s]; field_simp
  have sr : s≤R := by
    have frac : Real.exp u/h≤1 := endp.trans (by rw [div_le_one (sq_pos_of_pos vpos')]; exact one_le_pow₀ hlog)
    have eh := (div_le_one hp).mp frac
    exact (div_le_iff₀ xp).mpr (by linarith only [eh,hx,mul_comm R X])
  have se := sec.pq le_rfl sec.nonempty
  have qpos := se.1.trans_le se.2
  have qval : Q 1=Real.exp u := (Real.exp_log qpos).symm.trans (congrArg Real.exp q1)
  have pval : P 1=Real.exp l := (Real.exp_log se.1).symm.trans (congrArg Real.exp p1)
  have oc := om P Q J (fun j lo hi => by
    obtain ⟨p,le⟩ := sec.pq lo hi
    have up := sec.increasingQ (show j∈Set.Icc 1 (J+1) from ⟨lo,by omega⟩) ⟨sec.nonempty,by omega⟩ hi
    have bd := Real.log_le_log (p.trans_le le) (up.trans sec.last)
    rw [Real.log_exp] at bd
    exact ⟨p,le,((le_max_right 60000 l₀).trans lbig).trans (lmin j lo hi),bd⟩)
  have loss := db C cp X L1 xp P Q J sec (by rw [q1]; linarith)
  have sB := save E loss
  have threshold := threshold_budget (δ := δ) (R := R) (E := E) del xp vlog hlog sr endp sp invh
    (oc.trans (mul_le_mul_of_nonneg_left ssum (by positivity))) ratio (sB.trans (div_le_div_of_nonneg_right da (by norm_num)))
  have ones : PositiveMultiplicative (fun _ : ℕ => (1:ℝ)) := ⟨rfl,by simp,by simp⟩
  obtain ⟨A,fa⟩ := wm B f hf
  obtain ⟨A₁,fb⟩ := wm B (fun _ => 1) ones
  have count := exceptions_by_log_gap X1 h1 hx su sr Ru del B f hf.2.2 (fun g hg => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact ⟨A,fa⟩
    · exact ⟨A₁,fb⟩) threshold
  have mn : 0≤ m := by dsimp [m]; positivity
  have bn : 0≤b := Real.rpow_nonneg lp.le _
  have rate : mainError X (P 1) (Q 1)≤ m+2*b := by
    unfold mainError
    rw [q1,pval]
    change u^((1:ℝ)/3)/(Real.exp l)^((4:ℝ)/25)≤ m+b at main
    change _+b≤_; linarith
  have energy (g : ℕ → ℝ) (gm : PositiveMultiplicative g) :
      (∫ z : ℝ,logGap X (sift B g) s R z^2)≤Z*(m+b) := by
    have u := sm P Q J sec g gm s R su sr (by linarith) (by rw [qval,mul_comm,sp])
      (height.trans (one_div_le_one_div_of_le su sr))
    change (∫ z : ℝ,logGap X (sift B g) s R z^2)≤36*((Real.log X)^((1:ℝ)/15))^3*R^2+V*mainError X (P 1) (Q 1) at u
    change ((Real.log X)^((1:ℝ)/15))^3*R^2≤b at low
    apply u.trans; dsimp only [Z]; nlinarith only [low,mul_le_mul_of_nonneg_left rate vpos.le,mn,mul_nonneg vpos.le mn]
  have ea := energy f hf
  have eb := energy (fun _ => 1) ones
  have prod : errorFactor X h δ=(m+b)/δ^2 := by
    dsimp [errorFactor,m,b,L,v]
    rw [Real.rpow_neg lp.le]; ring
  have de : δ^2≤9 := by nlinarith only [pow_le_pow_left₀ del.le d3 2]
  have border : 10*X*R+1≤99*X*errorFactor X h δ := by
    rw [prod]
    have part : 10*X*R+1≤11*X*b := by nlinarith only [unit,mul_le_mul_of_nonneg_left Rb xp.le]
    apply part.trans
    rw [show 99*X*((m+b)/δ^2)=99*X*(m+b)/δ^2 by ring,le_div_iff₀ (sq_pos_of_pos del)]
    nlinarith only [mul_le_mul_of_nonneg_left de (by positivity : 0≤X*b),mul_nonneg xp.le mn]
  apply count.trans
  change 10*X*R+1+32400*X/δ^2*_≤K*X*errorFactor X h δ
  calc
    _ ≤ 99*X*errorFactor X h δ+(32400*X/δ^2)*(Z*(m+b)+Z*(m+b)) := add_le_add border (mul_le_mul_of_nonneg_left (add_le_add ea eb) (by positivity))
    _ = _ := by dsimp [K]; rw [prod]; ring
end MR2016
