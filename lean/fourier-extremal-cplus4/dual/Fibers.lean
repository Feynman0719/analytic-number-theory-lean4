import Steps
open Real MeasureTheory FourierTransform Set Finset
noncomputable section
namespace SplineGap.Dual
def center (N : ℕ) (i : Fin N) : ℝ := ((i.val:ℝ)+1/2)/N
def fiberCoeff (N : ℕ) [NeZero N] (A : Fin N → ℝ) (z : ℤ) : ℝ :=
  A ((Int.divModEquiv N z).2)*S (((z:ℝ)+1/2)/N)^2
def chord (α v : ℝ) : ℂ := (1-Int.fract v : ℝ)*fourier ⌊v⌋ (α:UnitAddCircle) +
    (Int.fract v : ℝ)*fourier (⌊v⌋+1) (α:UnitAddCircle)

theorem fiberIntegral (N : ℕ) [NeZero N] {L : ℝ} (hL : 0<L) (A : Fin N → ℝ)
    (hi : Integrable (stepFunction L (fiberCoeff N A))) (x : ℝ) :
    (L:ℂ)*moment (stepFunction L (fiberCoeff N A)) (2*π*x) =
    ∑ i : Fin N, ((A i*S (x/L):ℝ):ℂ)*chord (center N i) (N*(x/L)) := by
  let u := x/L
  let c := fiberCoeff N A
  let term := fun j : ℤ => (c j:ℂ)*((S u:ℂ)*phase (2*π*u) ((j:ℝ)+1/2))
  let e := (Equiv.prodComm (Fin N) ℤ).trans (Int.divModEquiv N).symm
  have hs : HasSum term ((L:ℂ)*moment (stepFunction L c) (2*π*x)) := stepSeries hL c hi x
  have hp := e.hasSum_iff.mpr hs
  have one (i : Fin N) (l : ℤ) : term (e (i,l)) =
      ((A i*S u:ℝ):ℂ)*wavelet (N*u) (center N i + l) := by
    have hj : e (i,l) = l*(N:ℤ)+(i.val:ℤ) := Int.divModEquiv_symm_apply _ _
    have hres : (Int.divModEquiv N (e (i,l))).2=i := congrArg Prod.snd ((Int.divModEquiv N).apply_symm_apply (l,i))
    have hn : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
    have hz : ((e (i,l):ℝ)+1/2)/N = center N i+l := by
      rw [hj]; push_cast; unfold center; field_simp; ring
    have hp' : phase (2*π*u) ((e (i,l):ℝ)+1/2) = phase (2*π*(N*u)) (center N i + l) := by
      apply congrArg (fun z : ℝ => Complex.exp ((z:ℂ)*Complex.I))
      rw [←hz]
      field_simp
    unfold term c fiberCoeff wavelet
    rw [hres,hz,hp']
    push_cast
    ring
  have sumFiber (i : Fin N) : HasSum (fun l : ℤ => term (e (i,l)))
      (((A i*S u:ℝ):ℂ)*chord (center N i) (N*u)) := by
    simp_rw [one]
    have sh := hp.summable.prod_factor i
    change Summable (fun l : ℤ => term (e (i,l))) at sh
    simp_rw [one] at sh
    unfold chord
    rw [←sampledWave (center N i) (N*u)] 
    simpa only [tsum_mul_left] using sh.hasSum
  exact hp.prod_fiberwise sumFiber |>.tsum_eq.symm.trans (tsum_fintype _)
end SplineGap.Dual
