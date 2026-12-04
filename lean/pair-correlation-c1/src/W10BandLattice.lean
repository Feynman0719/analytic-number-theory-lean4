module

public import W10BandMeasure
public import W10DualGridPeriod
public import W10DualVertexBase

@[expose] public section

namespace W10BandMesh
open Set MeasureTheory W10DualFixedPoint
open scoped ENNReal
noncomputable section

/-- The finite cell uses one copy of each folded grid weight. -/
def vertex (n s den : ℕ) (a v : Array ℕ) (j : Fin n) : Measure ℝ :=
  W10DualVertex.base ((a[foldIndex n j.val]! : ℝ) / den) ((v[foldIndex n j.val]! : ℝ) / den) (1/(s:ℝ))

private theorem translated_density (g : ℝ → ℝ≥0∞) (hg : Measurable g) (t : ℝ) :
    (volume.withDensity g).map (fun x : ℝ => x+t) = volume.withDensity (fun x => g (x-t)) := by
  have hp := measurePreserving_add_right (volume : Measure ℝ) t
  ext1 A hA
  rw [Measure.map_apply hp.measurable hA, withDensity_apply _ (hp.measurable hA),
    withDensity_apply _ hA]
  simpa only [Function.comp_apply,add_sub_cancel_right] using hp.setLIntegral_comp_preimage hA
    (hg.comp (measurable_id.sub measurable_const) : Measurable (fun x : ℝ => g (x-t)))

theorem lattice_eq (n s den : ℕ) [NeZero n] (hs : 0 < s) (a v : Array ℕ) :
    W10DualGridPeriod.lattice (vertex n s den a v) (1/(s:ℝ)) = gridMeasure n s den a v := by
  unfold W10DualGridPeriod.lattice gridMeasure
  congr 1
  funext k
  have hN : (0:ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hk : ((Int.divModEquiv n k).2).val = (k % (n:ℤ)).toNat := by
    simp only [Int.divModEquiv_apply,Fin.val_ofNat,Int.natMod]
    apply Nat.mod_eq_of_lt
    have := Int.emod_nonneg k hN.ne'
    have := Int.emod_lt_of_pos k hN
    omega
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  let F := fun x : ℝ => x+(k:ℝ)*(1/(s:ℝ))
  have hF : Measurable F := by dsimp [F]; fun_prop
  have he (x : ℝ) : W10DualVertex.tent (1/(s:ℝ)) (x-(k:ℝ)*(1/(s:ℝ))) = hat ((s:ℝ)*x) k := by
    unfold W10DualVertex.tent hat
    have ha : |x-(k:ℝ)*(1/(s:ℝ))| *(s:ℝ) = |(s:ℝ)*x-k| := by
      calc
        _ = |(x-(k:ℝ)*(1/(s:ℝ)))*(s:ℝ)| := by rw [abs_mul,abs_of_pos hs']
        _ = _ := by congr 1; field_simp
    rw [div_div_eq_mul_div,div_one,ha]
  change (vertex n s den a v ((Int.divModEquiv n k).2)).map F = _
  simp only [vertex,W10DualVertex.base,hk,Measure.map_add _ _ hF,
    Measure.map_smul _ hF.aemeasurable,Measure.map_dirac' hF]
  change _ • Measure.dirac (F 0) + (volume.withDensity (fun x : ℝ => ENNReal.ofReal
      (w n den v k * W10DualVertex.tent (1/(s:ℝ)) x))).map F = _
  have hF0 : F 0 = (k:ℝ)/(s:ℝ) := by dsimp [F]; ring
  rw [hF0,translated_density (fun x => ENNReal.ofReal (w n den v k * W10DualVertex.tent (1/(s:ℝ)) x))
    (by dsimp [W10DualVertex.tent]; fun_prop) ((k:ℝ)*(1/(s:ℝ)))]
  simp only [he,w,index]

theorem spectral_eq (n s den : ℕ) [NeZero n] (hs : 0 < s) (p : ℝ) (hp : 0 < p)
    (hper : (n:ℝ)*(1/(s:ℝ)) = p) (a v : Array ℕ) :
    W10DualWholePairing.spectralMeasure p (W10DualGridPeriod.cell (vertex n s den a v) (1/(s:ℝ)) p) =
      gridMeasure n s den a v :=
  (W10DualGridPeriod.identify _ _ _ hp hper).trans (lattice_eq n s den hs a v)

theorem spectral_restriction20 :
    CellRestriction (W10DualWholePairing.spectralMeasure 20 (W10DualGridPeriod.cell
      (vertex 400 20 200000000000 Grid20.atoms Grid20.knots) (1/20) 20)) := by
  have he := spectral_eq 400 20 200000000000 (by decide) 20 (by norm_num) (by norm_num) Grid20.atoms Grid20.knots
  norm_num only [Nat.cast_ofNat] at he
  rw [he]
  exact grid20_restriction

theorem spectral_restriction24 :
    CellRestriction (W10DualWholePairing.spectralMeasure 24 (W10DualGridPeriod.cell
      (vertex 384 16 160000000000 Grid24.atoms Grid24.knots) (1/16) 24)) := by
  have he := spectral_eq 384 16 160000000000 (by decide) 24 (by norm_num) (by norm_num) Grid24.atoms Grid24.knots
  norm_num only [Nat.cast_ofNat] at he
  rw [he]
  exact grid24_restriction

end
end W10BandMesh
