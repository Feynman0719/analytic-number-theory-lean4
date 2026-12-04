import APCells0
import APCells1
import APCells2
import APInteger
import PackedCover
open Real FourierTransform SplineGap
noncomputable section
namespace CMQR.APDual
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem positive (u : ℝ) (hu : 0≤u) (ht : u≤1) : 0≤zval (gap (ab p).1 (ab p).2) u := by
  rw [abCheck]; change 0≤zval (gap aa bb) u
  rw [gapIdentity]
  by_cases h0 : u*512<1
  · exact chartPointSound gg 0 1 512 (by decide) point0 u (by norm_num; linarith) h0
  by_cases h1 : u*1024<3
  · exact chartPointSound gg 2 3 1024 (by decide) point1 u (by norm_num; linarith) h1
  by_cases h2 : u*1024<4
  · exact chartPointSound gg 3 4 1024 (by decide) point2 u (by norm_num; linarith) h2
  by_cases h3 : u*512<3
  · exact chartPointSound gg 2 3 512 (by decide) point3 u (by norm_num; linarith) h3
  by_cases h4 : u*1024<7
  · exact chartPointSound gg 6 7 1024 (by decide) point4 u (by norm_num; linarith) h4
  by_cases h5 : u*1024<8
  · exact chartPointSound gg 7 8 1024 (by decide) point5 u (by norm_num; linarith) h5
  by_cases h6 : u*128<2
  · exact chartPointSound gg 1 2 128 (by decide) point6 u (by norm_num; linarith) h6
  by_cases h7 : u*64<2
  · exact chartPointSound gg 1 2 64 (by decide) point7 u (by norm_num; linarith) h7
  by_cases h8 : u*32<2
  · exact chartPointSound gg 1 2 32 (by decide) point8 u (by norm_num; linarith) h8
  by_cases h9 : u*16<2
  · exact chartPointSound gg 1 2 16 (by decide) point9 u (by norm_num; linarith) h9
  by_cases h10 : u*8<2
  · exact chartPointSound gg 1 2 8 (by decide) point10 u (by norm_num; linarith) h10
  by_cases h11 : u*4<2
  · exact chartPointSound gg 1 2 4 (by decide) point11 u (by norm_num; linarith) h11
  by_cases h12 : u*4<3
  · exact chartPointSound gg 2 3 4 (by decide) point12 u (by norm_num; linarith) h12
  by_cases h13 : u*8<7
  · exact chartPointSound gg 6 7 8 (by decide) point13 u (by norm_num; linarith) h13
  by_cases h14 : u*8<8
  · exact chartPointSound gg 7 8 8 (by decide) point14 u (by norm_num; linarith) h14
  obtain rfl : u=1 := by linarith
  rw [Staircase.valueSpec]; exact_mod_cast (by decide +kernel : 0≤Staircase.valueOne gg)
theorem bound (x : ℝ) : 2*π*‖𝓕 (fun t => (stair delta vs 1 0 t:ℂ)) x‖ ≤ (5310647/5000000) :=
  stairNormOfData vs p (by decide +kernel) (by decide +kernel) positive x
end CMQR.APDual
namespace CMQR
open APDual in
theorem D_three_two_sided : 886431/1000000 < D 3 ∧ D 3 < 886591000/1000000000 := by
  have hp : (0:ℝ)<APInteger.L := by exact_mod_cast (by decide +kernel : 0<APInteger.L)
  have pos : 0<C 3 := by simpa [APInteger.k] using hp.trans_le APInteger.lower
  have box := stairBox APDual.delta (by norm_num [APDual.delta]) vs 3 (by norm_num)
    (by decide +kernel : ∀ v∈vs, -(3:ℚ)≤v ∧ v≤1)
  have hc : C 3≤2*π*((5310647/5000000)/(2*π)) := by
    apply weakDual (stairInt APDual.delta vs 1 0)
    · intro t; simpa using box t
    · intro x; apply (le_div_iff₀ (by positivity)).2; linarith [bound x]
  have top : C 3≤(5310647/5000000) := by convert hc using 1; field_simp [pi_pos.ne']
  refine ⟨?_,by simpa [APInteger.k] using APInteger.numerical⟩
  rw [D,lt_inv_comm₀ (by norm_num) (sq_pos_of_pos pos)]
  have sq := sq_le_sq' (by linarith : -((5310647/5000000):ℝ)≤C 3) top
  norm_num at sq ⊢; linarith
end CMQR
