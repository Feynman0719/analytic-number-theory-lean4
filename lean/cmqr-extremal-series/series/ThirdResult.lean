import ThirdCells0
import ThirdCells1
import ThirdCells2
import ThirdCells3
import ThirdCells4
import ThirdInteger
import PackedCover
open Real FourierTransform SplineGap
noncomputable section
namespace CMQR.ThirdDual
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem positive (u : ℝ) (hu : 0≤u) (ht : u≤1) : 0≤zval (gap (ab p).1 (ab p).2) u := by
  rw [abCheck]; change 0≤zval (gap aa bb) u
  rw [gapIdentity]
  by_cases h0 : u*2048<1
  · exact chartPointSound gg 0 1 2048 (by decide) point0 u (by norm_num; linarith) h0
  by_cases h1 : u*2048<2
  · exact chartPointSound gg 1 2 2048 (by decide) point1 u (by norm_num; linarith) h1
  by_cases h2 : u*2048<3
  · exact chartPointSound gg 2 3 2048 (by decide) point2 u (by norm_num; linarith) h2
  by_cases h3 : u*2048<4
  · exact chartPointSound gg 3 4 2048 (by decide) point3 u (by norm_num; linarith) h3
  by_cases h4 : u*512<2
  · exact chartPointSound gg 1 2 512 (by decide) point4 u (by norm_num; linarith) h4
  by_cases h5 : u*256<2
  · exact chartPointSound gg 1 2 256 (by decide) point5 u (by norm_num; linarith) h5
  by_cases h6 : u*128<2
  · exact chartPointSound gg 1 2 128 (by decide) point6 u (by norm_num; linarith) h6
  by_cases h7 : u*1024<17
  · exact chartPointSound gg 16 17 1024 (by decide) point7 u (by norm_num; linarith) h7
  by_cases h8 : u*1024<18
  · exact chartPointSound gg 17 18 1024 (by decide) point8 u (by norm_num; linarith) h8
  by_cases h9 : u*512<10
  · exact chartPointSound gg 9 10 512 (by decide) point9 u (by norm_num; linarith) h9
  by_cases h10 : u*256<6
  · exact chartPointSound gg 5 6 256 (by decide) point10 u (by norm_num; linarith) h10
  by_cases h11 : u*128<4
  · exact chartPointSound gg 3 4 128 (by decide) point11 u (by norm_num; linarith) h11
  by_cases h12 : u*32<2
  · exact chartPointSound gg 1 2 32 (by decide) point12 u (by norm_num; linarith) h12
  by_cases h13 : u*128<9
  · exact chartPointSound gg 8 9 128 (by decide) point13 u (by norm_num; linarith) h13
  by_cases h14 : u*256<19
  · exact chartPointSound gg 18 19 256 (by decide) point14 u (by norm_num; linarith) h14
  by_cases h15 : u*512<39
  · exact chartPointSound gg 38 39 512 (by decide) point15 u (by norm_num; linarith) h15
  by_cases h16 : u*2048<157
  · exact chartPointSound gg 156 157 2048 (by decide) point16 u (by norm_num; linarith) h16
  by_cases h17 : u*2048<158
  · exact chartPointSound gg 157 158 2048 (by decide) point17 u (by norm_num; linarith) h17
  by_cases h18 : u*1024<80
  · exact chartPointSound gg 79 80 1024 (by decide) point18 u (by norm_num; linarith) h18
  by_cases h19 : u*64<6
  · exact chartPointSound gg 5 6 64 (by decide) point19 u (by norm_num; linarith) h19
  by_cases h20 : u*32<4
  · exact chartPointSound gg 3 4 32 (by decide) point20 u (by norm_num; linarith) h20
  by_cases h21 : u*8<2
  · exact chartPointSound gg 1 2 8 (by decide) point21 u (by norm_num; linarith) h21
  by_cases h22 : u*4<2
  · exact chartPointSound gg 1 2 4 (by decide) point22 u (by norm_num; linarith) h22
  by_cases h23 : u*4<3
  · exact chartPointSound gg 2 3 4 (by decide) point23 u (by norm_num; linarith) h23
  by_cases h24 : u*8<7
  · exact chartPointSound gg 6 7 8 (by decide) point24 u (by norm_num; linarith) h24
  by_cases h25 : u*8<8
  · exact chartPointSound gg 7 8 8 (by decide) point25 u (by norm_num; linarith) h25
  obtain rfl : u=1 := by linarith
  rw [Staircase.valueSpec]; exact_mod_cast (by decide +kernel : 0≤Staircase.valueOne gg)
theorem bound (x : ℝ) : 2*π*‖𝓕 (fun t => (stair delta vs 1 0 t:ℂ)) x‖ ≤ (3211881/2500000) :=
  stairNormOfData vs p (by decide +kernel) (by decide +kernel) positive x
end CMQR.ThirdDual
namespace CMQR
open ThirdDual in
theorem D_third_two_sided : 605844/1000000 < D (1/3) ∧ D (1/3) < 609480801/1000000000 := by
  have hp : (0:ℝ)<ThirdInteger.L := by exact_mod_cast (by decide +kernel : 0<ThirdInteger.L)
  have pos : 0<C (1/3) := by simpa [ThirdInteger.k] using hp.trans_le ThirdInteger.lower
  have box := stairBox ThirdDual.delta (by norm_num [ThirdDual.delta]) vs (1/3) (by norm_num)
    (by decide +kernel : ∀ v∈vs, -((1/3):ℚ)≤v ∧ v≤1)
  have hc : C (1/3)≤2*π*((3211881/2500000)/(2*π)) := by
    apply weakDual (stairInt ThirdDual.delta vs 1 0)
    · intro t; simpa using box t
    · intro x; apply (le_div_iff₀ (by positivity)).2; linarith [bound x]
  have top : C (1/3)≤(3211881/2500000) := by convert hc using 1; field_simp [pi_pos.ne']
  refine ⟨?_,by simpa [ThirdInteger.k] using ThirdInteger.numerical⟩
  rw [D,lt_inv_comm₀ (by norm_num) (sq_pos_of_pos pos)]
  have sq := sq_le_sq' (by linarith : -((3211881/2500000):ℝ)≤C (1/3)) top
  norm_num at sq ⊢; linarith
end CMQR
