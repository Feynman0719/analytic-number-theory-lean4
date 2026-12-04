import QuarterCells0
import QuarterCells1
import QuarterCells2
import QuarterCells3
import QuarterCells4
import QuarterCells5
import QuarterCells6
import QuarterInteger
import PackedCover
open Real FourierTransform SplineGap
noncomputable section
namespace CMQR.QuarterDual
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem positive (u : ℝ) (hu : 0≤u) (ht : u≤1) : 0≤zval (gap (ab p).1 (ab p).2) u := by
  rw [abCheck]; change 0≤zval (gap aa bb) u
  rw [gapIdentity]
  by_cases h0 : u*4096<1
  · exact chartPointSound gg 0 1 4096 (by decide) point0 u (by norm_num; linarith) h0
  by_cases h1 : u*4096<2
  · exact chartPointSound gg 1 2 4096 (by decide) point1 u (by norm_num; linarith) h1
  by_cases h2 : u*2048<2
  · exact chartPointSound gg 1 2 2048 (by decide) point2 u (by norm_num; linarith) h2
  by_cases h3 : u*4096<5
  · exact chartPointSound gg 4 5 4096 (by decide) point3 u (by norm_num; linarith) h3
  by_cases h4 : u*4096<6
  · exact chartPointSound gg 5 6 4096 (by decide) point4 u (by norm_num; linarith) h4
  by_cases h5 : u*2048<4
  · exact chartPointSound gg 3 4 2048 (by decide) point5 u (by norm_num; linarith) h5
  by_cases h6 : u*512<2
  · exact chartPointSound gg 1 2 512 (by decide) point6 u (by norm_num; linarith) h6
  by_cases h7 : u*256<2
  · exact chartPointSound gg 1 2 256 (by decide) point7 u (by norm_num; linarith) h7
  by_cases h8 : u*512<5
  · exact chartPointSound gg 4 5 512 (by decide) point8 u (by norm_num; linarith) h8
  by_cases h9 : u*1024<11
  · exact chartPointSound gg 10 11 1024 (by decide) point9 u (by norm_num; linarith) h9
  by_cases h10 : u*2048<23
  · exact chartPointSound gg 22 23 2048 (by decide) point10 u (by norm_num; linarith) h10
  by_cases h11 : u*4096<47
  · exact chartPointSound gg 46 47 4096 (by decide) point11 u (by norm_num; linarith) h11
  by_cases h12 : u*4096<48
  · exact chartPointSound gg 47 48 4096 (by decide) point12 u (by norm_num; linarith) h12
  by_cases h13 : u*256<4
  · exact chartPointSound gg 3 4 256 (by decide) point13 u (by norm_num; linarith) h13
  by_cases h14 : u*128<3
  · exact chartPointSound gg 2 3 128 (by decide) point14 u (by norm_num; linarith) h14
  by_cases h15 : u*256<7
  · exact chartPointSound gg 6 7 256 (by decide) point15 u (by norm_num; linarith) h15
  by_cases h16 : u*512<15
  · exact chartPointSound gg 14 15 512 (by decide) point16 u (by norm_num; linarith) h16
  by_cases h17 : u*1024<31
  · exact chartPointSound gg 30 31 1024 (by decide) point17 u (by norm_num; linarith) h17
  by_cases h18 : u*1024<32
  · exact chartPointSound gg 31 32 1024 (by decide) point18 u (by norm_num; linarith) h18
  by_cases h19 : u*64<3
  · exact chartPointSound gg 2 3 64 (by decide) point19 u (by norm_num; linarith) h19
  by_cases h20 : u*2048<97
  · exact chartPointSound gg 96 97 2048 (by decide) point20 u (by norm_num; linarith) h20
  by_cases h21 : u*2048<98
  · exact chartPointSound gg 97 98 2048 (by decide) point21 u (by norm_num; linarith) h21
  by_cases h22 : u*1024<50
  · exact chartPointSound gg 49 50 1024 (by decide) point22 u (by norm_num; linarith) h22
  by_cases h23 : u*512<26
  · exact chartPointSound gg 25 26 512 (by decide) point23 u (by norm_num; linarith) h23
  by_cases h24 : u*256<14
  · exact chartPointSound gg 13 14 256 (by decide) point24 u (by norm_num; linarith) h24
  by_cases h25 : u*128<8
  · exact chartPointSound gg 7 8 128 (by decide) point25 u (by norm_num; linarith) h25
  by_cases h26 : u*32<3
  · exact chartPointSound gg 2 3 32 (by decide) point26 u (by norm_num; linarith) h26
  by_cases h27 : u*64<7
  · exact chartPointSound gg 6 7 64 (by decide) point27 u (by norm_num; linarith) h27
  by_cases h28 : u*1024<113
  · exact chartPointSound gg 112 113 1024 (by decide) point28 u (by norm_num; linarith) h28
  by_cases h29 : u*1024<114
  · exact chartPointSound gg 113 114 1024 (by decide) point29 u (by norm_num; linarith) h29
  by_cases h30 : u*512<58
  · exact chartPointSound gg 57 58 512 (by decide) point30 u (by norm_num; linarith) h30
  by_cases h31 : u*256<30
  · exact chartPointSound gg 29 30 256 (by decide) point31 u (by norm_num; linarith) h31
  by_cases h32 : u*128<16
  · exact chartPointSound gg 15 16 128 (by decide) point32 u (by norm_num; linarith) h32
  by_cases h33 : u*16<3
  · exact chartPointSound gg 2 3 16 (by decide) point33 u (by norm_num; linarith) h33
  by_cases h34 : u*16<4
  · exact chartPointSound gg 3 4 16 (by decide) point34 u (by norm_num; linarith) h34
  by_cases h35 : u*4<2
  · exact chartPointSound gg 1 2 4 (by decide) point35 u (by norm_num; linarith) h35
  by_cases h36 : u*4<3
  · exact chartPointSound gg 2 3 4 (by decide) point36 u (by norm_num; linarith) h36
  by_cases h37 : u*8<7
  · exact chartPointSound gg 6 7 8 (by decide) point37 u (by norm_num; linarith) h37
  by_cases h38 : u*8<8
  · exact chartPointSound gg 7 8 8 (by decide) point38 u (by norm_num; linarith) h38
  obtain rfl : u=1 := by linarith
  rw [Staircase.valueSpec]; exact_mod_cast (by decide +kernel : 0≤Staircase.valueOne gg)
theorem bound (x : ℝ) : 2*π*‖𝓕 (fun t => (stair delta vs 1 0 t:ℂ)) x‖ ≤ (6629817/5000000) :=
  stairNormOfData vs p (by decide +kernel) (by decide +kernel) positive x
end CMQR.QuarterDual
namespace CMQR
open QuarterDual in
theorem D_quarter_two_sided : 568770/1000000 < D (1/4) ∧ D (1/4) < 572409190/1000000000 := by
  have hp : (0:ℝ)<QuarterInteger.L := by exact_mod_cast (by decide +kernel : 0<QuarterInteger.L)
  have pos : 0<C (1/4) := by simpa [QuarterInteger.k] using hp.trans_le QuarterInteger.lower
  have box := stairBox QuarterDual.delta (by norm_num [QuarterDual.delta]) vs (1/4) (by norm_num)
    (by decide +kernel : ∀ v∈vs, -((1/4):ℚ)≤v ∧ v≤1)
  have hc : C (1/4)≤2*π*((6629817/5000000)/(2*π)) := by
    apply weakDual (stairInt QuarterDual.delta vs 1 0)
    · intro t; simpa using box t
    · intro x; apply (le_div_iff₀ (by positivity)).2; linarith [bound x]
  have top : C (1/4)≤(6629817/5000000) := by convert hc using 1; field_simp [pi_pos.ne']
  refine ⟨?_,by simpa [QuarterInteger.k] using QuarterInteger.numerical⟩
  rw [D,lt_inv_comm₀ (by norm_num) (sq_pos_of_pos pos)]
  have sq := sq_le_sq' (by linarith : -((6629817/5000000):ℝ)≤C (1/4)) top
  norm_num at sq ⊢; linarith
end CMQR
