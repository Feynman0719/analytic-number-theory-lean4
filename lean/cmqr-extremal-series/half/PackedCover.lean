import PackedCells0
import PackedCells1
import PackedCells2
import PackedCells3
import PackedCells4
import PackedCells5
import PackedCells6
import StairTransformCheck
import PackedShape
open SplineGap
noncomputable section
namespace CMQR.Staircase
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
def valueOne : List ℤ → ℤ
  | [] => 0
  | a::p => a+valueOne p
theorem valueSpec (p : List ℤ) : zval p 1 = valueOne p := by
  induction p with
  | nil => simp [zval,valueOne]
  | cons a p ih => simp [zval,valueOne,ih]
theorem positive (u : ℝ) (hu : 0≤u) (ht : u≤1) : 0≤zval (gap (ab p).1 (ab p).2) u := by
  rw [abCheck]; change 0≤zval (gap aa bb) u
  rw [gapIdentity]
  by_cases h0 : u*512<1
  · exact chartPointSound gg 0 1 512 (by decide) point0 u (by norm_num; linarith) h0
  by_cases h1 : u*512<2
  · exact chartPointSound gg 1 2 512 (by decide) point1 u (by norm_num; linarith) h1
  by_cases h2 : u*256<2
  · exact chartPointSound gg 1 2 256 (by decide) point2 u (by norm_num; linarith) h2
  by_cases h3 : u*1024<9
  · exact chartPointSound gg 8 9 1024 (by decide) point3 u (by norm_num; linarith) h3
  by_cases h4 : u*1024<10
  · exact chartPointSound gg 9 10 1024 (by decide) point4 u (by norm_num; linarith) h4
  by_cases h5 : u*512<6
  · exact chartPointSound gg 5 6 512 (by decide) point5 u (by norm_num; linarith) h5
  by_cases h6 : u*256<4
  · exact chartPointSound gg 3 4 256 (by decide) point6 u (by norm_num; linarith) h6
  by_cases h7 : u*128<3
  · exact chartPointSound gg 2 3 128 (by decide) point7 u (by norm_num; linarith) h7
  by_cases h8 : u*512<13
  · exact chartPointSound gg 12 13 512 (by decide) point8 u (by norm_num; linarith) h8
  by_cases h9 : u*1024<27
  · exact chartPointSound gg 26 27 1024 (by decide) point9 u (by norm_num; linarith) h9
  by_cases h10 : u*1024<28
  · exact chartPointSound gg 27 28 1024 (by decide) point10 u (by norm_num; linarith) h10
  by_cases h11 : u*256<8
  · exact chartPointSound gg 7 8 256 (by decide) point11 u (by norm_num; linarith) h11
  by_cases h12 : u*64<3
  · exact chartPointSound gg 2 3 64 (by decide) point12 u (by norm_num; linarith) h12
  by_cases h13 : u*128<7
  · exact chartPointSound gg 6 7 128 (by decide) point13 u (by norm_num; linarith) h13
  by_cases h14 : u*512<29
  · exact chartPointSound gg 28 29 512 (by decide) point14 u (by norm_num; linarith) h14
  by_cases h15 : u*512<30
  · exact chartPointSound gg 29 30 512 (by decide) point15 u (by norm_num; linarith) h15
  by_cases h16 : u*256<16
  · exact chartPointSound gg 15 16 256 (by decide) point16 u (by norm_num; linarith) h16
  by_cases h17 : u*256<17
  · exact chartPointSound gg 16 17 256 (by decide) point17 u (by norm_num; linarith) h17
  by_cases h18 : u*512<35
  · exact chartPointSound gg 34 35 512 (by decide) point18 u (by norm_num; linarith) h18
  by_cases h19 : u*512<36
  · exact chartPointSound gg 35 36 512 (by decide) point19 u (by norm_num; linarith) h19
  by_cases h20 : u*128<10
  · exact chartPointSound gg 9 10 128 (by decide) point20 u (by norm_num; linarith) h20
  by_cases h21 : u*64<6
  · exact chartPointSound gg 5 6 64 (by decide) point21 u (by norm_num; linarith) h21
  by_cases h22 : u*32<4
  · exact chartPointSound gg 3 4 32 (by decide) point22 u (by norm_num; linarith) h22
  by_cases h23 : u*128<17
  · exact chartPointSound gg 16 17 128 (by decide) point23 u (by norm_num; linarith) h23
  by_cases h24 : u*1024<137
  · exact chartPointSound gg 136 137 1024 (by decide) point24 u (by norm_num; linarith) h24
  by_cases h25 : u*1024<138
  · exact chartPointSound gg 137 138 1024 (by decide) point25 u (by norm_num; linarith) h25
  by_cases h26 : u*512<70
  · exact chartPointSound gg 69 70 512 (by decide) point26 u (by norm_num; linarith) h26
  by_cases h27 : u*256<36
  · exact chartPointSound gg 35 36 256 (by decide) point27 u (by norm_num; linarith) h27
  by_cases h28 : u*64<10
  · exact chartPointSound gg 9 10 64 (by decide) point28 u (by norm_num; linarith) h28
  by_cases h29 : u*32<6
  · exact chartPointSound gg 5 6 32 (by decide) point29 u (by norm_num; linarith) h29
  by_cases h30 : u*16<4
  · exact chartPointSound gg 3 4 16 (by decide) point30 u (by norm_num; linarith) h30
  by_cases h31 : u*4<2
  · exact chartPointSound gg 1 2 4 (by decide) point31 u (by norm_num; linarith) h31
  by_cases h32 : u*4<3
  · exact chartPointSound gg 2 3 4 (by decide) point32 u (by norm_num; linarith) h32
  by_cases h33 : u*8<7
  · exact chartPointSound gg 6 7 8 (by decide) point33 u (by norm_num; linarith) h33
  by_cases h34 : u*8<8
  · exact chartPointSound gg 7 8 8 (by decide) point34 u (by norm_num; linarith) h34
  obtain rfl : u=1 := by linarith
  rw [valueSpec]; exact_mod_cast (by decide +kernel : 0≤valueOne gg)
end CMQR.Staircase
