import TailPrimalPlus
import TailCheck
namespace PrimeTail.PrimalPlus
open W8Bernstein Packed
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
theorem lower (x : ℝ) (hl : -1 ≤ x) (hr : x < 1) : 0 ≤ eval powerCoeffs x := by
  by_cases h0 : x*128 < -126
  · apply nonnegative_interval (-128) (-126) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [hl]
    · exact h0
  by_cases h1 : x*512 < -502
  · apply nonnegative_interval (-504) (-502) 512 (2^1254) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h0]
    · exact h1
  by_cases h2 : x*512 < -500
  · apply nonnegative_interval (-502) (-500) 512 (2^1254) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h1]
    · exact h2
  by_cases h3 : x*256 < -248
  · apply nonnegative_interval (-250) (-248) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h2]
    · exact h3
  by_cases h4 : x*128 < -122
  · apply nonnegative_interval (-124) (-122) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h3]
    · exact h4
  by_cases h5 : x*256 < -242
  · apply nonnegative_interval (-244) (-242) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h4]
    · exact h5
  by_cases h6 : x*512 < -482
  · apply nonnegative_interval (-484) (-482) 512 (2^1254) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h5]
    · exact h6
  by_cases h7 : x*512 < -480
  · apply nonnegative_interval (-482) (-480) 512 (2^1254) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h6]
    · exact h7
  by_cases h8 : x*32 < -28
  · apply nonnegative_interval (-30) (-28) 32 (2^818) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h7]
    · exact h8
  by_cases h9 : x*32 < -26
  · apply nonnegative_interval (-28) (-26) 32 (2^818) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h8]
    · exact h9
  by_cases h10 : x*64 < -50
  · apply nonnegative_interval (-52) (-50) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h9]
    · exact h10
  by_cases h11 : x*128 < -98
  · apply nonnegative_interval (-100) (-98) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h10]
    · exact h11
  by_cases h12 : x*256 < -194
  · apply nonnegative_interval (-196) (-194) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h11]
    · exact h12
  by_cases h13 : x*256 < -192
  · apply nonnegative_interval (-194) (-192) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h12]
    · exact h13
  by_cases h14 : x*64 < -46
  · apply nonnegative_interval (-48) (-46) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h13]
    · exact h14
  by_cases h15 : x*64 < -44
  · apply nonnegative_interval (-46) (-44) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h14]
    · exact h15
  by_cases h16 : x*64 < -42
  · apply nonnegative_interval (-44) (-42) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h15]
    · exact h16
  by_cases h17 : x*256 < -166
  · apply nonnegative_interval (-168) (-166) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h16]
    · exact h17
  by_cases h18 : x*256 < -164
  · apply nonnegative_interval (-166) (-164) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h17]
    · exact h18
  by_cases h19 : x*128 < -80
  · apply nonnegative_interval (-82) (-80) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h18]
    · exact h19
  by_cases h20 : x*16 < -8
  · apply nonnegative_interval (-10) (-8) 16 (2^709) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h19]
    · exact h20
  by_cases h21 : x*16 < -6
  · apply nonnegative_interval (-8) (-6) 16 (2^709) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h20]
    · exact h21
  by_cases h22 : x*128 < -46
  · apply nonnegative_interval (-48) (-46) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h21]
    · exact h22
  by_cases h23 : x*256 < -90
  · apply nonnegative_interval (-92) (-90) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h22]
    · exact h23
  by_cases h24 : x*512 < -178
  · apply nonnegative_interval (-180) (-178) 512 (2^1254) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h23]
    · exact h24
  by_cases h25 : x*1024 < -354
  · apply nonnegative_interval (-356) (-354) 1024 (2^1363) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h24]
    · exact h25
  by_cases h26 : x*2048 < -706
  · apply nonnegative_interval (-708) (-706) 2048 (2^1472) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h25]
    · exact h26
  by_cases h27 : x*2048 < -704
  · apply nonnegative_interval (-706) (-704) 2048 (2^1472) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h26]
    · exact h27
  by_cases h28 : x*64 < -20
  · apply nonnegative_interval (-22) (-20) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h27]
    · exact h28
  by_cases h29 : x*64 < -18
  · apply nonnegative_interval (-20) (-18) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h28]
    · exact h29
  by_cases h30 : x*64 < -16
  · apply nonnegative_interval (-18) (-16) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h29]
    · exact h30
  by_cases h31 : x*32 < -6
  · apply nonnegative_interval (-8) (-6) 32 (2^818) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h30]
    · exact h31
  by_cases h32 : x*32 < -4
  · apply nonnegative_interval (-6) (-4) 32 (2^818) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h31]
    · exact h32
  by_cases h33 : x*16 < 0
  · apply nonnegative_interval (-2) (0) 16 (2^709) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h32]
    · exact h33
  by_cases h34 : x*16 < 2
  · apply nonnegative_interval (0) (2) 16 (2^709) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h33]
    · exact h34
  by_cases h35 : x*64 < 10
  · apply nonnegative_interval (8) (10) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h34]
    · exact h35
  by_cases h36 : x*128 < 22
  · apply nonnegative_interval (20) (22) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h35]
    · exact h36
  by_cases h37 : x*128 < 24
  · apply nonnegative_interval (22) (24) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h36]
    · exact h37
  by_cases h38 : x*32 < 8
  · apply nonnegative_interval (6) (8) 32 (2^818) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h37]
    · exact h38
  by_cases h39 : x*32 < 10
  · apply nonnegative_interval (8) (10) 32 (2^818) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h38]
    · exact h39
  by_cases h40 : x*32 < 12
  · apply nonnegative_interval (10) (12) 32 (2^818) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h39]
    · exact h40
  by_cases h41 : x*16 < 8
  · apply nonnegative_interval (6) (8) 16 (2^709) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h40]
    · exact h41
  by_cases h42 : x*16 < 10
  · apply nonnegative_interval (8) (10) 16 (2^709) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h41]
    · exact h42
  by_cases h43 : x*64 < 42
  · apply nonnegative_interval (40) (42) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h42]
    · exact h43
  by_cases h44 : x*64 < 44
  · apply nonnegative_interval (42) (44) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h43]
    · exact h44
  by_cases h45 : x*64 < 46
  · apply nonnegative_interval (44) (46) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h44]
    · exact h45
  by_cases h46 : x*128 < 94
  · apply nonnegative_interval (92) (94) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h45]
    · exact h46
  by_cases h47 : x*128 < 96
  · apply nonnegative_interval (94) (96) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h46]
    · exact h47
  by_cases h48 : x*16 < 14
  · apply nonnegative_interval (12) (14) 16 (2^709) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h47]
    · exact h48
  by_cases h49 : x*32 < 30
  · apply nonnegative_interval (28) (30) 32 (2^818) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h48]
    · exact h49
  by_cases h50 : x*256 < 242
  · apply nonnegative_interval (240) (242) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h49]
    · exact h50
  by_cases h51 : x*256 < 244
  · apply nonnegative_interval (242) (244) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h50]
    · exact h51
  by_cases h52 : x*128 < 124
  · apply nonnegative_interval (122) (124) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h51]
    · exact h52
  by_cases h53 : x*128 < 126
  · apply nonnegative_interval (124) (126) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h52]
    · exact h53
  by_cases h54 : x*128 < 128
  · apply nonnegative_interval (126) (128) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h53]
    · exact h54
  linarith
end PrimeTail.PrimalPlus
