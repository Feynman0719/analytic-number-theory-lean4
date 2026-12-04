import TailDualMinus
import TailCheck
namespace PrimeTail.DualMinus
open W8Bernstein Packed
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
theorem lower (x : ℝ) (hl : -1 ≤ x) (hr : x < 1) : 0 ≤ eval powerCoeffs x := by
  by_cases h0 : x*512 < -510
  · apply nonnegative_interval (-512) (-510) 512 (2^1252) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [hl]
    · exact h0
  by_cases h1 : x*1024 < -1018
  · apply nonnegative_interval (-1020) (-1018) 1024 (2^1361) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h0]
    · exact h1
  by_cases h2 : x*1024 < -1016
  · apply nonnegative_interval (-1018) (-1016) 1024 (2^1361) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h1]
    · exact h2
  by_cases h3 : x*256 < -252
  · apply nonnegative_interval (-254) (-252) 256 (2^1143) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h2]
    · exact h3
  by_cases h4 : x*128 < -124
  · apply nonnegative_interval (-126) (-124) 128 (2^1034) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h3]
    · exact h4
  by_cases h5 : x*64 < -60
  · apply nonnegative_interval (-62) (-60) 64 (2^925) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h4]
    · exact h5
  by_cases h6 : x*128 < -118
  · apply nonnegative_interval (-120) (-118) 128 (2^1034) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h5]
    · exact h6
  by_cases h7 : x*256 < -234
  · apply nonnegative_interval (-236) (-234) 256 (2^1143) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h6]
    · exact h7
  by_cases h8 : x*256 < -232
  · apply nonnegative_interval (-234) (-232) 256 (2^1143) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h7]
    · exact h8
  by_cases h9 : x*64 < -56
  · apply nonnegative_interval (-58) (-56) 64 (2^925) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h8]
    · exact h9
  by_cases h10 : x*32 < -26
  · apply nonnegative_interval (-28) (-26) 32 (2^816) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h9]
    · exact h10
  by_cases h11 : x*64 < -50
  · apply nonnegative_interval (-52) (-50) 64 (2^925) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h10]
    · exact h11
  by_cases h12 : x*64 < -48
  · apply nonnegative_interval (-50) (-48) 64 (2^925) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h11]
    · exact h12
  by_cases h13 : x*16 < -10
  · apply nonnegative_interval (-12) (-10) 16 (2^707) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h12]
    · exact h13
  by_cases h14 : x*64 < -38
  · apply nonnegative_interval (-40) (-38) 64 (2^925) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h13]
    · exact h14
  by_cases h15 : x*64 < -36
  · apply nonnegative_interval (-38) (-36) 64 (2^925) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h14]
    · exact h15
  by_cases h16 : x*32 < -16
  · apply nonnegative_interval (-18) (-16) 32 (2^816) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h15]
    · exact h16
  by_cases h17 : x*16 < -6
  · apply nonnegative_interval (-8) (-6) 16 (2^707) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h16]
    · exact h17
  by_cases h18 : x*16 < -4
  · apply nonnegative_interval (-6) (-4) 16 (2^707) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h17]
    · exact h18
  by_cases h19 : x*32 < -6
  · apply nonnegative_interval (-8) (-6) 32 (2^816) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h18]
    · exact h19
  by_cases h20 : x*32 < -4
  · apply nonnegative_interval (-6) (-4) 32 (2^816) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h19]
    · exact h20
  by_cases h21 : x*32 < -2
  · apply nonnegative_interval (-4) (-2) 32 (2^816) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h20]
    · exact h21
  by_cases h22 : x*32 < 0
  · apply nonnegative_interval (-2) (0) 32 (2^816) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h21]
    · exact h22
  by_cases h23 : x*32 < 2
  · apply nonnegative_interval (0) (2) 32 (2^816) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h22]
    · exact h23
  by_cases h24 : x*32 < 4
  · apply nonnegative_interval (2) (4) 32 (2^816) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h23]
    · exact h24
  by_cases h25 : x*64 < 10
  · apply nonnegative_interval (8) (10) 64 (2^925) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h24]
    · exact h25
  by_cases h26 : x*64 < 12
  · apply nonnegative_interval (10) (12) 64 (2^925) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h25]
    · exact h26
  by_cases h27 : x*32 < 8
  · apply nonnegative_interval (6) (8) 32 (2^816) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h26]
    · exact h27
  by_cases h28 : x*16 < 6
  · apply nonnegative_interval (4) (6) 16 (2^707) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h27]
    · exact h28
  by_cases h29 : x*16 < 8
  · apply nonnegative_interval (6) (8) 16 (2^707) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h28]
    · exact h29
  by_cases h30 : x*32 < 18
  · apply nonnegative_interval (16) (18) 32 (2^816) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h29]
    · exact h30
  by_cases h31 : x*64 < 38
  · apply nonnegative_interval (36) (38) 64 (2^925) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h30]
    · exact h31
  by_cases h32 : x*256 < 154
  · apply nonnegative_interval (152) (154) 256 (2^1143) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h31]
    · exact h32
  by_cases h33 : x*256 < 156
  · apply nonnegative_interval (154) (156) 256 (2^1143) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h32]
    · exact h33
  by_cases h34 : x*128 < 80
  · apply nonnegative_interval (78) (80) 128 (2^1034) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h33]
    · exact h34
  by_cases h35 : x*16 < 12
  · apply nonnegative_interval (10) (12) 16 (2^707) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h34]
    · exact h35
  by_cases h36 : x*64 < 50
  · apply nonnegative_interval (48) (50) 64 (2^925) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h35]
    · exact h36
  by_cases h37 : x*64 < 52
  · apply nonnegative_interval (50) (52) 64 (2^925) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h36]
    · exact h37
  by_cases h38 : x*32 < 28
  · apply nonnegative_interval (26) (28) 32 (2^816) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h37]
    · exact h38
  by_cases h39 : x*64 < 58
  · apply nonnegative_interval (56) (58) 64 (2^925) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h38]
    · exact h39
  by_cases h40 : x*256 < 234
  · apply nonnegative_interval (232) (234) 256 (2^1143) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h39]
    · exact h40
  by_cases h41 : x*512 < 470
  · apply nonnegative_interval (468) (470) 512 (2^1252) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h40]
    · exact h41
  by_cases h42 : x*512 < 472
  · apply nonnegative_interval (470) (472) 512 (2^1252) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h41]
    · exact h42
  by_cases h43 : x*128 < 120
  · apply nonnegative_interval (118) (120) 128 (2^1034) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h42]
    · exact h43
  by_cases h44 : x*64 < 62
  · apply nonnegative_interval (60) (62) 64 (2^925) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h43]
    · exact h44
  by_cases h45 : x*256 < 250
  · apply nonnegative_interval (248) (250) 256 (2^1143) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h44]
    · exact h45
  by_cases h46 : x*512 < 502
  · apply nonnegative_interval (500) (502) 512 (2^1252) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h45]
    · exact h46
  by_cases h47 : x*1024 < 1006
  · apply nonnegative_interval (1004) (1006) 1024 (2^1361) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h46]
    · exact h47
  by_cases h48 : x*4096 < 4026
  · apply nonnegative_interval (4024) (4026) 4096 (2^1579) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h47]
    · exact h48
  by_cases h49 : x*4096 < 4028
  · apply nonnegative_interval (4026) (4028) 4096 (2^1579) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h48]
    · exact h49
  by_cases h50 : x*2048 < 2016
  · apply nonnegative_interval (2014) (2016) 2048 (2^1470) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h49]
    · exact h50
  by_cases h51 : x*256 < 254
  · apply nonnegative_interval (252) (254) 256 (2^1143) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h50]
    · exact h51
  by_cases h52 : x*256 < 256
  · apply nonnegative_interval (254) (256) 256 (2^1143) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h51]
    · exact h52
  linarith
end PrimeTail.DualMinus
