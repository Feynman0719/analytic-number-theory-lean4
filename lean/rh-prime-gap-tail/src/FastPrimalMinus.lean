import TailPrimalMinus
import TailCheck
namespace PrimeTail.PrimalMinus
open W8Bernstein Packed
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
theorem lower (x : ℝ) (hl : -1 ≤ x) (hr : x < 1) : 0 ≤ eval powerCoeffs x := by
  by_cases h0 : x*1024 < -1022
  · apply nonnegative_interval (-1024) (-1022) 1024 (2^1363) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [hl]
    · exact h0
  by_cases h1 : x*2048 < -2042
  · apply nonnegative_interval (-2044) (-2042) 2048 (2^1472) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h0]
    · exact h1
  by_cases h2 : x*2048 < -2040
  · apply nonnegative_interval (-2042) (-2040) 2048 (2^1472) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h1]
    · exact h2
  by_cases h3 : x*512 < -508
  · apply nonnegative_interval (-510) (-508) 512 (2^1254) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h2]
    · exact h3
  by_cases h4 : x*256 < -252
  · apply nonnegative_interval (-254) (-252) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h3]
    · exact h4
  by_cases h5 : x*128 < -124
  · apply nonnegative_interval (-126) (-124) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h4]
    · exact h5
  by_cases h6 : x*64 < -60
  · apply nonnegative_interval (-62) (-60) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h5]
    · exact h6
  by_cases h7 : x*64 < -58
  · apply nonnegative_interval (-60) (-58) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h6]
    · exact h7
  by_cases h8 : x*256 < -230
  · apply nonnegative_interval (-232) (-230) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h7]
    · exact h8
  by_cases h9 : x*256 < -228
  · apply nonnegative_interval (-230) (-228) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h8]
    · exact h9
  by_cases h10 : x*128 < -112
  · apply nonnegative_interval (-114) (-112) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h9]
    · exact h10
  by_cases h11 : x*64 < -54
  · apply nonnegative_interval (-56) (-54) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h10]
    · exact h11
  by_cases h12 : x*128 < -106
  · apply nonnegative_interval (-108) (-106) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h11]
    · exact h12
  by_cases h13 : x*256 < -210
  · apply nonnegative_interval (-212) (-210) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h12]
    · exact h13
  by_cases h14 : x*256 < -208
  · apply nonnegative_interval (-210) (-208) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h13]
    · exact h14
  by_cases h15 : x*32 < -24
  · apply nonnegative_interval (-26) (-24) 32 (2^818) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h14]
    · exact h15
  by_cases h16 : x*16 < -10
  · apply nonnegative_interval (-12) (-10) 16 (2^709) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h15]
    · exact h16
  by_cases h17 : x*64 < -38
  · apply nonnegative_interval (-40) (-38) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h16]
    · exact h17
  by_cases h18 : x*128 < -74
  · apply nonnegative_interval (-76) (-74) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h17]
    · exact h18
  by_cases h19 : x*256 < -146
  · apply nonnegative_interval (-148) (-146) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h18]
    · exact h19
  by_cases h20 : x*256 < -144
  · apply nonnegative_interval (-146) (-144) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h19]
    · exact h20
  by_cases h21 : x*64 < -34
  · apply nonnegative_interval (-36) (-34) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h20]
    · exact h21
  by_cases h22 : x*64 < -32
  · apply nonnegative_interval (-34) (-32) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h21]
    · exact h22
  by_cases h23 : x*32 < -14
  · apply nonnegative_interval (-16) (-14) 32 (2^818) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h22]
    · exact h23
  by_cases h24 : x*256 < -110
  · apply nonnegative_interval (-112) (-110) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h23]
    · exact h24
  by_cases h25 : x*256 < -108
  · apply nonnegative_interval (-110) (-108) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h24]
    · exact h25
  by_cases h26 : x*128 < -52
  · apply nonnegative_interval (-54) (-52) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h25]
    · exact h26
  by_cases h27 : x*64 < -24
  · apply nonnegative_interval (-26) (-24) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h26]
    · exact h27
  by_cases h28 : x*16 < -4
  · apply nonnegative_interval (-6) (-4) 16 (2^709) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h27]
    · exact h28
  by_cases h29 : x*16 < -2
  · apply nonnegative_interval (-4) (-2) 16 (2^709) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h28]
    · exact h29
  by_cases h30 : x*64 < -6
  · apply nonnegative_interval (-8) (-6) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h29]
    · exact h30
  by_cases h31 : x*256 < -22
  · apply nonnegative_interval (-24) (-22) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h30]
    · exact h31
  by_cases h32 : x*256 < -20
  · apply nonnegative_interval (-22) (-20) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h31]
    · exact h32
  by_cases h33 : x*128 < -8
  · apply nonnegative_interval (-10) (-8) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h32]
    · exact h33
  by_cases h34 : x*64 < -2
  · apply nonnegative_interval (-4) (-2) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h33]
    · exact h34
  by_cases h35 : x*64 < 0
  · apply nonnegative_interval (-2) (0) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h34]
    · exact h35
  by_cases h36 : x*32 < 2
  · apply nonnegative_interval (0) (2) 32 (2^818) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h35]
    · exact h36
  by_cases h37 : x*64 < 6
  · apply nonnegative_interval (4) (6) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h36]
    · exact h37
  by_cases h38 : x*64 < 8
  · apply nonnegative_interval (6) (8) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h37]
    · exact h38
  by_cases h39 : x*16 < 4
  · apply nonnegative_interval (2) (4) 16 (2^709) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h38]
    · exact h39
  by_cases h40 : x*16 < 6
  · apply nonnegative_interval (4) (6) 16 (2^709) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h39]
    · exact h40
  by_cases h41 : x*64 < 26
  · apply nonnegative_interval (24) (26) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h40]
    · exact h41
  by_cases h42 : x*128 < 54
  · apply nonnegative_interval (52) (54) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h41]
    · exact h42
  by_cases h43 : x*128 < 56
  · apply nonnegative_interval (54) (56) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h42]
    · exact h43
  by_cases h44 : x*64 < 30
  · apply nonnegative_interval (28) (30) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h43]
    · exact h44
  by_cases h45 : x*64 < 32
  · apply nonnegative_interval (30) (32) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h44]
    · exact h45
  by_cases h46 : x*64 < 34
  · apply nonnegative_interval (32) (34) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h45]
    · exact h46
  by_cases h47 : x*64 < 36
  · apply nonnegative_interval (34) (36) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h46]
    · exact h47
  by_cases h48 : x*32 < 20
  · apply nonnegative_interval (18) (20) 32 (2^818) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h47]
    · exact h48
  by_cases h49 : x*16 < 12
  · apply nonnegative_interval (10) (12) 16 (2^709) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h48]
    · exact h49
  by_cases h50 : x*32 < 26
  · apply nonnegative_interval (24) (26) 32 (2^818) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h49]
    · exact h50
  by_cases h51 : x*128 < 106
  · apply nonnegative_interval (104) (106) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h50]
    · exact h51
  by_cases h52 : x*128 < 108
  · apply nonnegative_interval (106) (108) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h51]
    · exact h52
  by_cases h53 : x*64 < 56
  · apply nonnegative_interval (54) (56) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h52]
    · exact h53
  by_cases h54 : x*128 < 114
  · apply nonnegative_interval (112) (114) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h53]
    · exact h54
  by_cases h55 : x*128 < 116
  · apply nonnegative_interval (114) (116) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h54]
    · exact h55
  by_cases h56 : x*64 < 60
  · apply nonnegative_interval (58) (60) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h55]
    · exact h56
  by_cases h57 : x*64 < 62
  · apply nonnegative_interval (60) (62) 64 (2^927) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h56]
    · exact h57
  by_cases h58 : x*128 < 126
  · apply nonnegative_interval (124) (126) 128 (2^1036) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h57]
    · exact h58
  by_cases h59 : x*256 < 254
  · apply nonnegative_interval (252) (254) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h58]
    · exact h59
  by_cases h60 : x*256 < 256
  · apply nonnegative_interval (254) (256) 256 (2^1145) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (x := x)
    · push_cast; linarith only [h59]
    · exact h60
  linarith
end PrimeTail.PrimalMinus
