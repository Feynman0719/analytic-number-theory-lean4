import PhaseCoordinates
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SplineGap.Dual.Witness
private theorem leaf256000 : ∀ j, 256000≤j → j<256032 → phaseCheck j=true :=
  runSound phaseCheck 256000 32 (by decide +kernel)
private theorem leaf256032 : ∀ j, 256032≤j → j<256064 → phaseCheck j=true :=
  runSound phaseCheck 256032 32 (by decide +kernel)
private theorem leaf256064 : ∀ j, 256064≤j → j<256096 → phaseCheck j=true :=
  runSound phaseCheck 256064 32 (by decide +kernel)
private theorem leaf256096 : ∀ j, 256096≤j → j<256128 → phaseCheck j=true :=
  runSound phaseCheck 256096 32 (by decide +kernel)
private theorem leaf256128 : ∀ j, 256128≤j → j<256160 → phaseCheck j=true :=
  runSound phaseCheck 256128 32 (by decide +kernel)
private theorem leaf256160 : ∀ j, 256160≤j → j<256192 → phaseCheck j=true :=
  runSound phaseCheck 256160 32 (by decide +kernel)
private theorem leaf256192 : ∀ j, 256192≤j → j<256224 → phaseCheck j=true :=
  runSound phaseCheck 256192 32 (by decide +kernel)
private theorem leaf256224 : ∀ j, 256224≤j → j<256256 → phaseCheck j=true :=
  runSound phaseCheck 256224 32 (by decide +kernel)
private theorem leaf256256 : ∀ j, 256256≤j → j<256288 → phaseCheck j=true :=
  runSound phaseCheck 256256 32 (by decide +kernel)
private theorem leaf256288 : ∀ j, 256288≤j → j<256320 → phaseCheck j=true :=
  runSound phaseCheck 256288 32 (by decide +kernel)
private theorem leaf256320 : ∀ j, 256320≤j → j<256352 → phaseCheck j=true :=
  runSound phaseCheck 256320 32 (by decide +kernel)
private theorem leaf256352 : ∀ j, 256352≤j → j<256384 → phaseCheck j=true :=
  runSound phaseCheck 256352 32 (by decide +kernel)
private theorem leaf256384 : ∀ j, 256384≤j → j<256416 → phaseCheck j=true :=
  runSound phaseCheck 256384 32 (by decide +kernel)
private theorem leaf256416 : ∀ j, 256416≤j → j<256448 → phaseCheck j=true :=
  runSound phaseCheck 256416 32 (by decide +kernel)
private theorem leaf256448 : ∀ j, 256448≤j → j<256480 → phaseCheck j=true :=
  runSound phaseCheck 256448 32 (by decide +kernel)
private theorem leaf256480 : ∀ j, 256480≤j → j<256512 → phaseCheck j=true :=
  runSound phaseCheck 256480 32 (by decide +kernel)
private theorem leaf256512 : ∀ j, 256512≤j → j<256544 → phaseCheck j=true :=
  runSound phaseCheck 256512 32 (by decide +kernel)
private theorem leaf256544 : ∀ j, 256544≤j → j<256576 → phaseCheck j=true :=
  runSound phaseCheck 256544 32 (by decide +kernel)
private theorem leaf256576 : ∀ j, 256576≤j → j<256608 → phaseCheck j=true :=
  runSound phaseCheck 256576 32 (by decide +kernel)
private theorem leaf256608 : ∀ j, 256608≤j → j<256640 → phaseCheck j=true :=
  runSound phaseCheck 256608 32 (by decide +kernel)
private theorem leaf256640 : ∀ j, 256640≤j → j<256672 → phaseCheck j=true :=
  runSound phaseCheck 256640 32 (by decide +kernel)
private theorem leaf256672 : ∀ j, 256672≤j → j<256704 → phaseCheck j=true :=
  runSound phaseCheck 256672 32 (by decide +kernel)
private theorem leaf256704 : ∀ j, 256704≤j → j<256736 → phaseCheck j=true :=
  runSound phaseCheck 256704 32 (by decide +kernel)
private theorem leaf256736 : ∀ j, 256736≤j → j<256768 → phaseCheck j=true :=
  runSound phaseCheck 256736 32 (by decide +kernel)
private theorem leaf256768 : ∀ j, 256768≤j → j<256800 → phaseCheck j=true :=
  runSound phaseCheck 256768 32 (by decide +kernel)
private theorem leaf256800 : ∀ j, 256800≤j → j<256832 → phaseCheck j=true :=
  runSound phaseCheck 256800 32 (by decide +kernel)
private theorem leaf256832 : ∀ j, 256832≤j → j<256864 → phaseCheck j=true :=
  runSound phaseCheck 256832 32 (by decide +kernel)
private theorem leaf256864 : ∀ j, 256864≤j → j<256896 → phaseCheck j=true :=
  runSound phaseCheck 256864 32 (by decide +kernel)
private theorem leaf256896 : ∀ j, 256896≤j → j<256928 → phaseCheck j=true :=
  runSound phaseCheck 256896 32 (by decide +kernel)
private theorem leaf256928 : ∀ j, 256928≤j → j<256960 → phaseCheck j=true :=
  runSound phaseCheck 256928 32 (by decide +kernel)
private theorem leaf256960 : ∀ j, 256960≤j → j<256992 → phaseCheck j=true :=
  runSound phaseCheck 256960 32 (by decide +kernel)
private theorem leaf256992 : ∀ j, 256992≤j → j<257024 → phaseCheck j=true :=
  runSound phaseCheck 256992 32 (by decide +kernel)
private theorem leaf257024 : ∀ j, 257024≤j → j<257056 → phaseCheck j=true :=
  runSound phaseCheck 257024 32 (by decide +kernel)
private theorem leaf257056 : ∀ j, 257056≤j → j<257088 → phaseCheck j=true :=
  runSound phaseCheck 257056 32 (by decide +kernel)
private theorem leaf257088 : ∀ j, 257088≤j → j<257120 → phaseCheck j=true :=
  runSound phaseCheck 257088 32 (by decide +kernel)
private theorem leaf257120 : ∀ j, 257120≤j → j<257152 → phaseCheck j=true :=
  runSound phaseCheck 257120 32 (by decide +kernel)
private theorem leaf257152 : ∀ j, 257152≤j → j<257184 → phaseCheck j=true :=
  runSound phaseCheck 257152 32 (by decide +kernel)
private theorem leaf257184 : ∀ j, 257184≤j → j<257216 → phaseCheck j=true :=
  runSound phaseCheck 257184 32 (by decide +kernel)
private theorem leaf257216 : ∀ j, 257216≤j → j<257248 → phaseCheck j=true :=
  runSound phaseCheck 257216 32 (by decide +kernel)
private theorem leaf257248 : ∀ j, 257248≤j → j<257280 → phaseCheck j=true :=
  runSound phaseCheck 257248 32 (by decide +kernel)
private theorem leaf257280 : ∀ j, 257280≤j → j<257312 → phaseCheck j=true :=
  runSound phaseCheck 257280 32 (by decide +kernel)
private theorem leaf257312 : ∀ j, 257312≤j → j<257344 → phaseCheck j=true :=
  runSound phaseCheck 257312 32 (by decide +kernel)
private theorem leaf257344 : ∀ j, 257344≤j → j<257376 → phaseCheck j=true :=
  runSound phaseCheck 257344 32 (by decide +kernel)
private theorem leaf257376 : ∀ j, 257376≤j → j<257408 → phaseCheck j=true :=
  runSound phaseCheck 257376 32 (by decide +kernel)
private theorem leaf257408 : ∀ j, 257408≤j → j<257440 → phaseCheck j=true :=
  runSound phaseCheck 257408 32 (by decide +kernel)
private theorem leaf257440 : ∀ j, 257440≤j → j<257472 → phaseCheck j=true :=
  runSound phaseCheck 257440 32 (by decide +kernel)
private theorem leaf257472 : ∀ j, 257472≤j → j<257504 → phaseCheck j=true :=
  runSound phaseCheck 257472 32 (by decide +kernel)
private theorem leaf257504 : ∀ j, 257504≤j → j<257536 → phaseCheck j=true :=
  runSound phaseCheck 257504 32 (by decide +kernel)
private theorem leaf257536 : ∀ j, 257536≤j → j<257568 → phaseCheck j=true :=
  runSound phaseCheck 257536 32 (by decide +kernel)
private theorem leaf257568 : ∀ j, 257568≤j → j<257600 → phaseCheck j=true :=
  runSound phaseCheck 257568 32 (by decide +kernel)
private theorem leaf257600 : ∀ j, 257600≤j → j<257632 → phaseCheck j=true :=
  runSound phaseCheck 257600 32 (by decide +kernel)
private theorem leaf257632 : ∀ j, 257632≤j → j<257664 → phaseCheck j=true :=
  runSound phaseCheck 257632 32 (by decide +kernel)
private theorem leaf257664 : ∀ j, 257664≤j → j<257696 → phaseCheck j=true :=
  runSound phaseCheck 257664 32 (by decide +kernel)
private theorem leaf257696 : ∀ j, 257696≤j → j<257728 → phaseCheck j=true :=
  runSound phaseCheck 257696 32 (by decide +kernel)
private theorem leaf257728 : ∀ j, 257728≤j → j<257760 → phaseCheck j=true :=
  runSound phaseCheck 257728 32 (by decide +kernel)
private theorem leaf257760 : ∀ j, 257760≤j → j<257792 → phaseCheck j=true :=
  runSound phaseCheck 257760 32 (by decide +kernel)
private theorem leaf257792 : ∀ j, 257792≤j → j<257824 → phaseCheck j=true :=
  runSound phaseCheck 257792 32 (by decide +kernel)
private theorem leaf257824 : ∀ j, 257824≤j → j<257856 → phaseCheck j=true :=
  runSound phaseCheck 257824 32 (by decide +kernel)
private theorem leaf257856 : ∀ j, 257856≤j → j<257888 → phaseCheck j=true :=
  runSound phaseCheck 257856 32 (by decide +kernel)
private theorem leaf257888 : ∀ j, 257888≤j → j<257920 → phaseCheck j=true :=
  runSound phaseCheck 257888 32 (by decide +kernel)
private theorem leaf257920 : ∀ j, 257920≤j → j<257952 → phaseCheck j=true :=
  runSound phaseCheck 257920 32 (by decide +kernel)
private theorem leaf257952 : ∀ j, 257952≤j → j<257984 → phaseCheck j=true :=
  runSound phaseCheck 257952 32 (by decide +kernel)
private theorem leaf257984 : ∀ j, 257984≤j → j<258016 → phaseCheck j=true :=
  runSound phaseCheck 257984 32 (by decide +kernel)
private theorem leaf258016 : ∀ j, 258016≤j → j<258048 → phaseCheck j=true :=
  runSound phaseCheck 258016 32 (by decide +kernel)
private theorem seg256000_256064 : ∀ j, 256000≤j → j<256064 → phaseCheck j=true :=
  joinRuns (i:=256000) (a:=32) (b:=32) leaf256000 leaf256032
private theorem seg256064_256128 : ∀ j, 256064≤j → j<256128 → phaseCheck j=true :=
  joinRuns (i:=256064) (a:=32) (b:=32) leaf256064 leaf256096
private theorem seg256128_256192 : ∀ j, 256128≤j → j<256192 → phaseCheck j=true :=
  joinRuns (i:=256128) (a:=32) (b:=32) leaf256128 leaf256160
private theorem seg256192_256256 : ∀ j, 256192≤j → j<256256 → phaseCheck j=true :=
  joinRuns (i:=256192) (a:=32) (b:=32) leaf256192 leaf256224
private theorem seg256256_256320 : ∀ j, 256256≤j → j<256320 → phaseCheck j=true :=
  joinRuns (i:=256256) (a:=32) (b:=32) leaf256256 leaf256288
private theorem seg256320_256384 : ∀ j, 256320≤j → j<256384 → phaseCheck j=true :=
  joinRuns (i:=256320) (a:=32) (b:=32) leaf256320 leaf256352
private theorem seg256384_256448 : ∀ j, 256384≤j → j<256448 → phaseCheck j=true :=
  joinRuns (i:=256384) (a:=32) (b:=32) leaf256384 leaf256416
private theorem seg256448_256512 : ∀ j, 256448≤j → j<256512 → phaseCheck j=true :=
  joinRuns (i:=256448) (a:=32) (b:=32) leaf256448 leaf256480
private theorem seg256512_256576 : ∀ j, 256512≤j → j<256576 → phaseCheck j=true :=
  joinRuns (i:=256512) (a:=32) (b:=32) leaf256512 leaf256544
private theorem seg256576_256640 : ∀ j, 256576≤j → j<256640 → phaseCheck j=true :=
  joinRuns (i:=256576) (a:=32) (b:=32) leaf256576 leaf256608
private theorem seg256640_256704 : ∀ j, 256640≤j → j<256704 → phaseCheck j=true :=
  joinRuns (i:=256640) (a:=32) (b:=32) leaf256640 leaf256672
private theorem seg256704_256768 : ∀ j, 256704≤j → j<256768 → phaseCheck j=true :=
  joinRuns (i:=256704) (a:=32) (b:=32) leaf256704 leaf256736
private theorem seg256768_256832 : ∀ j, 256768≤j → j<256832 → phaseCheck j=true :=
  joinRuns (i:=256768) (a:=32) (b:=32) leaf256768 leaf256800
private theorem seg256832_256896 : ∀ j, 256832≤j → j<256896 → phaseCheck j=true :=
  joinRuns (i:=256832) (a:=32) (b:=32) leaf256832 leaf256864
private theorem seg256896_256960 : ∀ j, 256896≤j → j<256960 → phaseCheck j=true :=
  joinRuns (i:=256896) (a:=32) (b:=32) leaf256896 leaf256928
private theorem seg256960_257024 : ∀ j, 256960≤j → j<257024 → phaseCheck j=true :=
  joinRuns (i:=256960) (a:=32) (b:=32) leaf256960 leaf256992
private theorem seg257024_257088 : ∀ j, 257024≤j → j<257088 → phaseCheck j=true :=
  joinRuns (i:=257024) (a:=32) (b:=32) leaf257024 leaf257056
private theorem seg257088_257152 : ∀ j, 257088≤j → j<257152 → phaseCheck j=true :=
  joinRuns (i:=257088) (a:=32) (b:=32) leaf257088 leaf257120
private theorem seg257152_257216 : ∀ j, 257152≤j → j<257216 → phaseCheck j=true :=
  joinRuns (i:=257152) (a:=32) (b:=32) leaf257152 leaf257184
private theorem seg257216_257280 : ∀ j, 257216≤j → j<257280 → phaseCheck j=true :=
  joinRuns (i:=257216) (a:=32) (b:=32) leaf257216 leaf257248
private theorem seg257280_257344 : ∀ j, 257280≤j → j<257344 → phaseCheck j=true :=
  joinRuns (i:=257280) (a:=32) (b:=32) leaf257280 leaf257312
private theorem seg257344_257408 : ∀ j, 257344≤j → j<257408 → phaseCheck j=true :=
  joinRuns (i:=257344) (a:=32) (b:=32) leaf257344 leaf257376
private theorem seg257408_257472 : ∀ j, 257408≤j → j<257472 → phaseCheck j=true :=
  joinRuns (i:=257408) (a:=32) (b:=32) leaf257408 leaf257440
private theorem seg257472_257536 : ∀ j, 257472≤j → j<257536 → phaseCheck j=true :=
  joinRuns (i:=257472) (a:=32) (b:=32) leaf257472 leaf257504
private theorem seg257536_257600 : ∀ j, 257536≤j → j<257600 → phaseCheck j=true :=
  joinRuns (i:=257536) (a:=32) (b:=32) leaf257536 leaf257568
private theorem seg257600_257664 : ∀ j, 257600≤j → j<257664 → phaseCheck j=true :=
  joinRuns (i:=257600) (a:=32) (b:=32) leaf257600 leaf257632
private theorem seg257664_257728 : ∀ j, 257664≤j → j<257728 → phaseCheck j=true :=
  joinRuns (i:=257664) (a:=32) (b:=32) leaf257664 leaf257696
private theorem seg257728_257792 : ∀ j, 257728≤j → j<257792 → phaseCheck j=true :=
  joinRuns (i:=257728) (a:=32) (b:=32) leaf257728 leaf257760
private theorem seg257792_257856 : ∀ j, 257792≤j → j<257856 → phaseCheck j=true :=
  joinRuns (i:=257792) (a:=32) (b:=32) leaf257792 leaf257824
private theorem seg257856_257920 : ∀ j, 257856≤j → j<257920 → phaseCheck j=true :=
  joinRuns (i:=257856) (a:=32) (b:=32) leaf257856 leaf257888
private theorem seg257920_257984 : ∀ j, 257920≤j → j<257984 → phaseCheck j=true :=
  joinRuns (i:=257920) (a:=32) (b:=32) leaf257920 leaf257952
private theorem seg257984_258048 : ∀ j, 257984≤j → j<258048 → phaseCheck j=true :=
  joinRuns (i:=257984) (a:=32) (b:=32) leaf257984 leaf258016
private theorem seg256000_256128 : ∀ j, 256000≤j → j<256128 → phaseCheck j=true :=
  joinRuns (i:=256000) (a:=64) (b:=64) seg256000_256064 seg256064_256128
private theorem seg256128_256256 : ∀ j, 256128≤j → j<256256 → phaseCheck j=true :=
  joinRuns (i:=256128) (a:=64) (b:=64) seg256128_256192 seg256192_256256
private theorem seg256256_256384 : ∀ j, 256256≤j → j<256384 → phaseCheck j=true :=
  joinRuns (i:=256256) (a:=64) (b:=64) seg256256_256320 seg256320_256384
private theorem seg256384_256512 : ∀ j, 256384≤j → j<256512 → phaseCheck j=true :=
  joinRuns (i:=256384) (a:=64) (b:=64) seg256384_256448 seg256448_256512
private theorem seg256512_256640 : ∀ j, 256512≤j → j<256640 → phaseCheck j=true :=
  joinRuns (i:=256512) (a:=64) (b:=64) seg256512_256576 seg256576_256640
private theorem seg256640_256768 : ∀ j, 256640≤j → j<256768 → phaseCheck j=true :=
  joinRuns (i:=256640) (a:=64) (b:=64) seg256640_256704 seg256704_256768
private theorem seg256768_256896 : ∀ j, 256768≤j → j<256896 → phaseCheck j=true :=
  joinRuns (i:=256768) (a:=64) (b:=64) seg256768_256832 seg256832_256896
private theorem seg256896_257024 : ∀ j, 256896≤j → j<257024 → phaseCheck j=true :=
  joinRuns (i:=256896) (a:=64) (b:=64) seg256896_256960 seg256960_257024
private theorem seg257024_257152 : ∀ j, 257024≤j → j<257152 → phaseCheck j=true :=
  joinRuns (i:=257024) (a:=64) (b:=64) seg257024_257088 seg257088_257152
private theorem seg257152_257280 : ∀ j, 257152≤j → j<257280 → phaseCheck j=true :=
  joinRuns (i:=257152) (a:=64) (b:=64) seg257152_257216 seg257216_257280
private theorem seg257280_257408 : ∀ j, 257280≤j → j<257408 → phaseCheck j=true :=
  joinRuns (i:=257280) (a:=64) (b:=64) seg257280_257344 seg257344_257408
private theorem seg257408_257536 : ∀ j, 257408≤j → j<257536 → phaseCheck j=true :=
  joinRuns (i:=257408) (a:=64) (b:=64) seg257408_257472 seg257472_257536
private theorem seg257536_257664 : ∀ j, 257536≤j → j<257664 → phaseCheck j=true :=
  joinRuns (i:=257536) (a:=64) (b:=64) seg257536_257600 seg257600_257664
private theorem seg257664_257792 : ∀ j, 257664≤j → j<257792 → phaseCheck j=true :=
  joinRuns (i:=257664) (a:=64) (b:=64) seg257664_257728 seg257728_257792
private theorem seg257792_257920 : ∀ j, 257792≤j → j<257920 → phaseCheck j=true :=
  joinRuns (i:=257792) (a:=64) (b:=64) seg257792_257856 seg257856_257920
private theorem seg257920_258048 : ∀ j, 257920≤j → j<258048 → phaseCheck j=true :=
  joinRuns (i:=257920) (a:=64) (b:=64) seg257920_257984 seg257984_258048
private theorem seg256000_256256 : ∀ j, 256000≤j → j<256256 → phaseCheck j=true :=
  joinRuns (i:=256000) (a:=128) (b:=128) seg256000_256128 seg256128_256256
private theorem seg256256_256512 : ∀ j, 256256≤j → j<256512 → phaseCheck j=true :=
  joinRuns (i:=256256) (a:=128) (b:=128) seg256256_256384 seg256384_256512
private theorem seg256512_256768 : ∀ j, 256512≤j → j<256768 → phaseCheck j=true :=
  joinRuns (i:=256512) (a:=128) (b:=128) seg256512_256640 seg256640_256768
private theorem seg256768_257024 : ∀ j, 256768≤j → j<257024 → phaseCheck j=true :=
  joinRuns (i:=256768) (a:=128) (b:=128) seg256768_256896 seg256896_257024
private theorem seg257024_257280 : ∀ j, 257024≤j → j<257280 → phaseCheck j=true :=
  joinRuns (i:=257024) (a:=128) (b:=128) seg257024_257152 seg257152_257280
private theorem seg257280_257536 : ∀ j, 257280≤j → j<257536 → phaseCheck j=true :=
  joinRuns (i:=257280) (a:=128) (b:=128) seg257280_257408 seg257408_257536
private theorem seg257536_257792 : ∀ j, 257536≤j → j<257792 → phaseCheck j=true :=
  joinRuns (i:=257536) (a:=128) (b:=128) seg257536_257664 seg257664_257792
private theorem seg257792_258048 : ∀ j, 257792≤j → j<258048 → phaseCheck j=true :=
  joinRuns (i:=257792) (a:=128) (b:=128) seg257792_257920 seg257920_258048
private theorem seg256000_256512 : ∀ j, 256000≤j → j<256512 → phaseCheck j=true :=
  joinRuns (i:=256000) (a:=256) (b:=256) seg256000_256256 seg256256_256512
private theorem seg256512_257024 : ∀ j, 256512≤j → j<257024 → phaseCheck j=true :=
  joinRuns (i:=256512) (a:=256) (b:=256) seg256512_256768 seg256768_257024
private theorem seg257024_257536 : ∀ j, 257024≤j → j<257536 → phaseCheck j=true :=
  joinRuns (i:=257024) (a:=256) (b:=256) seg257024_257280 seg257280_257536
private theorem seg257536_258048 : ∀ j, 257536≤j → j<258048 → phaseCheck j=true :=
  joinRuns (i:=257536) (a:=256) (b:=256) seg257536_257792 seg257792_258048
private theorem seg256000_257024 : ∀ j, 256000≤j → j<257024 → phaseCheck j=true :=
  joinRuns (i:=256000) (a:=512) (b:=512) seg256000_256512 seg256512_257024
private theorem seg257024_258048 : ∀ j, 257024≤j → j<258048 → phaseCheck j=true :=
  joinRuns (i:=257024) (a:=512) (b:=512) seg257024_257536 seg257536_258048
private theorem seg256000_258048 : ∀ j, 256000≤j → j<258048 → phaseCheck j=true :=
  joinRuns (i:=256000) (a:=1024) (b:=1024) seg256000_257024 seg257024_258048
theorem phaseStripe256000 : ∀ j, 256000≤j → j<258048 → phaseCheck j=true := seg256000_258048
end SplineGap.Dual.Witness
