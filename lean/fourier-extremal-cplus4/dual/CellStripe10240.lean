import NodeChecks
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SplineGap.Dual.Witness
private theorem leaf10240 : ∀ j, 10240≤j → j<10256 → cellCheck j=true :=
  runSound cellCheck 10240 16 (by decide +kernel)
private theorem leaf10256 : ∀ j, 10256≤j → j<10272 → cellCheck j=true :=
  runSound cellCheck 10256 16 (by decide +kernel)
private theorem leaf10272 : ∀ j, 10272≤j → j<10288 → cellCheck j=true :=
  runSound cellCheck 10272 16 (by decide +kernel)
private theorem leaf10288 : ∀ j, 10288≤j → j<10304 → cellCheck j=true :=
  runSound cellCheck 10288 16 (by decide +kernel)
private theorem leaf10304 : ∀ j, 10304≤j → j<10320 → cellCheck j=true :=
  runSound cellCheck 10304 16 (by decide +kernel)
private theorem leaf10320 : ∀ j, 10320≤j → j<10336 → cellCheck j=true :=
  runSound cellCheck 10320 16 (by decide +kernel)
private theorem leaf10336 : ∀ j, 10336≤j → j<10352 → cellCheck j=true :=
  runSound cellCheck 10336 16 (by decide +kernel)
private theorem leaf10352 : ∀ j, 10352≤j → j<10368 → cellCheck j=true :=
  runSound cellCheck 10352 16 (by decide +kernel)
private theorem leaf10368 : ∀ j, 10368≤j → j<10384 → cellCheck j=true :=
  runSound cellCheck 10368 16 (by decide +kernel)
private theorem leaf10384 : ∀ j, 10384≤j → j<10400 → cellCheck j=true :=
  runSound cellCheck 10384 16 (by decide +kernel)
private theorem leaf10400 : ∀ j, 10400≤j → j<10416 → cellCheck j=true :=
  runSound cellCheck 10400 16 (by decide +kernel)
private theorem leaf10416 : ∀ j, 10416≤j → j<10432 → cellCheck j=true :=
  runSound cellCheck 10416 16 (by decide +kernel)
private theorem leaf10432 : ∀ j, 10432≤j → j<10448 → cellCheck j=true :=
  runSound cellCheck 10432 16 (by decide +kernel)
private theorem leaf10448 : ∀ j, 10448≤j → j<10464 → cellCheck j=true :=
  runSound cellCheck 10448 16 (by decide +kernel)
private theorem leaf10464 : ∀ j, 10464≤j → j<10480 → cellCheck j=true :=
  runSound cellCheck 10464 16 (by decide +kernel)
private theorem leaf10480 : ∀ j, 10480≤j → j<10496 → cellCheck j=true :=
  runSound cellCheck 10480 16 (by decide +kernel)
private theorem leaf10496 : ∀ j, 10496≤j → j<10512 → cellCheck j=true :=
  runSound cellCheck 10496 16 (by decide +kernel)
private theorem leaf10512 : ∀ j, 10512≤j → j<10528 → cellCheck j=true :=
  runSound cellCheck 10512 16 (by decide +kernel)
private theorem leaf10528 : ∀ j, 10528≤j → j<10544 → cellCheck j=true :=
  runSound cellCheck 10528 16 (by decide +kernel)
private theorem leaf10544 : ∀ j, 10544≤j → j<10560 → cellCheck j=true :=
  runSound cellCheck 10544 16 (by decide +kernel)
private theorem leaf10560 : ∀ j, 10560≤j → j<10576 → cellCheck j=true :=
  runSound cellCheck 10560 16 (by decide +kernel)
private theorem leaf10576 : ∀ j, 10576≤j → j<10592 → cellCheck j=true :=
  runSound cellCheck 10576 16 (by decide +kernel)
private theorem leaf10592 : ∀ j, 10592≤j → j<10608 → cellCheck j=true :=
  runSound cellCheck 10592 16 (by decide +kernel)
private theorem leaf10608 : ∀ j, 10608≤j → j<10624 → cellCheck j=true :=
  runSound cellCheck 10608 16 (by decide +kernel)
private theorem leaf10624 : ∀ j, 10624≤j → j<10640 → cellCheck j=true :=
  runSound cellCheck 10624 16 (by decide +kernel)
private theorem leaf10640 : ∀ j, 10640≤j → j<10656 → cellCheck j=true :=
  runSound cellCheck 10640 16 (by decide +kernel)
private theorem leaf10656 : ∀ j, 10656≤j → j<10672 → cellCheck j=true :=
  runSound cellCheck 10656 16 (by decide +kernel)
private theorem leaf10672 : ∀ j, 10672≤j → j<10688 → cellCheck j=true :=
  runSound cellCheck 10672 16 (by decide +kernel)
private theorem leaf10688 : ∀ j, 10688≤j → j<10704 → cellCheck j=true :=
  runSound cellCheck 10688 16 (by decide +kernel)
private theorem leaf10704 : ∀ j, 10704≤j → j<10720 → cellCheck j=true :=
  runSound cellCheck 10704 16 (by decide +kernel)
private theorem leaf10720 : ∀ j, 10720≤j → j<10736 → cellCheck j=true :=
  runSound cellCheck 10720 16 (by decide +kernel)
private theorem leaf10736 : ∀ j, 10736≤j → j<10752 → cellCheck j=true :=
  runSound cellCheck 10736 16 (by decide +kernel)
private theorem leaf10752 : ∀ j, 10752≤j → j<10768 → cellCheck j=true :=
  runSound cellCheck 10752 16 (by decide +kernel)
private theorem leaf10768 : ∀ j, 10768≤j → j<10784 → cellCheck j=true :=
  runSound cellCheck 10768 16 (by decide +kernel)
private theorem leaf10784 : ∀ j, 10784≤j → j<10800 → cellCheck j=true :=
  runSound cellCheck 10784 16 (by decide +kernel)
private theorem leaf10800 : ∀ j, 10800≤j → j<10816 → cellCheck j=true :=
  runSound cellCheck 10800 16 (by decide +kernel)
private theorem leaf10816 : ∀ j, 10816≤j → j<10832 → cellCheck j=true :=
  runSound cellCheck 10816 16 (by decide +kernel)
private theorem leaf10832 : ∀ j, 10832≤j → j<10848 → cellCheck j=true :=
  runSound cellCheck 10832 16 (by decide +kernel)
private theorem leaf10848 : ∀ j, 10848≤j → j<10864 → cellCheck j=true :=
  runSound cellCheck 10848 16 (by decide +kernel)
private theorem leaf10864 : ∀ j, 10864≤j → j<10880 → cellCheck j=true :=
  runSound cellCheck 10864 16 (by decide +kernel)
private theorem leaf10880 : ∀ j, 10880≤j → j<10896 → cellCheck j=true :=
  runSound cellCheck 10880 16 (by decide +kernel)
private theorem leaf10896 : ∀ j, 10896≤j → j<10912 → cellCheck j=true :=
  runSound cellCheck 10896 16 (by decide +kernel)
private theorem leaf10912 : ∀ j, 10912≤j → j<10928 → cellCheck j=true :=
  runSound cellCheck 10912 16 (by decide +kernel)
private theorem leaf10928 : ∀ j, 10928≤j → j<10944 → cellCheck j=true :=
  runSound cellCheck 10928 16 (by decide +kernel)
private theorem leaf10944 : ∀ j, 10944≤j → j<10960 → cellCheck j=true :=
  runSound cellCheck 10944 16 (by decide +kernel)
private theorem leaf10960 : ∀ j, 10960≤j → j<10976 → cellCheck j=true :=
  runSound cellCheck 10960 16 (by decide +kernel)
private theorem leaf10976 : ∀ j, 10976≤j → j<10992 → cellCheck j=true :=
  runSound cellCheck 10976 16 (by decide +kernel)
private theorem leaf10992 : ∀ j, 10992≤j → j<11008 → cellCheck j=true :=
  runSound cellCheck 10992 16 (by decide +kernel)
private theorem leaf11008 : ∀ j, 11008≤j → j<11024 → cellCheck j=true :=
  runSound cellCheck 11008 16 (by decide +kernel)
private theorem leaf11024 : ∀ j, 11024≤j → j<11040 → cellCheck j=true :=
  runSound cellCheck 11024 16 (by decide +kernel)
private theorem leaf11040 : ∀ j, 11040≤j → j<11056 → cellCheck j=true :=
  runSound cellCheck 11040 16 (by decide +kernel)
private theorem leaf11056 : ∀ j, 11056≤j → j<11072 → cellCheck j=true :=
  runSound cellCheck 11056 16 (by decide +kernel)
private theorem leaf11072 : ∀ j, 11072≤j → j<11088 → cellCheck j=true :=
  runSound cellCheck 11072 16 (by decide +kernel)
private theorem leaf11088 : ∀ j, 11088≤j → j<11104 → cellCheck j=true :=
  runSound cellCheck 11088 16 (by decide +kernel)
private theorem leaf11104 : ∀ j, 11104≤j → j<11120 → cellCheck j=true :=
  runSound cellCheck 11104 16 (by decide +kernel)
private theorem leaf11120 : ∀ j, 11120≤j → j<11136 → cellCheck j=true :=
  runSound cellCheck 11120 16 (by decide +kernel)
private theorem leaf11136 : ∀ j, 11136≤j → j<11152 → cellCheck j=true :=
  runSound cellCheck 11136 16 (by decide +kernel)
private theorem leaf11152 : ∀ j, 11152≤j → j<11168 → cellCheck j=true :=
  runSound cellCheck 11152 16 (by decide +kernel)
private theorem leaf11168 : ∀ j, 11168≤j → j<11184 → cellCheck j=true :=
  runSound cellCheck 11168 16 (by decide +kernel)
private theorem leaf11184 : ∀ j, 11184≤j → j<11200 → cellCheck j=true :=
  runSound cellCheck 11184 16 (by decide +kernel)
private theorem leaf11200 : ∀ j, 11200≤j → j<11216 → cellCheck j=true :=
  runSound cellCheck 11200 16 (by decide +kernel)
private theorem leaf11216 : ∀ j, 11216≤j → j<11232 → cellCheck j=true :=
  runSound cellCheck 11216 16 (by decide +kernel)
private theorem leaf11232 : ∀ j, 11232≤j → j<11248 → cellCheck j=true :=
  runSound cellCheck 11232 16 (by decide +kernel)
private theorem leaf11248 : ∀ j, 11248≤j → j<11264 → cellCheck j=true :=
  runSound cellCheck 11248 16 (by decide +kernel)
private theorem leaf11264 : ∀ j, 11264≤j → j<11280 → cellCheck j=true :=
  runSound cellCheck 11264 16 (by decide +kernel)
private theorem leaf11280 : ∀ j, 11280≤j → j<11296 → cellCheck j=true :=
  runSound cellCheck 11280 16 (by decide +kernel)
private theorem leaf11296 : ∀ j, 11296≤j → j<11312 → cellCheck j=true :=
  runSound cellCheck 11296 16 (by decide +kernel)
private theorem leaf11312 : ∀ j, 11312≤j → j<11328 → cellCheck j=true :=
  runSound cellCheck 11312 16 (by decide +kernel)
private theorem leaf11328 : ∀ j, 11328≤j → j<11344 → cellCheck j=true :=
  runSound cellCheck 11328 16 (by decide +kernel)
private theorem leaf11344 : ∀ j, 11344≤j → j<11360 → cellCheck j=true :=
  runSound cellCheck 11344 16 (by decide +kernel)
private theorem leaf11360 : ∀ j, 11360≤j → j<11376 → cellCheck j=true :=
  runSound cellCheck 11360 16 (by decide +kernel)
private theorem leaf11376 : ∀ j, 11376≤j → j<11392 → cellCheck j=true :=
  runSound cellCheck 11376 16 (by decide +kernel)
private theorem leaf11392 : ∀ j, 11392≤j → j<11408 → cellCheck j=true :=
  runSound cellCheck 11392 16 (by decide +kernel)
private theorem leaf11408 : ∀ j, 11408≤j → j<11424 → cellCheck j=true :=
  runSound cellCheck 11408 16 (by decide +kernel)
private theorem leaf11424 : ∀ j, 11424≤j → j<11440 → cellCheck j=true :=
  runSound cellCheck 11424 16 (by decide +kernel)
private theorem leaf11440 : ∀ j, 11440≤j → j<11456 → cellCheck j=true :=
  runSound cellCheck 11440 16 (by decide +kernel)
private theorem leaf11456 : ∀ j, 11456≤j → j<11472 → cellCheck j=true :=
  runSound cellCheck 11456 16 (by decide +kernel)
private theorem leaf11472 : ∀ j, 11472≤j → j<11488 → cellCheck j=true :=
  runSound cellCheck 11472 16 (by decide +kernel)
private theorem leaf11488 : ∀ j, 11488≤j → j<11504 → cellCheck j=true :=
  runSound cellCheck 11488 16 (by decide +kernel)
private theorem leaf11504 : ∀ j, 11504≤j → j<11520 → cellCheck j=true :=
  runSound cellCheck 11504 16 (by decide +kernel)
private theorem leaf11520 : ∀ j, 11520≤j → j<11536 → cellCheck j=true :=
  runSound cellCheck 11520 16 (by decide +kernel)
private theorem leaf11536 : ∀ j, 11536≤j → j<11552 → cellCheck j=true :=
  runSound cellCheck 11536 16 (by decide +kernel)
private theorem leaf11552 : ∀ j, 11552≤j → j<11568 → cellCheck j=true :=
  runSound cellCheck 11552 16 (by decide +kernel)
private theorem leaf11568 : ∀ j, 11568≤j → j<11584 → cellCheck j=true :=
  runSound cellCheck 11568 16 (by decide +kernel)
private theorem leaf11584 : ∀ j, 11584≤j → j<11600 → cellCheck j=true :=
  runSound cellCheck 11584 16 (by decide +kernel)
private theorem leaf11600 : ∀ j, 11600≤j → j<11616 → cellCheck j=true :=
  runSound cellCheck 11600 16 (by decide +kernel)
private theorem leaf11616 : ∀ j, 11616≤j → j<11632 → cellCheck j=true :=
  runSound cellCheck 11616 16 (by decide +kernel)
private theorem leaf11632 : ∀ j, 11632≤j → j<11648 → cellCheck j=true :=
  runSound cellCheck 11632 16 (by decide +kernel)
private theorem leaf11648 : ∀ j, 11648≤j → j<11664 → cellCheck j=true :=
  runSound cellCheck 11648 16 (by decide +kernel)
private theorem leaf11664 : ∀ j, 11664≤j → j<11680 → cellCheck j=true :=
  runSound cellCheck 11664 16 (by decide +kernel)
private theorem leaf11680 : ∀ j, 11680≤j → j<11696 → cellCheck j=true :=
  runSound cellCheck 11680 16 (by decide +kernel)
private theorem leaf11696 : ∀ j, 11696≤j → j<11712 → cellCheck j=true :=
  runSound cellCheck 11696 16 (by decide +kernel)
private theorem leaf11712 : ∀ j, 11712≤j → j<11728 → cellCheck j=true :=
  runSound cellCheck 11712 16 (by decide +kernel)
private theorem leaf11728 : ∀ j, 11728≤j → j<11744 → cellCheck j=true :=
  runSound cellCheck 11728 16 (by decide +kernel)
private theorem leaf11744 : ∀ j, 11744≤j → j<11760 → cellCheck j=true :=
  runSound cellCheck 11744 16 (by decide +kernel)
private theorem leaf11760 : ∀ j, 11760≤j → j<11776 → cellCheck j=true :=
  runSound cellCheck 11760 16 (by decide +kernel)
private theorem leaf11776 : ∀ j, 11776≤j → j<11792 → cellCheck j=true :=
  runSound cellCheck 11776 16 (by decide +kernel)
private theorem leaf11792 : ∀ j, 11792≤j → j<11808 → cellCheck j=true :=
  runSound cellCheck 11792 16 (by decide +kernel)
private theorem leaf11808 : ∀ j, 11808≤j → j<11824 → cellCheck j=true :=
  runSound cellCheck 11808 16 (by decide +kernel)
private theorem leaf11824 : ∀ j, 11824≤j → j<11840 → cellCheck j=true :=
  runSound cellCheck 11824 16 (by decide +kernel)
private theorem leaf11840 : ∀ j, 11840≤j → j<11856 → cellCheck j=true :=
  runSound cellCheck 11840 16 (by decide +kernel)
private theorem leaf11856 : ∀ j, 11856≤j → j<11872 → cellCheck j=true :=
  runSound cellCheck 11856 16 (by decide +kernel)
private theorem leaf11872 : ∀ j, 11872≤j → j<11888 → cellCheck j=true :=
  runSound cellCheck 11872 16 (by decide +kernel)
private theorem leaf11888 : ∀ j, 11888≤j → j<11904 → cellCheck j=true :=
  runSound cellCheck 11888 16 (by decide +kernel)
private theorem leaf11904 : ∀ j, 11904≤j → j<11920 → cellCheck j=true :=
  runSound cellCheck 11904 16 (by decide +kernel)
private theorem leaf11920 : ∀ j, 11920≤j → j<11936 → cellCheck j=true :=
  runSound cellCheck 11920 16 (by decide +kernel)
private theorem leaf11936 : ∀ j, 11936≤j → j<11952 → cellCheck j=true :=
  runSound cellCheck 11936 16 (by decide +kernel)
private theorem leaf11952 : ∀ j, 11952≤j → j<11968 → cellCheck j=true :=
  runSound cellCheck 11952 16 (by decide +kernel)
private theorem leaf11968 : ∀ j, 11968≤j → j<11984 → cellCheck j=true :=
  runSound cellCheck 11968 16 (by decide +kernel)
private theorem leaf11984 : ∀ j, 11984≤j → j<12000 → cellCheck j=true :=
  runSound cellCheck 11984 16 (by decide +kernel)
private theorem leaf12000 : ∀ j, 12000≤j → j<12016 → cellCheck j=true :=
  runSound cellCheck 12000 16 (by decide +kernel)
private theorem leaf12016 : ∀ j, 12016≤j → j<12032 → cellCheck j=true :=
  runSound cellCheck 12016 16 (by decide +kernel)
private theorem leaf12032 : ∀ j, 12032≤j → j<12048 → cellCheck j=true :=
  runSound cellCheck 12032 16 (by decide +kernel)
private theorem leaf12048 : ∀ j, 12048≤j → j<12064 → cellCheck j=true :=
  runSound cellCheck 12048 16 (by decide +kernel)
private theorem leaf12064 : ∀ j, 12064≤j → j<12080 → cellCheck j=true :=
  runSound cellCheck 12064 16 (by decide +kernel)
private theorem leaf12080 : ∀ j, 12080≤j → j<12096 → cellCheck j=true :=
  runSound cellCheck 12080 16 (by decide +kernel)
private theorem leaf12096 : ∀ j, 12096≤j → j<12112 → cellCheck j=true :=
  runSound cellCheck 12096 16 (by decide +kernel)
private theorem leaf12112 : ∀ j, 12112≤j → j<12128 → cellCheck j=true :=
  runSound cellCheck 12112 16 (by decide +kernel)
private theorem leaf12128 : ∀ j, 12128≤j → j<12144 → cellCheck j=true :=
  runSound cellCheck 12128 16 (by decide +kernel)
private theorem leaf12144 : ∀ j, 12144≤j → j<12160 → cellCheck j=true :=
  runSound cellCheck 12144 16 (by decide +kernel)
private theorem leaf12160 : ∀ j, 12160≤j → j<12176 → cellCheck j=true :=
  runSound cellCheck 12160 16 (by decide +kernel)
private theorem leaf12176 : ∀ j, 12176≤j → j<12192 → cellCheck j=true :=
  runSound cellCheck 12176 16 (by decide +kernel)
private theorem leaf12192 : ∀ j, 12192≤j → j<12208 → cellCheck j=true :=
  runSound cellCheck 12192 16 (by decide +kernel)
private theorem leaf12208 : ∀ j, 12208≤j → j<12224 → cellCheck j=true :=
  runSound cellCheck 12208 16 (by decide +kernel)
private theorem leaf12224 : ∀ j, 12224≤j → j<12240 → cellCheck j=true :=
  runSound cellCheck 12224 16 (by decide +kernel)
private theorem leaf12240 : ∀ j, 12240≤j → j<12256 → cellCheck j=true :=
  runSound cellCheck 12240 16 (by decide +kernel)
private theorem leaf12256 : ∀ j, 12256≤j → j<12272 → cellCheck j=true :=
  runSound cellCheck 12256 16 (by decide +kernel)
private theorem leaf12272 : ∀ j, 12272≤j → j<12288 → cellCheck j=true :=
  runSound cellCheck 12272 16 (by decide +kernel)
private theorem seg10240_10272 : ∀ j, 10240≤j → j<10272 → cellCheck j=true :=
  joinRuns (i:=10240) (a:=16) (b:=16) leaf10240 leaf10256
private theorem seg10272_10304 : ∀ j, 10272≤j → j<10304 → cellCheck j=true :=
  joinRuns (i:=10272) (a:=16) (b:=16) leaf10272 leaf10288
private theorem seg10304_10336 : ∀ j, 10304≤j → j<10336 → cellCheck j=true :=
  joinRuns (i:=10304) (a:=16) (b:=16) leaf10304 leaf10320
private theorem seg10336_10368 : ∀ j, 10336≤j → j<10368 → cellCheck j=true :=
  joinRuns (i:=10336) (a:=16) (b:=16) leaf10336 leaf10352
private theorem seg10368_10400 : ∀ j, 10368≤j → j<10400 → cellCheck j=true :=
  joinRuns (i:=10368) (a:=16) (b:=16) leaf10368 leaf10384
private theorem seg10400_10432 : ∀ j, 10400≤j → j<10432 → cellCheck j=true :=
  joinRuns (i:=10400) (a:=16) (b:=16) leaf10400 leaf10416
private theorem seg10432_10464 : ∀ j, 10432≤j → j<10464 → cellCheck j=true :=
  joinRuns (i:=10432) (a:=16) (b:=16) leaf10432 leaf10448
private theorem seg10464_10496 : ∀ j, 10464≤j → j<10496 → cellCheck j=true :=
  joinRuns (i:=10464) (a:=16) (b:=16) leaf10464 leaf10480
private theorem seg10496_10528 : ∀ j, 10496≤j → j<10528 → cellCheck j=true :=
  joinRuns (i:=10496) (a:=16) (b:=16) leaf10496 leaf10512
private theorem seg10528_10560 : ∀ j, 10528≤j → j<10560 → cellCheck j=true :=
  joinRuns (i:=10528) (a:=16) (b:=16) leaf10528 leaf10544
private theorem seg10560_10592 : ∀ j, 10560≤j → j<10592 → cellCheck j=true :=
  joinRuns (i:=10560) (a:=16) (b:=16) leaf10560 leaf10576
private theorem seg10592_10624 : ∀ j, 10592≤j → j<10624 → cellCheck j=true :=
  joinRuns (i:=10592) (a:=16) (b:=16) leaf10592 leaf10608
private theorem seg10624_10656 : ∀ j, 10624≤j → j<10656 → cellCheck j=true :=
  joinRuns (i:=10624) (a:=16) (b:=16) leaf10624 leaf10640
private theorem seg10656_10688 : ∀ j, 10656≤j → j<10688 → cellCheck j=true :=
  joinRuns (i:=10656) (a:=16) (b:=16) leaf10656 leaf10672
private theorem seg10688_10720 : ∀ j, 10688≤j → j<10720 → cellCheck j=true :=
  joinRuns (i:=10688) (a:=16) (b:=16) leaf10688 leaf10704
private theorem seg10720_10752 : ∀ j, 10720≤j → j<10752 → cellCheck j=true :=
  joinRuns (i:=10720) (a:=16) (b:=16) leaf10720 leaf10736
private theorem seg10752_10784 : ∀ j, 10752≤j → j<10784 → cellCheck j=true :=
  joinRuns (i:=10752) (a:=16) (b:=16) leaf10752 leaf10768
private theorem seg10784_10816 : ∀ j, 10784≤j → j<10816 → cellCheck j=true :=
  joinRuns (i:=10784) (a:=16) (b:=16) leaf10784 leaf10800
private theorem seg10816_10848 : ∀ j, 10816≤j → j<10848 → cellCheck j=true :=
  joinRuns (i:=10816) (a:=16) (b:=16) leaf10816 leaf10832
private theorem seg10848_10880 : ∀ j, 10848≤j → j<10880 → cellCheck j=true :=
  joinRuns (i:=10848) (a:=16) (b:=16) leaf10848 leaf10864
private theorem seg10880_10912 : ∀ j, 10880≤j → j<10912 → cellCheck j=true :=
  joinRuns (i:=10880) (a:=16) (b:=16) leaf10880 leaf10896
private theorem seg10912_10944 : ∀ j, 10912≤j → j<10944 → cellCheck j=true :=
  joinRuns (i:=10912) (a:=16) (b:=16) leaf10912 leaf10928
private theorem seg10944_10976 : ∀ j, 10944≤j → j<10976 → cellCheck j=true :=
  joinRuns (i:=10944) (a:=16) (b:=16) leaf10944 leaf10960
private theorem seg10976_11008 : ∀ j, 10976≤j → j<11008 → cellCheck j=true :=
  joinRuns (i:=10976) (a:=16) (b:=16) leaf10976 leaf10992
private theorem seg11008_11040 : ∀ j, 11008≤j → j<11040 → cellCheck j=true :=
  joinRuns (i:=11008) (a:=16) (b:=16) leaf11008 leaf11024
private theorem seg11040_11072 : ∀ j, 11040≤j → j<11072 → cellCheck j=true :=
  joinRuns (i:=11040) (a:=16) (b:=16) leaf11040 leaf11056
private theorem seg11072_11104 : ∀ j, 11072≤j → j<11104 → cellCheck j=true :=
  joinRuns (i:=11072) (a:=16) (b:=16) leaf11072 leaf11088
private theorem seg11104_11136 : ∀ j, 11104≤j → j<11136 → cellCheck j=true :=
  joinRuns (i:=11104) (a:=16) (b:=16) leaf11104 leaf11120
private theorem seg11136_11168 : ∀ j, 11136≤j → j<11168 → cellCheck j=true :=
  joinRuns (i:=11136) (a:=16) (b:=16) leaf11136 leaf11152
private theorem seg11168_11200 : ∀ j, 11168≤j → j<11200 → cellCheck j=true :=
  joinRuns (i:=11168) (a:=16) (b:=16) leaf11168 leaf11184
private theorem seg11200_11232 : ∀ j, 11200≤j → j<11232 → cellCheck j=true :=
  joinRuns (i:=11200) (a:=16) (b:=16) leaf11200 leaf11216
private theorem seg11232_11264 : ∀ j, 11232≤j → j<11264 → cellCheck j=true :=
  joinRuns (i:=11232) (a:=16) (b:=16) leaf11232 leaf11248
private theorem seg11264_11296 : ∀ j, 11264≤j → j<11296 → cellCheck j=true :=
  joinRuns (i:=11264) (a:=16) (b:=16) leaf11264 leaf11280
private theorem seg11296_11328 : ∀ j, 11296≤j → j<11328 → cellCheck j=true :=
  joinRuns (i:=11296) (a:=16) (b:=16) leaf11296 leaf11312
private theorem seg11328_11360 : ∀ j, 11328≤j → j<11360 → cellCheck j=true :=
  joinRuns (i:=11328) (a:=16) (b:=16) leaf11328 leaf11344
private theorem seg11360_11392 : ∀ j, 11360≤j → j<11392 → cellCheck j=true :=
  joinRuns (i:=11360) (a:=16) (b:=16) leaf11360 leaf11376
private theorem seg11392_11424 : ∀ j, 11392≤j → j<11424 → cellCheck j=true :=
  joinRuns (i:=11392) (a:=16) (b:=16) leaf11392 leaf11408
private theorem seg11424_11456 : ∀ j, 11424≤j → j<11456 → cellCheck j=true :=
  joinRuns (i:=11424) (a:=16) (b:=16) leaf11424 leaf11440
private theorem seg11456_11488 : ∀ j, 11456≤j → j<11488 → cellCheck j=true :=
  joinRuns (i:=11456) (a:=16) (b:=16) leaf11456 leaf11472
private theorem seg11488_11520 : ∀ j, 11488≤j → j<11520 → cellCheck j=true :=
  joinRuns (i:=11488) (a:=16) (b:=16) leaf11488 leaf11504
private theorem seg11520_11552 : ∀ j, 11520≤j → j<11552 → cellCheck j=true :=
  joinRuns (i:=11520) (a:=16) (b:=16) leaf11520 leaf11536
private theorem seg11552_11584 : ∀ j, 11552≤j → j<11584 → cellCheck j=true :=
  joinRuns (i:=11552) (a:=16) (b:=16) leaf11552 leaf11568
private theorem seg11584_11616 : ∀ j, 11584≤j → j<11616 → cellCheck j=true :=
  joinRuns (i:=11584) (a:=16) (b:=16) leaf11584 leaf11600
private theorem seg11616_11648 : ∀ j, 11616≤j → j<11648 → cellCheck j=true :=
  joinRuns (i:=11616) (a:=16) (b:=16) leaf11616 leaf11632
private theorem seg11648_11680 : ∀ j, 11648≤j → j<11680 → cellCheck j=true :=
  joinRuns (i:=11648) (a:=16) (b:=16) leaf11648 leaf11664
private theorem seg11680_11712 : ∀ j, 11680≤j → j<11712 → cellCheck j=true :=
  joinRuns (i:=11680) (a:=16) (b:=16) leaf11680 leaf11696
private theorem seg11712_11744 : ∀ j, 11712≤j → j<11744 → cellCheck j=true :=
  joinRuns (i:=11712) (a:=16) (b:=16) leaf11712 leaf11728
private theorem seg11744_11776 : ∀ j, 11744≤j → j<11776 → cellCheck j=true :=
  joinRuns (i:=11744) (a:=16) (b:=16) leaf11744 leaf11760
private theorem seg11776_11808 : ∀ j, 11776≤j → j<11808 → cellCheck j=true :=
  joinRuns (i:=11776) (a:=16) (b:=16) leaf11776 leaf11792
private theorem seg11808_11840 : ∀ j, 11808≤j → j<11840 → cellCheck j=true :=
  joinRuns (i:=11808) (a:=16) (b:=16) leaf11808 leaf11824
private theorem seg11840_11872 : ∀ j, 11840≤j → j<11872 → cellCheck j=true :=
  joinRuns (i:=11840) (a:=16) (b:=16) leaf11840 leaf11856
private theorem seg11872_11904 : ∀ j, 11872≤j → j<11904 → cellCheck j=true :=
  joinRuns (i:=11872) (a:=16) (b:=16) leaf11872 leaf11888
private theorem seg11904_11936 : ∀ j, 11904≤j → j<11936 → cellCheck j=true :=
  joinRuns (i:=11904) (a:=16) (b:=16) leaf11904 leaf11920
private theorem seg11936_11968 : ∀ j, 11936≤j → j<11968 → cellCheck j=true :=
  joinRuns (i:=11936) (a:=16) (b:=16) leaf11936 leaf11952
private theorem seg11968_12000 : ∀ j, 11968≤j → j<12000 → cellCheck j=true :=
  joinRuns (i:=11968) (a:=16) (b:=16) leaf11968 leaf11984
private theorem seg12000_12032 : ∀ j, 12000≤j → j<12032 → cellCheck j=true :=
  joinRuns (i:=12000) (a:=16) (b:=16) leaf12000 leaf12016
private theorem seg12032_12064 : ∀ j, 12032≤j → j<12064 → cellCheck j=true :=
  joinRuns (i:=12032) (a:=16) (b:=16) leaf12032 leaf12048
private theorem seg12064_12096 : ∀ j, 12064≤j → j<12096 → cellCheck j=true :=
  joinRuns (i:=12064) (a:=16) (b:=16) leaf12064 leaf12080
private theorem seg12096_12128 : ∀ j, 12096≤j → j<12128 → cellCheck j=true :=
  joinRuns (i:=12096) (a:=16) (b:=16) leaf12096 leaf12112
private theorem seg12128_12160 : ∀ j, 12128≤j → j<12160 → cellCheck j=true :=
  joinRuns (i:=12128) (a:=16) (b:=16) leaf12128 leaf12144
private theorem seg12160_12192 : ∀ j, 12160≤j → j<12192 → cellCheck j=true :=
  joinRuns (i:=12160) (a:=16) (b:=16) leaf12160 leaf12176
private theorem seg12192_12224 : ∀ j, 12192≤j → j<12224 → cellCheck j=true :=
  joinRuns (i:=12192) (a:=16) (b:=16) leaf12192 leaf12208
private theorem seg12224_12256 : ∀ j, 12224≤j → j<12256 → cellCheck j=true :=
  joinRuns (i:=12224) (a:=16) (b:=16) leaf12224 leaf12240
private theorem seg12256_12288 : ∀ j, 12256≤j → j<12288 → cellCheck j=true :=
  joinRuns (i:=12256) (a:=16) (b:=16) leaf12256 leaf12272
private theorem seg10240_10304 : ∀ j, 10240≤j → j<10304 → cellCheck j=true :=
  joinRuns (i:=10240) (a:=32) (b:=32) seg10240_10272 seg10272_10304
private theorem seg10304_10368 : ∀ j, 10304≤j → j<10368 → cellCheck j=true :=
  joinRuns (i:=10304) (a:=32) (b:=32) seg10304_10336 seg10336_10368
private theorem seg10368_10432 : ∀ j, 10368≤j → j<10432 → cellCheck j=true :=
  joinRuns (i:=10368) (a:=32) (b:=32) seg10368_10400 seg10400_10432
private theorem seg10432_10496 : ∀ j, 10432≤j → j<10496 → cellCheck j=true :=
  joinRuns (i:=10432) (a:=32) (b:=32) seg10432_10464 seg10464_10496
private theorem seg10496_10560 : ∀ j, 10496≤j → j<10560 → cellCheck j=true :=
  joinRuns (i:=10496) (a:=32) (b:=32) seg10496_10528 seg10528_10560
private theorem seg10560_10624 : ∀ j, 10560≤j → j<10624 → cellCheck j=true :=
  joinRuns (i:=10560) (a:=32) (b:=32) seg10560_10592 seg10592_10624
private theorem seg10624_10688 : ∀ j, 10624≤j → j<10688 → cellCheck j=true :=
  joinRuns (i:=10624) (a:=32) (b:=32) seg10624_10656 seg10656_10688
private theorem seg10688_10752 : ∀ j, 10688≤j → j<10752 → cellCheck j=true :=
  joinRuns (i:=10688) (a:=32) (b:=32) seg10688_10720 seg10720_10752
private theorem seg10752_10816 : ∀ j, 10752≤j → j<10816 → cellCheck j=true :=
  joinRuns (i:=10752) (a:=32) (b:=32) seg10752_10784 seg10784_10816
private theorem seg10816_10880 : ∀ j, 10816≤j → j<10880 → cellCheck j=true :=
  joinRuns (i:=10816) (a:=32) (b:=32) seg10816_10848 seg10848_10880
private theorem seg10880_10944 : ∀ j, 10880≤j → j<10944 → cellCheck j=true :=
  joinRuns (i:=10880) (a:=32) (b:=32) seg10880_10912 seg10912_10944
private theorem seg10944_11008 : ∀ j, 10944≤j → j<11008 → cellCheck j=true :=
  joinRuns (i:=10944) (a:=32) (b:=32) seg10944_10976 seg10976_11008
private theorem seg11008_11072 : ∀ j, 11008≤j → j<11072 → cellCheck j=true :=
  joinRuns (i:=11008) (a:=32) (b:=32) seg11008_11040 seg11040_11072
private theorem seg11072_11136 : ∀ j, 11072≤j → j<11136 → cellCheck j=true :=
  joinRuns (i:=11072) (a:=32) (b:=32) seg11072_11104 seg11104_11136
private theorem seg11136_11200 : ∀ j, 11136≤j → j<11200 → cellCheck j=true :=
  joinRuns (i:=11136) (a:=32) (b:=32) seg11136_11168 seg11168_11200
private theorem seg11200_11264 : ∀ j, 11200≤j → j<11264 → cellCheck j=true :=
  joinRuns (i:=11200) (a:=32) (b:=32) seg11200_11232 seg11232_11264
private theorem seg11264_11328 : ∀ j, 11264≤j → j<11328 → cellCheck j=true :=
  joinRuns (i:=11264) (a:=32) (b:=32) seg11264_11296 seg11296_11328
private theorem seg11328_11392 : ∀ j, 11328≤j → j<11392 → cellCheck j=true :=
  joinRuns (i:=11328) (a:=32) (b:=32) seg11328_11360 seg11360_11392
private theorem seg11392_11456 : ∀ j, 11392≤j → j<11456 → cellCheck j=true :=
  joinRuns (i:=11392) (a:=32) (b:=32) seg11392_11424 seg11424_11456
private theorem seg11456_11520 : ∀ j, 11456≤j → j<11520 → cellCheck j=true :=
  joinRuns (i:=11456) (a:=32) (b:=32) seg11456_11488 seg11488_11520
private theorem seg11520_11584 : ∀ j, 11520≤j → j<11584 → cellCheck j=true :=
  joinRuns (i:=11520) (a:=32) (b:=32) seg11520_11552 seg11552_11584
private theorem seg11584_11648 : ∀ j, 11584≤j → j<11648 → cellCheck j=true :=
  joinRuns (i:=11584) (a:=32) (b:=32) seg11584_11616 seg11616_11648
private theorem seg11648_11712 : ∀ j, 11648≤j → j<11712 → cellCheck j=true :=
  joinRuns (i:=11648) (a:=32) (b:=32) seg11648_11680 seg11680_11712
private theorem seg11712_11776 : ∀ j, 11712≤j → j<11776 → cellCheck j=true :=
  joinRuns (i:=11712) (a:=32) (b:=32) seg11712_11744 seg11744_11776
private theorem seg11776_11840 : ∀ j, 11776≤j → j<11840 → cellCheck j=true :=
  joinRuns (i:=11776) (a:=32) (b:=32) seg11776_11808 seg11808_11840
private theorem seg11840_11904 : ∀ j, 11840≤j → j<11904 → cellCheck j=true :=
  joinRuns (i:=11840) (a:=32) (b:=32) seg11840_11872 seg11872_11904
private theorem seg11904_11968 : ∀ j, 11904≤j → j<11968 → cellCheck j=true :=
  joinRuns (i:=11904) (a:=32) (b:=32) seg11904_11936 seg11936_11968
private theorem seg11968_12032 : ∀ j, 11968≤j → j<12032 → cellCheck j=true :=
  joinRuns (i:=11968) (a:=32) (b:=32) seg11968_12000 seg12000_12032
private theorem seg12032_12096 : ∀ j, 12032≤j → j<12096 → cellCheck j=true :=
  joinRuns (i:=12032) (a:=32) (b:=32) seg12032_12064 seg12064_12096
private theorem seg12096_12160 : ∀ j, 12096≤j → j<12160 → cellCheck j=true :=
  joinRuns (i:=12096) (a:=32) (b:=32) seg12096_12128 seg12128_12160
private theorem seg12160_12224 : ∀ j, 12160≤j → j<12224 → cellCheck j=true :=
  joinRuns (i:=12160) (a:=32) (b:=32) seg12160_12192 seg12192_12224
private theorem seg12224_12288 : ∀ j, 12224≤j → j<12288 → cellCheck j=true :=
  joinRuns (i:=12224) (a:=32) (b:=32) seg12224_12256 seg12256_12288
private theorem seg10240_10368 : ∀ j, 10240≤j → j<10368 → cellCheck j=true :=
  joinRuns (i:=10240) (a:=64) (b:=64) seg10240_10304 seg10304_10368
private theorem seg10368_10496 : ∀ j, 10368≤j → j<10496 → cellCheck j=true :=
  joinRuns (i:=10368) (a:=64) (b:=64) seg10368_10432 seg10432_10496
private theorem seg10496_10624 : ∀ j, 10496≤j → j<10624 → cellCheck j=true :=
  joinRuns (i:=10496) (a:=64) (b:=64) seg10496_10560 seg10560_10624
private theorem seg10624_10752 : ∀ j, 10624≤j → j<10752 → cellCheck j=true :=
  joinRuns (i:=10624) (a:=64) (b:=64) seg10624_10688 seg10688_10752
private theorem seg10752_10880 : ∀ j, 10752≤j → j<10880 → cellCheck j=true :=
  joinRuns (i:=10752) (a:=64) (b:=64) seg10752_10816 seg10816_10880
private theorem seg10880_11008 : ∀ j, 10880≤j → j<11008 → cellCheck j=true :=
  joinRuns (i:=10880) (a:=64) (b:=64) seg10880_10944 seg10944_11008
private theorem seg11008_11136 : ∀ j, 11008≤j → j<11136 → cellCheck j=true :=
  joinRuns (i:=11008) (a:=64) (b:=64) seg11008_11072 seg11072_11136
private theorem seg11136_11264 : ∀ j, 11136≤j → j<11264 → cellCheck j=true :=
  joinRuns (i:=11136) (a:=64) (b:=64) seg11136_11200 seg11200_11264
private theorem seg11264_11392 : ∀ j, 11264≤j → j<11392 → cellCheck j=true :=
  joinRuns (i:=11264) (a:=64) (b:=64) seg11264_11328 seg11328_11392
private theorem seg11392_11520 : ∀ j, 11392≤j → j<11520 → cellCheck j=true :=
  joinRuns (i:=11392) (a:=64) (b:=64) seg11392_11456 seg11456_11520
private theorem seg11520_11648 : ∀ j, 11520≤j → j<11648 → cellCheck j=true :=
  joinRuns (i:=11520) (a:=64) (b:=64) seg11520_11584 seg11584_11648
private theorem seg11648_11776 : ∀ j, 11648≤j → j<11776 → cellCheck j=true :=
  joinRuns (i:=11648) (a:=64) (b:=64) seg11648_11712 seg11712_11776
private theorem seg11776_11904 : ∀ j, 11776≤j → j<11904 → cellCheck j=true :=
  joinRuns (i:=11776) (a:=64) (b:=64) seg11776_11840 seg11840_11904
private theorem seg11904_12032 : ∀ j, 11904≤j → j<12032 → cellCheck j=true :=
  joinRuns (i:=11904) (a:=64) (b:=64) seg11904_11968 seg11968_12032
private theorem seg12032_12160 : ∀ j, 12032≤j → j<12160 → cellCheck j=true :=
  joinRuns (i:=12032) (a:=64) (b:=64) seg12032_12096 seg12096_12160
private theorem seg12160_12288 : ∀ j, 12160≤j → j<12288 → cellCheck j=true :=
  joinRuns (i:=12160) (a:=64) (b:=64) seg12160_12224 seg12224_12288
private theorem seg10240_10496 : ∀ j, 10240≤j → j<10496 → cellCheck j=true :=
  joinRuns (i:=10240) (a:=128) (b:=128) seg10240_10368 seg10368_10496
private theorem seg10496_10752 : ∀ j, 10496≤j → j<10752 → cellCheck j=true :=
  joinRuns (i:=10496) (a:=128) (b:=128) seg10496_10624 seg10624_10752
private theorem seg10752_11008 : ∀ j, 10752≤j → j<11008 → cellCheck j=true :=
  joinRuns (i:=10752) (a:=128) (b:=128) seg10752_10880 seg10880_11008
private theorem seg11008_11264 : ∀ j, 11008≤j → j<11264 → cellCheck j=true :=
  joinRuns (i:=11008) (a:=128) (b:=128) seg11008_11136 seg11136_11264
private theorem seg11264_11520 : ∀ j, 11264≤j → j<11520 → cellCheck j=true :=
  joinRuns (i:=11264) (a:=128) (b:=128) seg11264_11392 seg11392_11520
private theorem seg11520_11776 : ∀ j, 11520≤j → j<11776 → cellCheck j=true :=
  joinRuns (i:=11520) (a:=128) (b:=128) seg11520_11648 seg11648_11776
private theorem seg11776_12032 : ∀ j, 11776≤j → j<12032 → cellCheck j=true :=
  joinRuns (i:=11776) (a:=128) (b:=128) seg11776_11904 seg11904_12032
private theorem seg12032_12288 : ∀ j, 12032≤j → j<12288 → cellCheck j=true :=
  joinRuns (i:=12032) (a:=128) (b:=128) seg12032_12160 seg12160_12288
private theorem seg10240_10752 : ∀ j, 10240≤j → j<10752 → cellCheck j=true :=
  joinRuns (i:=10240) (a:=256) (b:=256) seg10240_10496 seg10496_10752
private theorem seg10752_11264 : ∀ j, 10752≤j → j<11264 → cellCheck j=true :=
  joinRuns (i:=10752) (a:=256) (b:=256) seg10752_11008 seg11008_11264
private theorem seg11264_11776 : ∀ j, 11264≤j → j<11776 → cellCheck j=true :=
  joinRuns (i:=11264) (a:=256) (b:=256) seg11264_11520 seg11520_11776
private theorem seg11776_12288 : ∀ j, 11776≤j → j<12288 → cellCheck j=true :=
  joinRuns (i:=11776) (a:=256) (b:=256) seg11776_12032 seg12032_12288
private theorem seg10240_11264 : ∀ j, 10240≤j → j<11264 → cellCheck j=true :=
  joinRuns (i:=10240) (a:=512) (b:=512) seg10240_10752 seg10752_11264
private theorem seg11264_12288 : ∀ j, 11264≤j → j<12288 → cellCheck j=true :=
  joinRuns (i:=11264) (a:=512) (b:=512) seg11264_11776 seg11776_12288
private theorem seg10240_12288 : ∀ j, 10240≤j → j<12288 → cellCheck j=true :=
  joinRuns (i:=10240) (a:=1024) (b:=1024) seg10240_11264 seg11264_12288
theorem cellStripe10240 : ∀ j, 10240≤j → j<12288 → cellCheck j=true := seg10240_12288
end SplineGap.Dual.Witness
