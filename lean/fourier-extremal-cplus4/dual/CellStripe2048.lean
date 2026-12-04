import NodeChecks
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SplineGap.Dual.Witness
private theorem leaf2048 : ∀ j, 2048≤j → j<2064 → cellCheck j=true :=
  runSound cellCheck 2048 16 (by decide +kernel)
private theorem leaf2064 : ∀ j, 2064≤j → j<2080 → cellCheck j=true :=
  runSound cellCheck 2064 16 (by decide +kernel)
private theorem leaf2080 : ∀ j, 2080≤j → j<2096 → cellCheck j=true :=
  runSound cellCheck 2080 16 (by decide +kernel)
private theorem leaf2096 : ∀ j, 2096≤j → j<2112 → cellCheck j=true :=
  runSound cellCheck 2096 16 (by decide +kernel)
private theorem leaf2112 : ∀ j, 2112≤j → j<2128 → cellCheck j=true :=
  runSound cellCheck 2112 16 (by decide +kernel)
private theorem leaf2128 : ∀ j, 2128≤j → j<2144 → cellCheck j=true :=
  runSound cellCheck 2128 16 (by decide +kernel)
private theorem leaf2144 : ∀ j, 2144≤j → j<2160 → cellCheck j=true :=
  runSound cellCheck 2144 16 (by decide +kernel)
private theorem leaf2160 : ∀ j, 2160≤j → j<2176 → cellCheck j=true :=
  runSound cellCheck 2160 16 (by decide +kernel)
private theorem leaf2176 : ∀ j, 2176≤j → j<2192 → cellCheck j=true :=
  runSound cellCheck 2176 16 (by decide +kernel)
private theorem leaf2192 : ∀ j, 2192≤j → j<2208 → cellCheck j=true :=
  runSound cellCheck 2192 16 (by decide +kernel)
private theorem leaf2208 : ∀ j, 2208≤j → j<2224 → cellCheck j=true :=
  runSound cellCheck 2208 16 (by decide +kernel)
private theorem leaf2224 : ∀ j, 2224≤j → j<2240 → cellCheck j=true :=
  runSound cellCheck 2224 16 (by decide +kernel)
private theorem leaf2240 : ∀ j, 2240≤j → j<2256 → cellCheck j=true :=
  runSound cellCheck 2240 16 (by decide +kernel)
private theorem leaf2256 : ∀ j, 2256≤j → j<2272 → cellCheck j=true :=
  runSound cellCheck 2256 16 (by decide +kernel)
private theorem leaf2272 : ∀ j, 2272≤j → j<2288 → cellCheck j=true :=
  runSound cellCheck 2272 16 (by decide +kernel)
private theorem leaf2288 : ∀ j, 2288≤j → j<2304 → cellCheck j=true :=
  runSound cellCheck 2288 16 (by decide +kernel)
private theorem leaf2304 : ∀ j, 2304≤j → j<2320 → cellCheck j=true :=
  runSound cellCheck 2304 16 (by decide +kernel)
private theorem leaf2320 : ∀ j, 2320≤j → j<2336 → cellCheck j=true :=
  runSound cellCheck 2320 16 (by decide +kernel)
private theorem leaf2336 : ∀ j, 2336≤j → j<2352 → cellCheck j=true :=
  runSound cellCheck 2336 16 (by decide +kernel)
private theorem leaf2352 : ∀ j, 2352≤j → j<2368 → cellCheck j=true :=
  runSound cellCheck 2352 16 (by decide +kernel)
private theorem leaf2368 : ∀ j, 2368≤j → j<2384 → cellCheck j=true :=
  runSound cellCheck 2368 16 (by decide +kernel)
private theorem leaf2384 : ∀ j, 2384≤j → j<2400 → cellCheck j=true :=
  runSound cellCheck 2384 16 (by decide +kernel)
private theorem leaf2400 : ∀ j, 2400≤j → j<2416 → cellCheck j=true :=
  runSound cellCheck 2400 16 (by decide +kernel)
private theorem leaf2416 : ∀ j, 2416≤j → j<2432 → cellCheck j=true :=
  runSound cellCheck 2416 16 (by decide +kernel)
private theorem leaf2432 : ∀ j, 2432≤j → j<2448 → cellCheck j=true :=
  runSound cellCheck 2432 16 (by decide +kernel)
private theorem leaf2448 : ∀ j, 2448≤j → j<2464 → cellCheck j=true :=
  runSound cellCheck 2448 16 (by decide +kernel)
private theorem leaf2464 : ∀ j, 2464≤j → j<2480 → cellCheck j=true :=
  runSound cellCheck 2464 16 (by decide +kernel)
private theorem leaf2480 : ∀ j, 2480≤j → j<2496 → cellCheck j=true :=
  runSound cellCheck 2480 16 (by decide +kernel)
private theorem leaf2496 : ∀ j, 2496≤j → j<2512 → cellCheck j=true :=
  runSound cellCheck 2496 16 (by decide +kernel)
private theorem leaf2512 : ∀ j, 2512≤j → j<2528 → cellCheck j=true :=
  runSound cellCheck 2512 16 (by decide +kernel)
private theorem leaf2528 : ∀ j, 2528≤j → j<2544 → cellCheck j=true :=
  runSound cellCheck 2528 16 (by decide +kernel)
private theorem leaf2544 : ∀ j, 2544≤j → j<2560 → cellCheck j=true :=
  runSound cellCheck 2544 16 (by decide +kernel)
private theorem leaf2560 : ∀ j, 2560≤j → j<2576 → cellCheck j=true :=
  runSound cellCheck 2560 16 (by decide +kernel)
private theorem leaf2576 : ∀ j, 2576≤j → j<2592 → cellCheck j=true :=
  runSound cellCheck 2576 16 (by decide +kernel)
private theorem leaf2592 : ∀ j, 2592≤j → j<2608 → cellCheck j=true :=
  runSound cellCheck 2592 16 (by decide +kernel)
private theorem leaf2608 : ∀ j, 2608≤j → j<2624 → cellCheck j=true :=
  runSound cellCheck 2608 16 (by decide +kernel)
private theorem leaf2624 : ∀ j, 2624≤j → j<2640 → cellCheck j=true :=
  runSound cellCheck 2624 16 (by decide +kernel)
private theorem leaf2640 : ∀ j, 2640≤j → j<2656 → cellCheck j=true :=
  runSound cellCheck 2640 16 (by decide +kernel)
private theorem leaf2656 : ∀ j, 2656≤j → j<2672 → cellCheck j=true :=
  runSound cellCheck 2656 16 (by decide +kernel)
private theorem leaf2672 : ∀ j, 2672≤j → j<2688 → cellCheck j=true :=
  runSound cellCheck 2672 16 (by decide +kernel)
private theorem leaf2688 : ∀ j, 2688≤j → j<2704 → cellCheck j=true :=
  runSound cellCheck 2688 16 (by decide +kernel)
private theorem leaf2704 : ∀ j, 2704≤j → j<2720 → cellCheck j=true :=
  runSound cellCheck 2704 16 (by decide +kernel)
private theorem leaf2720 : ∀ j, 2720≤j → j<2736 → cellCheck j=true :=
  runSound cellCheck 2720 16 (by decide +kernel)
private theorem leaf2736 : ∀ j, 2736≤j → j<2752 → cellCheck j=true :=
  runSound cellCheck 2736 16 (by decide +kernel)
private theorem leaf2752 : ∀ j, 2752≤j → j<2768 → cellCheck j=true :=
  runSound cellCheck 2752 16 (by decide +kernel)
private theorem leaf2768 : ∀ j, 2768≤j → j<2784 → cellCheck j=true :=
  runSound cellCheck 2768 16 (by decide +kernel)
private theorem leaf2784 : ∀ j, 2784≤j → j<2800 → cellCheck j=true :=
  runSound cellCheck 2784 16 (by decide +kernel)
private theorem leaf2800 : ∀ j, 2800≤j → j<2816 → cellCheck j=true :=
  runSound cellCheck 2800 16 (by decide +kernel)
private theorem leaf2816 : ∀ j, 2816≤j → j<2832 → cellCheck j=true :=
  runSound cellCheck 2816 16 (by decide +kernel)
private theorem leaf2832 : ∀ j, 2832≤j → j<2848 → cellCheck j=true :=
  runSound cellCheck 2832 16 (by decide +kernel)
private theorem leaf2848 : ∀ j, 2848≤j → j<2864 → cellCheck j=true :=
  runSound cellCheck 2848 16 (by decide +kernel)
private theorem leaf2864 : ∀ j, 2864≤j → j<2880 → cellCheck j=true :=
  runSound cellCheck 2864 16 (by decide +kernel)
private theorem leaf2880 : ∀ j, 2880≤j → j<2896 → cellCheck j=true :=
  runSound cellCheck 2880 16 (by decide +kernel)
private theorem leaf2896 : ∀ j, 2896≤j → j<2912 → cellCheck j=true :=
  runSound cellCheck 2896 16 (by decide +kernel)
private theorem leaf2912 : ∀ j, 2912≤j → j<2928 → cellCheck j=true :=
  runSound cellCheck 2912 16 (by decide +kernel)
private theorem leaf2928 : ∀ j, 2928≤j → j<2944 → cellCheck j=true :=
  runSound cellCheck 2928 16 (by decide +kernel)
private theorem leaf2944 : ∀ j, 2944≤j → j<2960 → cellCheck j=true :=
  runSound cellCheck 2944 16 (by decide +kernel)
private theorem leaf2960 : ∀ j, 2960≤j → j<2976 → cellCheck j=true :=
  runSound cellCheck 2960 16 (by decide +kernel)
private theorem leaf2976 : ∀ j, 2976≤j → j<2992 → cellCheck j=true :=
  runSound cellCheck 2976 16 (by decide +kernel)
private theorem leaf2992 : ∀ j, 2992≤j → j<3008 → cellCheck j=true :=
  runSound cellCheck 2992 16 (by decide +kernel)
private theorem leaf3008 : ∀ j, 3008≤j → j<3024 → cellCheck j=true :=
  runSound cellCheck 3008 16 (by decide +kernel)
private theorem leaf3024 : ∀ j, 3024≤j → j<3040 → cellCheck j=true :=
  runSound cellCheck 3024 16 (by decide +kernel)
private theorem leaf3040 : ∀ j, 3040≤j → j<3056 → cellCheck j=true :=
  runSound cellCheck 3040 16 (by decide +kernel)
private theorem leaf3056 : ∀ j, 3056≤j → j<3072 → cellCheck j=true :=
  runSound cellCheck 3056 16 (by decide +kernel)
private theorem leaf3072 : ∀ j, 3072≤j → j<3088 → cellCheck j=true :=
  runSound cellCheck 3072 16 (by decide +kernel)
private theorem leaf3088 : ∀ j, 3088≤j → j<3104 → cellCheck j=true :=
  runSound cellCheck 3088 16 (by decide +kernel)
private theorem leaf3104 : ∀ j, 3104≤j → j<3120 → cellCheck j=true :=
  runSound cellCheck 3104 16 (by decide +kernel)
private theorem leaf3120 : ∀ j, 3120≤j → j<3136 → cellCheck j=true :=
  runSound cellCheck 3120 16 (by decide +kernel)
private theorem leaf3136 : ∀ j, 3136≤j → j<3152 → cellCheck j=true :=
  runSound cellCheck 3136 16 (by decide +kernel)
private theorem leaf3152 : ∀ j, 3152≤j → j<3168 → cellCheck j=true :=
  runSound cellCheck 3152 16 (by decide +kernel)
private theorem leaf3168 : ∀ j, 3168≤j → j<3184 → cellCheck j=true :=
  runSound cellCheck 3168 16 (by decide +kernel)
private theorem leaf3184 : ∀ j, 3184≤j → j<3200 → cellCheck j=true :=
  runSound cellCheck 3184 16 (by decide +kernel)
private theorem leaf3200 : ∀ j, 3200≤j → j<3216 → cellCheck j=true :=
  runSound cellCheck 3200 16 (by decide +kernel)
private theorem leaf3216 : ∀ j, 3216≤j → j<3232 → cellCheck j=true :=
  runSound cellCheck 3216 16 (by decide +kernel)
private theorem leaf3232 : ∀ j, 3232≤j → j<3248 → cellCheck j=true :=
  runSound cellCheck 3232 16 (by decide +kernel)
private theorem leaf3248 : ∀ j, 3248≤j → j<3264 → cellCheck j=true :=
  runSound cellCheck 3248 16 (by decide +kernel)
private theorem leaf3264 : ∀ j, 3264≤j → j<3280 → cellCheck j=true :=
  runSound cellCheck 3264 16 (by decide +kernel)
private theorem leaf3280 : ∀ j, 3280≤j → j<3296 → cellCheck j=true :=
  runSound cellCheck 3280 16 (by decide +kernel)
private theorem leaf3296 : ∀ j, 3296≤j → j<3312 → cellCheck j=true :=
  runSound cellCheck 3296 16 (by decide +kernel)
private theorem leaf3312 : ∀ j, 3312≤j → j<3328 → cellCheck j=true :=
  runSound cellCheck 3312 16 (by decide +kernel)
private theorem leaf3328 : ∀ j, 3328≤j → j<3344 → cellCheck j=true :=
  runSound cellCheck 3328 16 (by decide +kernel)
private theorem leaf3344 : ∀ j, 3344≤j → j<3360 → cellCheck j=true :=
  runSound cellCheck 3344 16 (by decide +kernel)
private theorem leaf3360 : ∀ j, 3360≤j → j<3376 → cellCheck j=true :=
  runSound cellCheck 3360 16 (by decide +kernel)
private theorem leaf3376 : ∀ j, 3376≤j → j<3392 → cellCheck j=true :=
  runSound cellCheck 3376 16 (by decide +kernel)
private theorem leaf3392 : ∀ j, 3392≤j → j<3408 → cellCheck j=true :=
  runSound cellCheck 3392 16 (by decide +kernel)
private theorem leaf3408 : ∀ j, 3408≤j → j<3424 → cellCheck j=true :=
  runSound cellCheck 3408 16 (by decide +kernel)
private theorem leaf3424 : ∀ j, 3424≤j → j<3440 → cellCheck j=true :=
  runSound cellCheck 3424 16 (by decide +kernel)
private theorem leaf3440 : ∀ j, 3440≤j → j<3456 → cellCheck j=true :=
  runSound cellCheck 3440 16 (by decide +kernel)
private theorem leaf3456 : ∀ j, 3456≤j → j<3472 → cellCheck j=true :=
  runSound cellCheck 3456 16 (by decide +kernel)
private theorem leaf3472 : ∀ j, 3472≤j → j<3488 → cellCheck j=true :=
  runSound cellCheck 3472 16 (by decide +kernel)
private theorem leaf3488 : ∀ j, 3488≤j → j<3504 → cellCheck j=true :=
  runSound cellCheck 3488 16 (by decide +kernel)
private theorem leaf3504 : ∀ j, 3504≤j → j<3520 → cellCheck j=true :=
  runSound cellCheck 3504 16 (by decide +kernel)
private theorem leaf3520 : ∀ j, 3520≤j → j<3536 → cellCheck j=true :=
  runSound cellCheck 3520 16 (by decide +kernel)
private theorem leaf3536 : ∀ j, 3536≤j → j<3552 → cellCheck j=true :=
  runSound cellCheck 3536 16 (by decide +kernel)
private theorem leaf3552 : ∀ j, 3552≤j → j<3568 → cellCheck j=true :=
  runSound cellCheck 3552 16 (by decide +kernel)
private theorem leaf3568 : ∀ j, 3568≤j → j<3584 → cellCheck j=true :=
  runSound cellCheck 3568 16 (by decide +kernel)
private theorem leaf3584 : ∀ j, 3584≤j → j<3600 → cellCheck j=true :=
  runSound cellCheck 3584 16 (by decide +kernel)
private theorem leaf3600 : ∀ j, 3600≤j → j<3616 → cellCheck j=true :=
  runSound cellCheck 3600 16 (by decide +kernel)
private theorem leaf3616 : ∀ j, 3616≤j → j<3632 → cellCheck j=true :=
  runSound cellCheck 3616 16 (by decide +kernel)
private theorem leaf3632 : ∀ j, 3632≤j → j<3648 → cellCheck j=true :=
  runSound cellCheck 3632 16 (by decide +kernel)
private theorem leaf3648 : ∀ j, 3648≤j → j<3664 → cellCheck j=true :=
  runSound cellCheck 3648 16 (by decide +kernel)
private theorem leaf3664 : ∀ j, 3664≤j → j<3680 → cellCheck j=true :=
  runSound cellCheck 3664 16 (by decide +kernel)
private theorem leaf3680 : ∀ j, 3680≤j → j<3696 → cellCheck j=true :=
  runSound cellCheck 3680 16 (by decide +kernel)
private theorem leaf3696 : ∀ j, 3696≤j → j<3712 → cellCheck j=true :=
  runSound cellCheck 3696 16 (by decide +kernel)
private theorem leaf3712 : ∀ j, 3712≤j → j<3728 → cellCheck j=true :=
  runSound cellCheck 3712 16 (by decide +kernel)
private theorem leaf3728 : ∀ j, 3728≤j → j<3744 → cellCheck j=true :=
  runSound cellCheck 3728 16 (by decide +kernel)
private theorem leaf3744 : ∀ j, 3744≤j → j<3760 → cellCheck j=true :=
  runSound cellCheck 3744 16 (by decide +kernel)
private theorem leaf3760 : ∀ j, 3760≤j → j<3776 → cellCheck j=true :=
  runSound cellCheck 3760 16 (by decide +kernel)
private theorem leaf3776 : ∀ j, 3776≤j → j<3792 → cellCheck j=true :=
  runSound cellCheck 3776 16 (by decide +kernel)
private theorem leaf3792 : ∀ j, 3792≤j → j<3808 → cellCheck j=true :=
  runSound cellCheck 3792 16 (by decide +kernel)
private theorem leaf3808 : ∀ j, 3808≤j → j<3824 → cellCheck j=true :=
  runSound cellCheck 3808 16 (by decide +kernel)
private theorem leaf3824 : ∀ j, 3824≤j → j<3840 → cellCheck j=true :=
  runSound cellCheck 3824 16 (by decide +kernel)
private theorem leaf3840 : ∀ j, 3840≤j → j<3856 → cellCheck j=true :=
  runSound cellCheck 3840 16 (by decide +kernel)
private theorem leaf3856 : ∀ j, 3856≤j → j<3872 → cellCheck j=true :=
  runSound cellCheck 3856 16 (by decide +kernel)
private theorem leaf3872 : ∀ j, 3872≤j → j<3888 → cellCheck j=true :=
  runSound cellCheck 3872 16 (by decide +kernel)
private theorem leaf3888 : ∀ j, 3888≤j → j<3904 → cellCheck j=true :=
  runSound cellCheck 3888 16 (by decide +kernel)
private theorem leaf3904 : ∀ j, 3904≤j → j<3920 → cellCheck j=true :=
  runSound cellCheck 3904 16 (by decide +kernel)
private theorem leaf3920 : ∀ j, 3920≤j → j<3936 → cellCheck j=true :=
  runSound cellCheck 3920 16 (by decide +kernel)
private theorem leaf3936 : ∀ j, 3936≤j → j<3952 → cellCheck j=true :=
  runSound cellCheck 3936 16 (by decide +kernel)
private theorem leaf3952 : ∀ j, 3952≤j → j<3968 → cellCheck j=true :=
  runSound cellCheck 3952 16 (by decide +kernel)
private theorem leaf3968 : ∀ j, 3968≤j → j<3984 → cellCheck j=true :=
  runSound cellCheck 3968 16 (by decide +kernel)
private theorem leaf3984 : ∀ j, 3984≤j → j<4000 → cellCheck j=true :=
  runSound cellCheck 3984 16 (by decide +kernel)
private theorem leaf4000 : ∀ j, 4000≤j → j<4016 → cellCheck j=true :=
  runSound cellCheck 4000 16 (by decide +kernel)
private theorem leaf4016 : ∀ j, 4016≤j → j<4032 → cellCheck j=true :=
  runSound cellCheck 4016 16 (by decide +kernel)
private theorem leaf4032 : ∀ j, 4032≤j → j<4048 → cellCheck j=true :=
  runSound cellCheck 4032 16 (by decide +kernel)
private theorem leaf4048 : ∀ j, 4048≤j → j<4064 → cellCheck j=true :=
  runSound cellCheck 4048 16 (by decide +kernel)
private theorem leaf4064 : ∀ j, 4064≤j → j<4080 → cellCheck j=true :=
  runSound cellCheck 4064 16 (by decide +kernel)
private theorem leaf4080 : ∀ j, 4080≤j → j<4096 → cellCheck j=true :=
  runSound cellCheck 4080 16 (by decide +kernel)
private theorem seg2048_2080 : ∀ j, 2048≤j → j<2080 → cellCheck j=true :=
  joinRuns (i:=2048) (a:=16) (b:=16) leaf2048 leaf2064
private theorem seg2080_2112 : ∀ j, 2080≤j → j<2112 → cellCheck j=true :=
  joinRuns (i:=2080) (a:=16) (b:=16) leaf2080 leaf2096
private theorem seg2112_2144 : ∀ j, 2112≤j → j<2144 → cellCheck j=true :=
  joinRuns (i:=2112) (a:=16) (b:=16) leaf2112 leaf2128
private theorem seg2144_2176 : ∀ j, 2144≤j → j<2176 → cellCheck j=true :=
  joinRuns (i:=2144) (a:=16) (b:=16) leaf2144 leaf2160
private theorem seg2176_2208 : ∀ j, 2176≤j → j<2208 → cellCheck j=true :=
  joinRuns (i:=2176) (a:=16) (b:=16) leaf2176 leaf2192
private theorem seg2208_2240 : ∀ j, 2208≤j → j<2240 → cellCheck j=true :=
  joinRuns (i:=2208) (a:=16) (b:=16) leaf2208 leaf2224
private theorem seg2240_2272 : ∀ j, 2240≤j → j<2272 → cellCheck j=true :=
  joinRuns (i:=2240) (a:=16) (b:=16) leaf2240 leaf2256
private theorem seg2272_2304 : ∀ j, 2272≤j → j<2304 → cellCheck j=true :=
  joinRuns (i:=2272) (a:=16) (b:=16) leaf2272 leaf2288
private theorem seg2304_2336 : ∀ j, 2304≤j → j<2336 → cellCheck j=true :=
  joinRuns (i:=2304) (a:=16) (b:=16) leaf2304 leaf2320
private theorem seg2336_2368 : ∀ j, 2336≤j → j<2368 → cellCheck j=true :=
  joinRuns (i:=2336) (a:=16) (b:=16) leaf2336 leaf2352
private theorem seg2368_2400 : ∀ j, 2368≤j → j<2400 → cellCheck j=true :=
  joinRuns (i:=2368) (a:=16) (b:=16) leaf2368 leaf2384
private theorem seg2400_2432 : ∀ j, 2400≤j → j<2432 → cellCheck j=true :=
  joinRuns (i:=2400) (a:=16) (b:=16) leaf2400 leaf2416
private theorem seg2432_2464 : ∀ j, 2432≤j → j<2464 → cellCheck j=true :=
  joinRuns (i:=2432) (a:=16) (b:=16) leaf2432 leaf2448
private theorem seg2464_2496 : ∀ j, 2464≤j → j<2496 → cellCheck j=true :=
  joinRuns (i:=2464) (a:=16) (b:=16) leaf2464 leaf2480
private theorem seg2496_2528 : ∀ j, 2496≤j → j<2528 → cellCheck j=true :=
  joinRuns (i:=2496) (a:=16) (b:=16) leaf2496 leaf2512
private theorem seg2528_2560 : ∀ j, 2528≤j → j<2560 → cellCheck j=true :=
  joinRuns (i:=2528) (a:=16) (b:=16) leaf2528 leaf2544
private theorem seg2560_2592 : ∀ j, 2560≤j → j<2592 → cellCheck j=true :=
  joinRuns (i:=2560) (a:=16) (b:=16) leaf2560 leaf2576
private theorem seg2592_2624 : ∀ j, 2592≤j → j<2624 → cellCheck j=true :=
  joinRuns (i:=2592) (a:=16) (b:=16) leaf2592 leaf2608
private theorem seg2624_2656 : ∀ j, 2624≤j → j<2656 → cellCheck j=true :=
  joinRuns (i:=2624) (a:=16) (b:=16) leaf2624 leaf2640
private theorem seg2656_2688 : ∀ j, 2656≤j → j<2688 → cellCheck j=true :=
  joinRuns (i:=2656) (a:=16) (b:=16) leaf2656 leaf2672
private theorem seg2688_2720 : ∀ j, 2688≤j → j<2720 → cellCheck j=true :=
  joinRuns (i:=2688) (a:=16) (b:=16) leaf2688 leaf2704
private theorem seg2720_2752 : ∀ j, 2720≤j → j<2752 → cellCheck j=true :=
  joinRuns (i:=2720) (a:=16) (b:=16) leaf2720 leaf2736
private theorem seg2752_2784 : ∀ j, 2752≤j → j<2784 → cellCheck j=true :=
  joinRuns (i:=2752) (a:=16) (b:=16) leaf2752 leaf2768
private theorem seg2784_2816 : ∀ j, 2784≤j → j<2816 → cellCheck j=true :=
  joinRuns (i:=2784) (a:=16) (b:=16) leaf2784 leaf2800
private theorem seg2816_2848 : ∀ j, 2816≤j → j<2848 → cellCheck j=true :=
  joinRuns (i:=2816) (a:=16) (b:=16) leaf2816 leaf2832
private theorem seg2848_2880 : ∀ j, 2848≤j → j<2880 → cellCheck j=true :=
  joinRuns (i:=2848) (a:=16) (b:=16) leaf2848 leaf2864
private theorem seg2880_2912 : ∀ j, 2880≤j → j<2912 → cellCheck j=true :=
  joinRuns (i:=2880) (a:=16) (b:=16) leaf2880 leaf2896
private theorem seg2912_2944 : ∀ j, 2912≤j → j<2944 → cellCheck j=true :=
  joinRuns (i:=2912) (a:=16) (b:=16) leaf2912 leaf2928
private theorem seg2944_2976 : ∀ j, 2944≤j → j<2976 → cellCheck j=true :=
  joinRuns (i:=2944) (a:=16) (b:=16) leaf2944 leaf2960
private theorem seg2976_3008 : ∀ j, 2976≤j → j<3008 → cellCheck j=true :=
  joinRuns (i:=2976) (a:=16) (b:=16) leaf2976 leaf2992
private theorem seg3008_3040 : ∀ j, 3008≤j → j<3040 → cellCheck j=true :=
  joinRuns (i:=3008) (a:=16) (b:=16) leaf3008 leaf3024
private theorem seg3040_3072 : ∀ j, 3040≤j → j<3072 → cellCheck j=true :=
  joinRuns (i:=3040) (a:=16) (b:=16) leaf3040 leaf3056
private theorem seg3072_3104 : ∀ j, 3072≤j → j<3104 → cellCheck j=true :=
  joinRuns (i:=3072) (a:=16) (b:=16) leaf3072 leaf3088
private theorem seg3104_3136 : ∀ j, 3104≤j → j<3136 → cellCheck j=true :=
  joinRuns (i:=3104) (a:=16) (b:=16) leaf3104 leaf3120
private theorem seg3136_3168 : ∀ j, 3136≤j → j<3168 → cellCheck j=true :=
  joinRuns (i:=3136) (a:=16) (b:=16) leaf3136 leaf3152
private theorem seg3168_3200 : ∀ j, 3168≤j → j<3200 → cellCheck j=true :=
  joinRuns (i:=3168) (a:=16) (b:=16) leaf3168 leaf3184
private theorem seg3200_3232 : ∀ j, 3200≤j → j<3232 → cellCheck j=true :=
  joinRuns (i:=3200) (a:=16) (b:=16) leaf3200 leaf3216
private theorem seg3232_3264 : ∀ j, 3232≤j → j<3264 → cellCheck j=true :=
  joinRuns (i:=3232) (a:=16) (b:=16) leaf3232 leaf3248
private theorem seg3264_3296 : ∀ j, 3264≤j → j<3296 → cellCheck j=true :=
  joinRuns (i:=3264) (a:=16) (b:=16) leaf3264 leaf3280
private theorem seg3296_3328 : ∀ j, 3296≤j → j<3328 → cellCheck j=true :=
  joinRuns (i:=3296) (a:=16) (b:=16) leaf3296 leaf3312
private theorem seg3328_3360 : ∀ j, 3328≤j → j<3360 → cellCheck j=true :=
  joinRuns (i:=3328) (a:=16) (b:=16) leaf3328 leaf3344
private theorem seg3360_3392 : ∀ j, 3360≤j → j<3392 → cellCheck j=true :=
  joinRuns (i:=3360) (a:=16) (b:=16) leaf3360 leaf3376
private theorem seg3392_3424 : ∀ j, 3392≤j → j<3424 → cellCheck j=true :=
  joinRuns (i:=3392) (a:=16) (b:=16) leaf3392 leaf3408
private theorem seg3424_3456 : ∀ j, 3424≤j → j<3456 → cellCheck j=true :=
  joinRuns (i:=3424) (a:=16) (b:=16) leaf3424 leaf3440
private theorem seg3456_3488 : ∀ j, 3456≤j → j<3488 → cellCheck j=true :=
  joinRuns (i:=3456) (a:=16) (b:=16) leaf3456 leaf3472
private theorem seg3488_3520 : ∀ j, 3488≤j → j<3520 → cellCheck j=true :=
  joinRuns (i:=3488) (a:=16) (b:=16) leaf3488 leaf3504
private theorem seg3520_3552 : ∀ j, 3520≤j → j<3552 → cellCheck j=true :=
  joinRuns (i:=3520) (a:=16) (b:=16) leaf3520 leaf3536
private theorem seg3552_3584 : ∀ j, 3552≤j → j<3584 → cellCheck j=true :=
  joinRuns (i:=3552) (a:=16) (b:=16) leaf3552 leaf3568
private theorem seg3584_3616 : ∀ j, 3584≤j → j<3616 → cellCheck j=true :=
  joinRuns (i:=3584) (a:=16) (b:=16) leaf3584 leaf3600
private theorem seg3616_3648 : ∀ j, 3616≤j → j<3648 → cellCheck j=true :=
  joinRuns (i:=3616) (a:=16) (b:=16) leaf3616 leaf3632
private theorem seg3648_3680 : ∀ j, 3648≤j → j<3680 → cellCheck j=true :=
  joinRuns (i:=3648) (a:=16) (b:=16) leaf3648 leaf3664
private theorem seg3680_3712 : ∀ j, 3680≤j → j<3712 → cellCheck j=true :=
  joinRuns (i:=3680) (a:=16) (b:=16) leaf3680 leaf3696
private theorem seg3712_3744 : ∀ j, 3712≤j → j<3744 → cellCheck j=true :=
  joinRuns (i:=3712) (a:=16) (b:=16) leaf3712 leaf3728
private theorem seg3744_3776 : ∀ j, 3744≤j → j<3776 → cellCheck j=true :=
  joinRuns (i:=3744) (a:=16) (b:=16) leaf3744 leaf3760
private theorem seg3776_3808 : ∀ j, 3776≤j → j<3808 → cellCheck j=true :=
  joinRuns (i:=3776) (a:=16) (b:=16) leaf3776 leaf3792
private theorem seg3808_3840 : ∀ j, 3808≤j → j<3840 → cellCheck j=true :=
  joinRuns (i:=3808) (a:=16) (b:=16) leaf3808 leaf3824
private theorem seg3840_3872 : ∀ j, 3840≤j → j<3872 → cellCheck j=true :=
  joinRuns (i:=3840) (a:=16) (b:=16) leaf3840 leaf3856
private theorem seg3872_3904 : ∀ j, 3872≤j → j<3904 → cellCheck j=true :=
  joinRuns (i:=3872) (a:=16) (b:=16) leaf3872 leaf3888
private theorem seg3904_3936 : ∀ j, 3904≤j → j<3936 → cellCheck j=true :=
  joinRuns (i:=3904) (a:=16) (b:=16) leaf3904 leaf3920
private theorem seg3936_3968 : ∀ j, 3936≤j → j<3968 → cellCheck j=true :=
  joinRuns (i:=3936) (a:=16) (b:=16) leaf3936 leaf3952
private theorem seg3968_4000 : ∀ j, 3968≤j → j<4000 → cellCheck j=true :=
  joinRuns (i:=3968) (a:=16) (b:=16) leaf3968 leaf3984
private theorem seg4000_4032 : ∀ j, 4000≤j → j<4032 → cellCheck j=true :=
  joinRuns (i:=4000) (a:=16) (b:=16) leaf4000 leaf4016
private theorem seg4032_4064 : ∀ j, 4032≤j → j<4064 → cellCheck j=true :=
  joinRuns (i:=4032) (a:=16) (b:=16) leaf4032 leaf4048
private theorem seg4064_4096 : ∀ j, 4064≤j → j<4096 → cellCheck j=true :=
  joinRuns (i:=4064) (a:=16) (b:=16) leaf4064 leaf4080
private theorem seg2048_2112 : ∀ j, 2048≤j → j<2112 → cellCheck j=true :=
  joinRuns (i:=2048) (a:=32) (b:=32) seg2048_2080 seg2080_2112
private theorem seg2112_2176 : ∀ j, 2112≤j → j<2176 → cellCheck j=true :=
  joinRuns (i:=2112) (a:=32) (b:=32) seg2112_2144 seg2144_2176
private theorem seg2176_2240 : ∀ j, 2176≤j → j<2240 → cellCheck j=true :=
  joinRuns (i:=2176) (a:=32) (b:=32) seg2176_2208 seg2208_2240
private theorem seg2240_2304 : ∀ j, 2240≤j → j<2304 → cellCheck j=true :=
  joinRuns (i:=2240) (a:=32) (b:=32) seg2240_2272 seg2272_2304
private theorem seg2304_2368 : ∀ j, 2304≤j → j<2368 → cellCheck j=true :=
  joinRuns (i:=2304) (a:=32) (b:=32) seg2304_2336 seg2336_2368
private theorem seg2368_2432 : ∀ j, 2368≤j → j<2432 → cellCheck j=true :=
  joinRuns (i:=2368) (a:=32) (b:=32) seg2368_2400 seg2400_2432
private theorem seg2432_2496 : ∀ j, 2432≤j → j<2496 → cellCheck j=true :=
  joinRuns (i:=2432) (a:=32) (b:=32) seg2432_2464 seg2464_2496
private theorem seg2496_2560 : ∀ j, 2496≤j → j<2560 → cellCheck j=true :=
  joinRuns (i:=2496) (a:=32) (b:=32) seg2496_2528 seg2528_2560
private theorem seg2560_2624 : ∀ j, 2560≤j → j<2624 → cellCheck j=true :=
  joinRuns (i:=2560) (a:=32) (b:=32) seg2560_2592 seg2592_2624
private theorem seg2624_2688 : ∀ j, 2624≤j → j<2688 → cellCheck j=true :=
  joinRuns (i:=2624) (a:=32) (b:=32) seg2624_2656 seg2656_2688
private theorem seg2688_2752 : ∀ j, 2688≤j → j<2752 → cellCheck j=true :=
  joinRuns (i:=2688) (a:=32) (b:=32) seg2688_2720 seg2720_2752
private theorem seg2752_2816 : ∀ j, 2752≤j → j<2816 → cellCheck j=true :=
  joinRuns (i:=2752) (a:=32) (b:=32) seg2752_2784 seg2784_2816
private theorem seg2816_2880 : ∀ j, 2816≤j → j<2880 → cellCheck j=true :=
  joinRuns (i:=2816) (a:=32) (b:=32) seg2816_2848 seg2848_2880
private theorem seg2880_2944 : ∀ j, 2880≤j → j<2944 → cellCheck j=true :=
  joinRuns (i:=2880) (a:=32) (b:=32) seg2880_2912 seg2912_2944
private theorem seg2944_3008 : ∀ j, 2944≤j → j<3008 → cellCheck j=true :=
  joinRuns (i:=2944) (a:=32) (b:=32) seg2944_2976 seg2976_3008
private theorem seg3008_3072 : ∀ j, 3008≤j → j<3072 → cellCheck j=true :=
  joinRuns (i:=3008) (a:=32) (b:=32) seg3008_3040 seg3040_3072
private theorem seg3072_3136 : ∀ j, 3072≤j → j<3136 → cellCheck j=true :=
  joinRuns (i:=3072) (a:=32) (b:=32) seg3072_3104 seg3104_3136
private theorem seg3136_3200 : ∀ j, 3136≤j → j<3200 → cellCheck j=true :=
  joinRuns (i:=3136) (a:=32) (b:=32) seg3136_3168 seg3168_3200
private theorem seg3200_3264 : ∀ j, 3200≤j → j<3264 → cellCheck j=true :=
  joinRuns (i:=3200) (a:=32) (b:=32) seg3200_3232 seg3232_3264
private theorem seg3264_3328 : ∀ j, 3264≤j → j<3328 → cellCheck j=true :=
  joinRuns (i:=3264) (a:=32) (b:=32) seg3264_3296 seg3296_3328
private theorem seg3328_3392 : ∀ j, 3328≤j → j<3392 → cellCheck j=true :=
  joinRuns (i:=3328) (a:=32) (b:=32) seg3328_3360 seg3360_3392
private theorem seg3392_3456 : ∀ j, 3392≤j → j<3456 → cellCheck j=true :=
  joinRuns (i:=3392) (a:=32) (b:=32) seg3392_3424 seg3424_3456
private theorem seg3456_3520 : ∀ j, 3456≤j → j<3520 → cellCheck j=true :=
  joinRuns (i:=3456) (a:=32) (b:=32) seg3456_3488 seg3488_3520
private theorem seg3520_3584 : ∀ j, 3520≤j → j<3584 → cellCheck j=true :=
  joinRuns (i:=3520) (a:=32) (b:=32) seg3520_3552 seg3552_3584
private theorem seg3584_3648 : ∀ j, 3584≤j → j<3648 → cellCheck j=true :=
  joinRuns (i:=3584) (a:=32) (b:=32) seg3584_3616 seg3616_3648
private theorem seg3648_3712 : ∀ j, 3648≤j → j<3712 → cellCheck j=true :=
  joinRuns (i:=3648) (a:=32) (b:=32) seg3648_3680 seg3680_3712
private theorem seg3712_3776 : ∀ j, 3712≤j → j<3776 → cellCheck j=true :=
  joinRuns (i:=3712) (a:=32) (b:=32) seg3712_3744 seg3744_3776
private theorem seg3776_3840 : ∀ j, 3776≤j → j<3840 → cellCheck j=true :=
  joinRuns (i:=3776) (a:=32) (b:=32) seg3776_3808 seg3808_3840
private theorem seg3840_3904 : ∀ j, 3840≤j → j<3904 → cellCheck j=true :=
  joinRuns (i:=3840) (a:=32) (b:=32) seg3840_3872 seg3872_3904
private theorem seg3904_3968 : ∀ j, 3904≤j → j<3968 → cellCheck j=true :=
  joinRuns (i:=3904) (a:=32) (b:=32) seg3904_3936 seg3936_3968
private theorem seg3968_4032 : ∀ j, 3968≤j → j<4032 → cellCheck j=true :=
  joinRuns (i:=3968) (a:=32) (b:=32) seg3968_4000 seg4000_4032
private theorem seg4032_4096 : ∀ j, 4032≤j → j<4096 → cellCheck j=true :=
  joinRuns (i:=4032) (a:=32) (b:=32) seg4032_4064 seg4064_4096
private theorem seg2048_2176 : ∀ j, 2048≤j → j<2176 → cellCheck j=true :=
  joinRuns (i:=2048) (a:=64) (b:=64) seg2048_2112 seg2112_2176
private theorem seg2176_2304 : ∀ j, 2176≤j → j<2304 → cellCheck j=true :=
  joinRuns (i:=2176) (a:=64) (b:=64) seg2176_2240 seg2240_2304
private theorem seg2304_2432 : ∀ j, 2304≤j → j<2432 → cellCheck j=true :=
  joinRuns (i:=2304) (a:=64) (b:=64) seg2304_2368 seg2368_2432
private theorem seg2432_2560 : ∀ j, 2432≤j → j<2560 → cellCheck j=true :=
  joinRuns (i:=2432) (a:=64) (b:=64) seg2432_2496 seg2496_2560
private theorem seg2560_2688 : ∀ j, 2560≤j → j<2688 → cellCheck j=true :=
  joinRuns (i:=2560) (a:=64) (b:=64) seg2560_2624 seg2624_2688
private theorem seg2688_2816 : ∀ j, 2688≤j → j<2816 → cellCheck j=true :=
  joinRuns (i:=2688) (a:=64) (b:=64) seg2688_2752 seg2752_2816
private theorem seg2816_2944 : ∀ j, 2816≤j → j<2944 → cellCheck j=true :=
  joinRuns (i:=2816) (a:=64) (b:=64) seg2816_2880 seg2880_2944
private theorem seg2944_3072 : ∀ j, 2944≤j → j<3072 → cellCheck j=true :=
  joinRuns (i:=2944) (a:=64) (b:=64) seg2944_3008 seg3008_3072
private theorem seg3072_3200 : ∀ j, 3072≤j → j<3200 → cellCheck j=true :=
  joinRuns (i:=3072) (a:=64) (b:=64) seg3072_3136 seg3136_3200
private theorem seg3200_3328 : ∀ j, 3200≤j → j<3328 → cellCheck j=true :=
  joinRuns (i:=3200) (a:=64) (b:=64) seg3200_3264 seg3264_3328
private theorem seg3328_3456 : ∀ j, 3328≤j → j<3456 → cellCheck j=true :=
  joinRuns (i:=3328) (a:=64) (b:=64) seg3328_3392 seg3392_3456
private theorem seg3456_3584 : ∀ j, 3456≤j → j<3584 → cellCheck j=true :=
  joinRuns (i:=3456) (a:=64) (b:=64) seg3456_3520 seg3520_3584
private theorem seg3584_3712 : ∀ j, 3584≤j → j<3712 → cellCheck j=true :=
  joinRuns (i:=3584) (a:=64) (b:=64) seg3584_3648 seg3648_3712
private theorem seg3712_3840 : ∀ j, 3712≤j → j<3840 → cellCheck j=true :=
  joinRuns (i:=3712) (a:=64) (b:=64) seg3712_3776 seg3776_3840
private theorem seg3840_3968 : ∀ j, 3840≤j → j<3968 → cellCheck j=true :=
  joinRuns (i:=3840) (a:=64) (b:=64) seg3840_3904 seg3904_3968
private theorem seg3968_4096 : ∀ j, 3968≤j → j<4096 → cellCheck j=true :=
  joinRuns (i:=3968) (a:=64) (b:=64) seg3968_4032 seg4032_4096
private theorem seg2048_2304 : ∀ j, 2048≤j → j<2304 → cellCheck j=true :=
  joinRuns (i:=2048) (a:=128) (b:=128) seg2048_2176 seg2176_2304
private theorem seg2304_2560 : ∀ j, 2304≤j → j<2560 → cellCheck j=true :=
  joinRuns (i:=2304) (a:=128) (b:=128) seg2304_2432 seg2432_2560
private theorem seg2560_2816 : ∀ j, 2560≤j → j<2816 → cellCheck j=true :=
  joinRuns (i:=2560) (a:=128) (b:=128) seg2560_2688 seg2688_2816
private theorem seg2816_3072 : ∀ j, 2816≤j → j<3072 → cellCheck j=true :=
  joinRuns (i:=2816) (a:=128) (b:=128) seg2816_2944 seg2944_3072
private theorem seg3072_3328 : ∀ j, 3072≤j → j<3328 → cellCheck j=true :=
  joinRuns (i:=3072) (a:=128) (b:=128) seg3072_3200 seg3200_3328
private theorem seg3328_3584 : ∀ j, 3328≤j → j<3584 → cellCheck j=true :=
  joinRuns (i:=3328) (a:=128) (b:=128) seg3328_3456 seg3456_3584
private theorem seg3584_3840 : ∀ j, 3584≤j → j<3840 → cellCheck j=true :=
  joinRuns (i:=3584) (a:=128) (b:=128) seg3584_3712 seg3712_3840
private theorem seg3840_4096 : ∀ j, 3840≤j → j<4096 → cellCheck j=true :=
  joinRuns (i:=3840) (a:=128) (b:=128) seg3840_3968 seg3968_4096
private theorem seg2048_2560 : ∀ j, 2048≤j → j<2560 → cellCheck j=true :=
  joinRuns (i:=2048) (a:=256) (b:=256) seg2048_2304 seg2304_2560
private theorem seg2560_3072 : ∀ j, 2560≤j → j<3072 → cellCheck j=true :=
  joinRuns (i:=2560) (a:=256) (b:=256) seg2560_2816 seg2816_3072
private theorem seg3072_3584 : ∀ j, 3072≤j → j<3584 → cellCheck j=true :=
  joinRuns (i:=3072) (a:=256) (b:=256) seg3072_3328 seg3328_3584
private theorem seg3584_4096 : ∀ j, 3584≤j → j<4096 → cellCheck j=true :=
  joinRuns (i:=3584) (a:=256) (b:=256) seg3584_3840 seg3840_4096
private theorem seg2048_3072 : ∀ j, 2048≤j → j<3072 → cellCheck j=true :=
  joinRuns (i:=2048) (a:=512) (b:=512) seg2048_2560 seg2560_3072
private theorem seg3072_4096 : ∀ j, 3072≤j → j<4096 → cellCheck j=true :=
  joinRuns (i:=3072) (a:=512) (b:=512) seg3072_3584 seg3584_4096
private theorem seg2048_4096 : ∀ j, 2048≤j → j<4096 → cellCheck j=true :=
  joinRuns (i:=2048) (a:=1024) (b:=1024) seg2048_3072 seg3072_4096
theorem cellStripe2048 : ∀ j, 2048≤j → j<4096 → cellCheck j=true := seg2048_4096
end SplineGap.Dual.Witness
