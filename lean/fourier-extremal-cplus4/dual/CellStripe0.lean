import NodeChecks
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SplineGap.Dual.Witness
private theorem leaf0 : ∀ j, 0≤j → j<16 → cellCheck j=true :=
  runSound cellCheck 0 16 (by decide +kernel)
private theorem leaf16 : ∀ j, 16≤j → j<32 → cellCheck j=true :=
  runSound cellCheck 16 16 (by decide +kernel)
private theorem leaf32 : ∀ j, 32≤j → j<48 → cellCheck j=true :=
  runSound cellCheck 32 16 (by decide +kernel)
private theorem leaf48 : ∀ j, 48≤j → j<64 → cellCheck j=true :=
  runSound cellCheck 48 16 (by decide +kernel)
private theorem leaf64 : ∀ j, 64≤j → j<80 → cellCheck j=true :=
  runSound cellCheck 64 16 (by decide +kernel)
private theorem leaf80 : ∀ j, 80≤j → j<96 → cellCheck j=true :=
  runSound cellCheck 80 16 (by decide +kernel)
private theorem leaf96 : ∀ j, 96≤j → j<112 → cellCheck j=true :=
  runSound cellCheck 96 16 (by decide +kernel)
private theorem leaf112 : ∀ j, 112≤j → j<128 → cellCheck j=true :=
  runSound cellCheck 112 16 (by decide +kernel)
private theorem leaf128 : ∀ j, 128≤j → j<144 → cellCheck j=true :=
  runSound cellCheck 128 16 (by decide +kernel)
private theorem leaf144 : ∀ j, 144≤j → j<160 → cellCheck j=true :=
  runSound cellCheck 144 16 (by decide +kernel)
private theorem leaf160 : ∀ j, 160≤j → j<176 → cellCheck j=true :=
  runSound cellCheck 160 16 (by decide +kernel)
private theorem leaf176 : ∀ j, 176≤j → j<192 → cellCheck j=true :=
  runSound cellCheck 176 16 (by decide +kernel)
private theorem leaf192 : ∀ j, 192≤j → j<208 → cellCheck j=true :=
  runSound cellCheck 192 16 (by decide +kernel)
private theorem leaf208 : ∀ j, 208≤j → j<224 → cellCheck j=true :=
  runSound cellCheck 208 16 (by decide +kernel)
private theorem leaf224 : ∀ j, 224≤j → j<240 → cellCheck j=true :=
  runSound cellCheck 224 16 (by decide +kernel)
private theorem leaf240 : ∀ j, 240≤j → j<256 → cellCheck j=true :=
  runSound cellCheck 240 16 (by decide +kernel)
private theorem leaf256 : ∀ j, 256≤j → j<272 → cellCheck j=true :=
  runSound cellCheck 256 16 (by decide +kernel)
private theorem leaf272 : ∀ j, 272≤j → j<288 → cellCheck j=true :=
  runSound cellCheck 272 16 (by decide +kernel)
private theorem leaf288 : ∀ j, 288≤j → j<304 → cellCheck j=true :=
  runSound cellCheck 288 16 (by decide +kernel)
private theorem leaf304 : ∀ j, 304≤j → j<320 → cellCheck j=true :=
  runSound cellCheck 304 16 (by decide +kernel)
private theorem leaf320 : ∀ j, 320≤j → j<336 → cellCheck j=true :=
  runSound cellCheck 320 16 (by decide +kernel)
private theorem leaf336 : ∀ j, 336≤j → j<352 → cellCheck j=true :=
  runSound cellCheck 336 16 (by decide +kernel)
private theorem leaf352 : ∀ j, 352≤j → j<368 → cellCheck j=true :=
  runSound cellCheck 352 16 (by decide +kernel)
private theorem leaf368 : ∀ j, 368≤j → j<384 → cellCheck j=true :=
  runSound cellCheck 368 16 (by decide +kernel)
private theorem leaf384 : ∀ j, 384≤j → j<400 → cellCheck j=true :=
  runSound cellCheck 384 16 (by decide +kernel)
private theorem leaf400 : ∀ j, 400≤j → j<416 → cellCheck j=true :=
  runSound cellCheck 400 16 (by decide +kernel)
private theorem leaf416 : ∀ j, 416≤j → j<432 → cellCheck j=true :=
  runSound cellCheck 416 16 (by decide +kernel)
private theorem leaf432 : ∀ j, 432≤j → j<448 → cellCheck j=true :=
  runSound cellCheck 432 16 (by decide +kernel)
private theorem leaf448 : ∀ j, 448≤j → j<464 → cellCheck j=true :=
  runSound cellCheck 448 16 (by decide +kernel)
private theorem leaf464 : ∀ j, 464≤j → j<480 → cellCheck j=true :=
  runSound cellCheck 464 16 (by decide +kernel)
private theorem leaf480 : ∀ j, 480≤j → j<496 → cellCheck j=true :=
  runSound cellCheck 480 16 (by decide +kernel)
private theorem leaf496 : ∀ j, 496≤j → j<512 → cellCheck j=true :=
  runSound cellCheck 496 16 (by decide +kernel)
private theorem leaf512 : ∀ j, 512≤j → j<528 → cellCheck j=true :=
  runSound cellCheck 512 16 (by decide +kernel)
private theorem leaf528 : ∀ j, 528≤j → j<544 → cellCheck j=true :=
  runSound cellCheck 528 16 (by decide +kernel)
private theorem leaf544 : ∀ j, 544≤j → j<560 → cellCheck j=true :=
  runSound cellCheck 544 16 (by decide +kernel)
private theorem leaf560 : ∀ j, 560≤j → j<576 → cellCheck j=true :=
  runSound cellCheck 560 16 (by decide +kernel)
private theorem leaf576 : ∀ j, 576≤j → j<592 → cellCheck j=true :=
  runSound cellCheck 576 16 (by decide +kernel)
private theorem leaf592 : ∀ j, 592≤j → j<608 → cellCheck j=true :=
  runSound cellCheck 592 16 (by decide +kernel)
private theorem leaf608 : ∀ j, 608≤j → j<624 → cellCheck j=true :=
  runSound cellCheck 608 16 (by decide +kernel)
private theorem leaf624 : ∀ j, 624≤j → j<640 → cellCheck j=true :=
  runSound cellCheck 624 16 (by decide +kernel)
private theorem leaf640 : ∀ j, 640≤j → j<656 → cellCheck j=true :=
  runSound cellCheck 640 16 (by decide +kernel)
private theorem leaf656 : ∀ j, 656≤j → j<672 → cellCheck j=true :=
  runSound cellCheck 656 16 (by decide +kernel)
private theorem leaf672 : ∀ j, 672≤j → j<688 → cellCheck j=true :=
  runSound cellCheck 672 16 (by decide +kernel)
private theorem leaf688 : ∀ j, 688≤j → j<704 → cellCheck j=true :=
  runSound cellCheck 688 16 (by decide +kernel)
private theorem leaf704 : ∀ j, 704≤j → j<720 → cellCheck j=true :=
  runSound cellCheck 704 16 (by decide +kernel)
private theorem leaf720 : ∀ j, 720≤j → j<736 → cellCheck j=true :=
  runSound cellCheck 720 16 (by decide +kernel)
private theorem leaf736 : ∀ j, 736≤j → j<752 → cellCheck j=true :=
  runSound cellCheck 736 16 (by decide +kernel)
private theorem leaf752 : ∀ j, 752≤j → j<768 → cellCheck j=true :=
  runSound cellCheck 752 16 (by decide +kernel)
private theorem leaf768 : ∀ j, 768≤j → j<784 → cellCheck j=true :=
  runSound cellCheck 768 16 (by decide +kernel)
private theorem leaf784 : ∀ j, 784≤j → j<800 → cellCheck j=true :=
  runSound cellCheck 784 16 (by decide +kernel)
private theorem leaf800 : ∀ j, 800≤j → j<816 → cellCheck j=true :=
  runSound cellCheck 800 16 (by decide +kernel)
private theorem leaf816 : ∀ j, 816≤j → j<832 → cellCheck j=true :=
  runSound cellCheck 816 16 (by decide +kernel)
private theorem leaf832 : ∀ j, 832≤j → j<848 → cellCheck j=true :=
  runSound cellCheck 832 16 (by decide +kernel)
private theorem leaf848 : ∀ j, 848≤j → j<864 → cellCheck j=true :=
  runSound cellCheck 848 16 (by decide +kernel)
private theorem leaf864 : ∀ j, 864≤j → j<880 → cellCheck j=true :=
  runSound cellCheck 864 16 (by decide +kernel)
private theorem leaf880 : ∀ j, 880≤j → j<896 → cellCheck j=true :=
  runSound cellCheck 880 16 (by decide +kernel)
private theorem leaf896 : ∀ j, 896≤j → j<912 → cellCheck j=true :=
  runSound cellCheck 896 16 (by decide +kernel)
private theorem leaf912 : ∀ j, 912≤j → j<928 → cellCheck j=true :=
  runSound cellCheck 912 16 (by decide +kernel)
private theorem leaf928 : ∀ j, 928≤j → j<944 → cellCheck j=true :=
  runSound cellCheck 928 16 (by decide +kernel)
private theorem leaf944 : ∀ j, 944≤j → j<960 → cellCheck j=true :=
  runSound cellCheck 944 16 (by decide +kernel)
private theorem leaf960 : ∀ j, 960≤j → j<976 → cellCheck j=true :=
  runSound cellCheck 960 16 (by decide +kernel)
private theorem leaf976 : ∀ j, 976≤j → j<992 → cellCheck j=true :=
  runSound cellCheck 976 16 (by decide +kernel)
private theorem leaf992 : ∀ j, 992≤j → j<1008 → cellCheck j=true :=
  runSound cellCheck 992 16 (by decide +kernel)
private theorem leaf1008 : ∀ j, 1008≤j → j<1024 → cellCheck j=true :=
  runSound cellCheck 1008 16 (by decide +kernel)
private theorem leaf1024 : ∀ j, 1024≤j → j<1040 → cellCheck j=true :=
  runSound cellCheck 1024 16 (by decide +kernel)
private theorem leaf1040 : ∀ j, 1040≤j → j<1056 → cellCheck j=true :=
  runSound cellCheck 1040 16 (by decide +kernel)
private theorem leaf1056 : ∀ j, 1056≤j → j<1072 → cellCheck j=true :=
  runSound cellCheck 1056 16 (by decide +kernel)
private theorem leaf1072 : ∀ j, 1072≤j → j<1088 → cellCheck j=true :=
  runSound cellCheck 1072 16 (by decide +kernel)
private theorem leaf1088 : ∀ j, 1088≤j → j<1104 → cellCheck j=true :=
  runSound cellCheck 1088 16 (by decide +kernel)
private theorem leaf1104 : ∀ j, 1104≤j → j<1120 → cellCheck j=true :=
  runSound cellCheck 1104 16 (by decide +kernel)
private theorem leaf1120 : ∀ j, 1120≤j → j<1136 → cellCheck j=true :=
  runSound cellCheck 1120 16 (by decide +kernel)
private theorem leaf1136 : ∀ j, 1136≤j → j<1152 → cellCheck j=true :=
  runSound cellCheck 1136 16 (by decide +kernel)
private theorem leaf1152 : ∀ j, 1152≤j → j<1168 → cellCheck j=true :=
  runSound cellCheck 1152 16 (by decide +kernel)
private theorem leaf1168 : ∀ j, 1168≤j → j<1184 → cellCheck j=true :=
  runSound cellCheck 1168 16 (by decide +kernel)
private theorem leaf1184 : ∀ j, 1184≤j → j<1200 → cellCheck j=true :=
  runSound cellCheck 1184 16 (by decide +kernel)
private theorem leaf1200 : ∀ j, 1200≤j → j<1216 → cellCheck j=true :=
  runSound cellCheck 1200 16 (by decide +kernel)
private theorem leaf1216 : ∀ j, 1216≤j → j<1232 → cellCheck j=true :=
  runSound cellCheck 1216 16 (by decide +kernel)
private theorem leaf1232 : ∀ j, 1232≤j → j<1248 → cellCheck j=true :=
  runSound cellCheck 1232 16 (by decide +kernel)
private theorem leaf1248 : ∀ j, 1248≤j → j<1264 → cellCheck j=true :=
  runSound cellCheck 1248 16 (by decide +kernel)
private theorem leaf1264 : ∀ j, 1264≤j → j<1280 → cellCheck j=true :=
  runSound cellCheck 1264 16 (by decide +kernel)
private theorem leaf1280 : ∀ j, 1280≤j → j<1296 → cellCheck j=true :=
  runSound cellCheck 1280 16 (by decide +kernel)
private theorem leaf1296 : ∀ j, 1296≤j → j<1312 → cellCheck j=true :=
  runSound cellCheck 1296 16 (by decide +kernel)
private theorem leaf1312 : ∀ j, 1312≤j → j<1328 → cellCheck j=true :=
  runSound cellCheck 1312 16 (by decide +kernel)
private theorem leaf1328 : ∀ j, 1328≤j → j<1344 → cellCheck j=true :=
  runSound cellCheck 1328 16 (by decide +kernel)
private theorem leaf1344 : ∀ j, 1344≤j → j<1360 → cellCheck j=true :=
  runSound cellCheck 1344 16 (by decide +kernel)
private theorem leaf1360 : ∀ j, 1360≤j → j<1376 → cellCheck j=true :=
  runSound cellCheck 1360 16 (by decide +kernel)
private theorem leaf1376 : ∀ j, 1376≤j → j<1392 → cellCheck j=true :=
  runSound cellCheck 1376 16 (by decide +kernel)
private theorem leaf1392 : ∀ j, 1392≤j → j<1408 → cellCheck j=true :=
  runSound cellCheck 1392 16 (by decide +kernel)
private theorem leaf1408 : ∀ j, 1408≤j → j<1424 → cellCheck j=true :=
  runSound cellCheck 1408 16 (by decide +kernel)
private theorem leaf1424 : ∀ j, 1424≤j → j<1440 → cellCheck j=true :=
  runSound cellCheck 1424 16 (by decide +kernel)
private theorem leaf1440 : ∀ j, 1440≤j → j<1456 → cellCheck j=true :=
  runSound cellCheck 1440 16 (by decide +kernel)
private theorem leaf1456 : ∀ j, 1456≤j → j<1472 → cellCheck j=true :=
  runSound cellCheck 1456 16 (by decide +kernel)
private theorem leaf1472 : ∀ j, 1472≤j → j<1488 → cellCheck j=true :=
  runSound cellCheck 1472 16 (by decide +kernel)
private theorem leaf1488 : ∀ j, 1488≤j → j<1504 → cellCheck j=true :=
  runSound cellCheck 1488 16 (by decide +kernel)
private theorem leaf1504 : ∀ j, 1504≤j → j<1520 → cellCheck j=true :=
  runSound cellCheck 1504 16 (by decide +kernel)
private theorem leaf1520 : ∀ j, 1520≤j → j<1536 → cellCheck j=true :=
  runSound cellCheck 1520 16 (by decide +kernel)
private theorem leaf1536 : ∀ j, 1536≤j → j<1552 → cellCheck j=true :=
  runSound cellCheck 1536 16 (by decide +kernel)
private theorem leaf1552 : ∀ j, 1552≤j → j<1568 → cellCheck j=true :=
  runSound cellCheck 1552 16 (by decide +kernel)
private theorem leaf1568 : ∀ j, 1568≤j → j<1584 → cellCheck j=true :=
  runSound cellCheck 1568 16 (by decide +kernel)
private theorem leaf1584 : ∀ j, 1584≤j → j<1600 → cellCheck j=true :=
  runSound cellCheck 1584 16 (by decide +kernel)
private theorem leaf1600 : ∀ j, 1600≤j → j<1616 → cellCheck j=true :=
  runSound cellCheck 1600 16 (by decide +kernel)
private theorem leaf1616 : ∀ j, 1616≤j → j<1632 → cellCheck j=true :=
  runSound cellCheck 1616 16 (by decide +kernel)
private theorem leaf1632 : ∀ j, 1632≤j → j<1648 → cellCheck j=true :=
  runSound cellCheck 1632 16 (by decide +kernel)
private theorem leaf1648 : ∀ j, 1648≤j → j<1664 → cellCheck j=true :=
  runSound cellCheck 1648 16 (by decide +kernel)
private theorem leaf1664 : ∀ j, 1664≤j → j<1680 → cellCheck j=true :=
  runSound cellCheck 1664 16 (by decide +kernel)
private theorem leaf1680 : ∀ j, 1680≤j → j<1696 → cellCheck j=true :=
  runSound cellCheck 1680 16 (by decide +kernel)
private theorem leaf1696 : ∀ j, 1696≤j → j<1712 → cellCheck j=true :=
  runSound cellCheck 1696 16 (by decide +kernel)
private theorem leaf1712 : ∀ j, 1712≤j → j<1728 → cellCheck j=true :=
  runSound cellCheck 1712 16 (by decide +kernel)
private theorem leaf1728 : ∀ j, 1728≤j → j<1744 → cellCheck j=true :=
  runSound cellCheck 1728 16 (by decide +kernel)
private theorem leaf1744 : ∀ j, 1744≤j → j<1760 → cellCheck j=true :=
  runSound cellCheck 1744 16 (by decide +kernel)
private theorem leaf1760 : ∀ j, 1760≤j → j<1776 → cellCheck j=true :=
  runSound cellCheck 1760 16 (by decide +kernel)
private theorem leaf1776 : ∀ j, 1776≤j → j<1792 → cellCheck j=true :=
  runSound cellCheck 1776 16 (by decide +kernel)
private theorem leaf1792 : ∀ j, 1792≤j → j<1808 → cellCheck j=true :=
  runSound cellCheck 1792 16 (by decide +kernel)
private theorem leaf1808 : ∀ j, 1808≤j → j<1824 → cellCheck j=true :=
  runSound cellCheck 1808 16 (by decide +kernel)
private theorem leaf1824 : ∀ j, 1824≤j → j<1840 → cellCheck j=true :=
  runSound cellCheck 1824 16 (by decide +kernel)
private theorem leaf1840 : ∀ j, 1840≤j → j<1856 → cellCheck j=true :=
  runSound cellCheck 1840 16 (by decide +kernel)
private theorem leaf1856 : ∀ j, 1856≤j → j<1872 → cellCheck j=true :=
  runSound cellCheck 1856 16 (by decide +kernel)
private theorem leaf1872 : ∀ j, 1872≤j → j<1888 → cellCheck j=true :=
  runSound cellCheck 1872 16 (by decide +kernel)
private theorem leaf1888 : ∀ j, 1888≤j → j<1904 → cellCheck j=true :=
  runSound cellCheck 1888 16 (by decide +kernel)
private theorem leaf1904 : ∀ j, 1904≤j → j<1920 → cellCheck j=true :=
  runSound cellCheck 1904 16 (by decide +kernel)
private theorem leaf1920 : ∀ j, 1920≤j → j<1936 → cellCheck j=true :=
  runSound cellCheck 1920 16 (by decide +kernel)
private theorem leaf1936 : ∀ j, 1936≤j → j<1952 → cellCheck j=true :=
  runSound cellCheck 1936 16 (by decide +kernel)
private theorem leaf1952 : ∀ j, 1952≤j → j<1968 → cellCheck j=true :=
  runSound cellCheck 1952 16 (by decide +kernel)
private theorem leaf1968 : ∀ j, 1968≤j → j<1984 → cellCheck j=true :=
  runSound cellCheck 1968 16 (by decide +kernel)
private theorem leaf1984 : ∀ j, 1984≤j → j<2000 → cellCheck j=true :=
  runSound cellCheck 1984 16 (by decide +kernel)
private theorem leaf2000 : ∀ j, 2000≤j → j<2016 → cellCheck j=true :=
  runSound cellCheck 2000 16 (by decide +kernel)
private theorem leaf2016 : ∀ j, 2016≤j → j<2032 → cellCheck j=true :=
  runSound cellCheck 2016 16 (by decide +kernel)
private theorem leaf2032 : ∀ j, 2032≤j → j<2048 → cellCheck j=true :=
  runSound cellCheck 2032 16 (by decide +kernel)
private theorem seg0_32 : ∀ j, 0≤j → j<32 → cellCheck j=true :=
  joinRuns (i:=0) (a:=16) (b:=16) leaf0 leaf16
private theorem seg32_64 : ∀ j, 32≤j → j<64 → cellCheck j=true :=
  joinRuns (i:=32) (a:=16) (b:=16) leaf32 leaf48
private theorem seg64_96 : ∀ j, 64≤j → j<96 → cellCheck j=true :=
  joinRuns (i:=64) (a:=16) (b:=16) leaf64 leaf80
private theorem seg96_128 : ∀ j, 96≤j → j<128 → cellCheck j=true :=
  joinRuns (i:=96) (a:=16) (b:=16) leaf96 leaf112
private theorem seg128_160 : ∀ j, 128≤j → j<160 → cellCheck j=true :=
  joinRuns (i:=128) (a:=16) (b:=16) leaf128 leaf144
private theorem seg160_192 : ∀ j, 160≤j → j<192 → cellCheck j=true :=
  joinRuns (i:=160) (a:=16) (b:=16) leaf160 leaf176
private theorem seg192_224 : ∀ j, 192≤j → j<224 → cellCheck j=true :=
  joinRuns (i:=192) (a:=16) (b:=16) leaf192 leaf208
private theorem seg224_256 : ∀ j, 224≤j → j<256 → cellCheck j=true :=
  joinRuns (i:=224) (a:=16) (b:=16) leaf224 leaf240
private theorem seg256_288 : ∀ j, 256≤j → j<288 → cellCheck j=true :=
  joinRuns (i:=256) (a:=16) (b:=16) leaf256 leaf272
private theorem seg288_320 : ∀ j, 288≤j → j<320 → cellCheck j=true :=
  joinRuns (i:=288) (a:=16) (b:=16) leaf288 leaf304
private theorem seg320_352 : ∀ j, 320≤j → j<352 → cellCheck j=true :=
  joinRuns (i:=320) (a:=16) (b:=16) leaf320 leaf336
private theorem seg352_384 : ∀ j, 352≤j → j<384 → cellCheck j=true :=
  joinRuns (i:=352) (a:=16) (b:=16) leaf352 leaf368
private theorem seg384_416 : ∀ j, 384≤j → j<416 → cellCheck j=true :=
  joinRuns (i:=384) (a:=16) (b:=16) leaf384 leaf400
private theorem seg416_448 : ∀ j, 416≤j → j<448 → cellCheck j=true :=
  joinRuns (i:=416) (a:=16) (b:=16) leaf416 leaf432
private theorem seg448_480 : ∀ j, 448≤j → j<480 → cellCheck j=true :=
  joinRuns (i:=448) (a:=16) (b:=16) leaf448 leaf464
private theorem seg480_512 : ∀ j, 480≤j → j<512 → cellCheck j=true :=
  joinRuns (i:=480) (a:=16) (b:=16) leaf480 leaf496
private theorem seg512_544 : ∀ j, 512≤j → j<544 → cellCheck j=true :=
  joinRuns (i:=512) (a:=16) (b:=16) leaf512 leaf528
private theorem seg544_576 : ∀ j, 544≤j → j<576 → cellCheck j=true :=
  joinRuns (i:=544) (a:=16) (b:=16) leaf544 leaf560
private theorem seg576_608 : ∀ j, 576≤j → j<608 → cellCheck j=true :=
  joinRuns (i:=576) (a:=16) (b:=16) leaf576 leaf592
private theorem seg608_640 : ∀ j, 608≤j → j<640 → cellCheck j=true :=
  joinRuns (i:=608) (a:=16) (b:=16) leaf608 leaf624
private theorem seg640_672 : ∀ j, 640≤j → j<672 → cellCheck j=true :=
  joinRuns (i:=640) (a:=16) (b:=16) leaf640 leaf656
private theorem seg672_704 : ∀ j, 672≤j → j<704 → cellCheck j=true :=
  joinRuns (i:=672) (a:=16) (b:=16) leaf672 leaf688
private theorem seg704_736 : ∀ j, 704≤j → j<736 → cellCheck j=true :=
  joinRuns (i:=704) (a:=16) (b:=16) leaf704 leaf720
private theorem seg736_768 : ∀ j, 736≤j → j<768 → cellCheck j=true :=
  joinRuns (i:=736) (a:=16) (b:=16) leaf736 leaf752
private theorem seg768_800 : ∀ j, 768≤j → j<800 → cellCheck j=true :=
  joinRuns (i:=768) (a:=16) (b:=16) leaf768 leaf784
private theorem seg800_832 : ∀ j, 800≤j → j<832 → cellCheck j=true :=
  joinRuns (i:=800) (a:=16) (b:=16) leaf800 leaf816
private theorem seg832_864 : ∀ j, 832≤j → j<864 → cellCheck j=true :=
  joinRuns (i:=832) (a:=16) (b:=16) leaf832 leaf848
private theorem seg864_896 : ∀ j, 864≤j → j<896 → cellCheck j=true :=
  joinRuns (i:=864) (a:=16) (b:=16) leaf864 leaf880
private theorem seg896_928 : ∀ j, 896≤j → j<928 → cellCheck j=true :=
  joinRuns (i:=896) (a:=16) (b:=16) leaf896 leaf912
private theorem seg928_960 : ∀ j, 928≤j → j<960 → cellCheck j=true :=
  joinRuns (i:=928) (a:=16) (b:=16) leaf928 leaf944
private theorem seg960_992 : ∀ j, 960≤j → j<992 → cellCheck j=true :=
  joinRuns (i:=960) (a:=16) (b:=16) leaf960 leaf976
private theorem seg992_1024 : ∀ j, 992≤j → j<1024 → cellCheck j=true :=
  joinRuns (i:=992) (a:=16) (b:=16) leaf992 leaf1008
private theorem seg1024_1056 : ∀ j, 1024≤j → j<1056 → cellCheck j=true :=
  joinRuns (i:=1024) (a:=16) (b:=16) leaf1024 leaf1040
private theorem seg1056_1088 : ∀ j, 1056≤j → j<1088 → cellCheck j=true :=
  joinRuns (i:=1056) (a:=16) (b:=16) leaf1056 leaf1072
private theorem seg1088_1120 : ∀ j, 1088≤j → j<1120 → cellCheck j=true :=
  joinRuns (i:=1088) (a:=16) (b:=16) leaf1088 leaf1104
private theorem seg1120_1152 : ∀ j, 1120≤j → j<1152 → cellCheck j=true :=
  joinRuns (i:=1120) (a:=16) (b:=16) leaf1120 leaf1136
private theorem seg1152_1184 : ∀ j, 1152≤j → j<1184 → cellCheck j=true :=
  joinRuns (i:=1152) (a:=16) (b:=16) leaf1152 leaf1168
private theorem seg1184_1216 : ∀ j, 1184≤j → j<1216 → cellCheck j=true :=
  joinRuns (i:=1184) (a:=16) (b:=16) leaf1184 leaf1200
private theorem seg1216_1248 : ∀ j, 1216≤j → j<1248 → cellCheck j=true :=
  joinRuns (i:=1216) (a:=16) (b:=16) leaf1216 leaf1232
private theorem seg1248_1280 : ∀ j, 1248≤j → j<1280 → cellCheck j=true :=
  joinRuns (i:=1248) (a:=16) (b:=16) leaf1248 leaf1264
private theorem seg1280_1312 : ∀ j, 1280≤j → j<1312 → cellCheck j=true :=
  joinRuns (i:=1280) (a:=16) (b:=16) leaf1280 leaf1296
private theorem seg1312_1344 : ∀ j, 1312≤j → j<1344 → cellCheck j=true :=
  joinRuns (i:=1312) (a:=16) (b:=16) leaf1312 leaf1328
private theorem seg1344_1376 : ∀ j, 1344≤j → j<1376 → cellCheck j=true :=
  joinRuns (i:=1344) (a:=16) (b:=16) leaf1344 leaf1360
private theorem seg1376_1408 : ∀ j, 1376≤j → j<1408 → cellCheck j=true :=
  joinRuns (i:=1376) (a:=16) (b:=16) leaf1376 leaf1392
private theorem seg1408_1440 : ∀ j, 1408≤j → j<1440 → cellCheck j=true :=
  joinRuns (i:=1408) (a:=16) (b:=16) leaf1408 leaf1424
private theorem seg1440_1472 : ∀ j, 1440≤j → j<1472 → cellCheck j=true :=
  joinRuns (i:=1440) (a:=16) (b:=16) leaf1440 leaf1456
private theorem seg1472_1504 : ∀ j, 1472≤j → j<1504 → cellCheck j=true :=
  joinRuns (i:=1472) (a:=16) (b:=16) leaf1472 leaf1488
private theorem seg1504_1536 : ∀ j, 1504≤j → j<1536 → cellCheck j=true :=
  joinRuns (i:=1504) (a:=16) (b:=16) leaf1504 leaf1520
private theorem seg1536_1568 : ∀ j, 1536≤j → j<1568 → cellCheck j=true :=
  joinRuns (i:=1536) (a:=16) (b:=16) leaf1536 leaf1552
private theorem seg1568_1600 : ∀ j, 1568≤j → j<1600 → cellCheck j=true :=
  joinRuns (i:=1568) (a:=16) (b:=16) leaf1568 leaf1584
private theorem seg1600_1632 : ∀ j, 1600≤j → j<1632 → cellCheck j=true :=
  joinRuns (i:=1600) (a:=16) (b:=16) leaf1600 leaf1616
private theorem seg1632_1664 : ∀ j, 1632≤j → j<1664 → cellCheck j=true :=
  joinRuns (i:=1632) (a:=16) (b:=16) leaf1632 leaf1648
private theorem seg1664_1696 : ∀ j, 1664≤j → j<1696 → cellCheck j=true :=
  joinRuns (i:=1664) (a:=16) (b:=16) leaf1664 leaf1680
private theorem seg1696_1728 : ∀ j, 1696≤j → j<1728 → cellCheck j=true :=
  joinRuns (i:=1696) (a:=16) (b:=16) leaf1696 leaf1712
private theorem seg1728_1760 : ∀ j, 1728≤j → j<1760 → cellCheck j=true :=
  joinRuns (i:=1728) (a:=16) (b:=16) leaf1728 leaf1744
private theorem seg1760_1792 : ∀ j, 1760≤j → j<1792 → cellCheck j=true :=
  joinRuns (i:=1760) (a:=16) (b:=16) leaf1760 leaf1776
private theorem seg1792_1824 : ∀ j, 1792≤j → j<1824 → cellCheck j=true :=
  joinRuns (i:=1792) (a:=16) (b:=16) leaf1792 leaf1808
private theorem seg1824_1856 : ∀ j, 1824≤j → j<1856 → cellCheck j=true :=
  joinRuns (i:=1824) (a:=16) (b:=16) leaf1824 leaf1840
private theorem seg1856_1888 : ∀ j, 1856≤j → j<1888 → cellCheck j=true :=
  joinRuns (i:=1856) (a:=16) (b:=16) leaf1856 leaf1872
private theorem seg1888_1920 : ∀ j, 1888≤j → j<1920 → cellCheck j=true :=
  joinRuns (i:=1888) (a:=16) (b:=16) leaf1888 leaf1904
private theorem seg1920_1952 : ∀ j, 1920≤j → j<1952 → cellCheck j=true :=
  joinRuns (i:=1920) (a:=16) (b:=16) leaf1920 leaf1936
private theorem seg1952_1984 : ∀ j, 1952≤j → j<1984 → cellCheck j=true :=
  joinRuns (i:=1952) (a:=16) (b:=16) leaf1952 leaf1968
private theorem seg1984_2016 : ∀ j, 1984≤j → j<2016 → cellCheck j=true :=
  joinRuns (i:=1984) (a:=16) (b:=16) leaf1984 leaf2000
private theorem seg2016_2048 : ∀ j, 2016≤j → j<2048 → cellCheck j=true :=
  joinRuns (i:=2016) (a:=16) (b:=16) leaf2016 leaf2032
private theorem seg0_64 : ∀ j, 0≤j → j<64 → cellCheck j=true :=
  joinRuns (i:=0) (a:=32) (b:=32) seg0_32 seg32_64
private theorem seg64_128 : ∀ j, 64≤j → j<128 → cellCheck j=true :=
  joinRuns (i:=64) (a:=32) (b:=32) seg64_96 seg96_128
private theorem seg128_192 : ∀ j, 128≤j → j<192 → cellCheck j=true :=
  joinRuns (i:=128) (a:=32) (b:=32) seg128_160 seg160_192
private theorem seg192_256 : ∀ j, 192≤j → j<256 → cellCheck j=true :=
  joinRuns (i:=192) (a:=32) (b:=32) seg192_224 seg224_256
private theorem seg256_320 : ∀ j, 256≤j → j<320 → cellCheck j=true :=
  joinRuns (i:=256) (a:=32) (b:=32) seg256_288 seg288_320
private theorem seg320_384 : ∀ j, 320≤j → j<384 → cellCheck j=true :=
  joinRuns (i:=320) (a:=32) (b:=32) seg320_352 seg352_384
private theorem seg384_448 : ∀ j, 384≤j → j<448 → cellCheck j=true :=
  joinRuns (i:=384) (a:=32) (b:=32) seg384_416 seg416_448
private theorem seg448_512 : ∀ j, 448≤j → j<512 → cellCheck j=true :=
  joinRuns (i:=448) (a:=32) (b:=32) seg448_480 seg480_512
private theorem seg512_576 : ∀ j, 512≤j → j<576 → cellCheck j=true :=
  joinRuns (i:=512) (a:=32) (b:=32) seg512_544 seg544_576
private theorem seg576_640 : ∀ j, 576≤j → j<640 → cellCheck j=true :=
  joinRuns (i:=576) (a:=32) (b:=32) seg576_608 seg608_640
private theorem seg640_704 : ∀ j, 640≤j → j<704 → cellCheck j=true :=
  joinRuns (i:=640) (a:=32) (b:=32) seg640_672 seg672_704
private theorem seg704_768 : ∀ j, 704≤j → j<768 → cellCheck j=true :=
  joinRuns (i:=704) (a:=32) (b:=32) seg704_736 seg736_768
private theorem seg768_832 : ∀ j, 768≤j → j<832 → cellCheck j=true :=
  joinRuns (i:=768) (a:=32) (b:=32) seg768_800 seg800_832
private theorem seg832_896 : ∀ j, 832≤j → j<896 → cellCheck j=true :=
  joinRuns (i:=832) (a:=32) (b:=32) seg832_864 seg864_896
private theorem seg896_960 : ∀ j, 896≤j → j<960 → cellCheck j=true :=
  joinRuns (i:=896) (a:=32) (b:=32) seg896_928 seg928_960
private theorem seg960_1024 : ∀ j, 960≤j → j<1024 → cellCheck j=true :=
  joinRuns (i:=960) (a:=32) (b:=32) seg960_992 seg992_1024
private theorem seg1024_1088 : ∀ j, 1024≤j → j<1088 → cellCheck j=true :=
  joinRuns (i:=1024) (a:=32) (b:=32) seg1024_1056 seg1056_1088
private theorem seg1088_1152 : ∀ j, 1088≤j → j<1152 → cellCheck j=true :=
  joinRuns (i:=1088) (a:=32) (b:=32) seg1088_1120 seg1120_1152
private theorem seg1152_1216 : ∀ j, 1152≤j → j<1216 → cellCheck j=true :=
  joinRuns (i:=1152) (a:=32) (b:=32) seg1152_1184 seg1184_1216
private theorem seg1216_1280 : ∀ j, 1216≤j → j<1280 → cellCheck j=true :=
  joinRuns (i:=1216) (a:=32) (b:=32) seg1216_1248 seg1248_1280
private theorem seg1280_1344 : ∀ j, 1280≤j → j<1344 → cellCheck j=true :=
  joinRuns (i:=1280) (a:=32) (b:=32) seg1280_1312 seg1312_1344
private theorem seg1344_1408 : ∀ j, 1344≤j → j<1408 → cellCheck j=true :=
  joinRuns (i:=1344) (a:=32) (b:=32) seg1344_1376 seg1376_1408
private theorem seg1408_1472 : ∀ j, 1408≤j → j<1472 → cellCheck j=true :=
  joinRuns (i:=1408) (a:=32) (b:=32) seg1408_1440 seg1440_1472
private theorem seg1472_1536 : ∀ j, 1472≤j → j<1536 → cellCheck j=true :=
  joinRuns (i:=1472) (a:=32) (b:=32) seg1472_1504 seg1504_1536
private theorem seg1536_1600 : ∀ j, 1536≤j → j<1600 → cellCheck j=true :=
  joinRuns (i:=1536) (a:=32) (b:=32) seg1536_1568 seg1568_1600
private theorem seg1600_1664 : ∀ j, 1600≤j → j<1664 → cellCheck j=true :=
  joinRuns (i:=1600) (a:=32) (b:=32) seg1600_1632 seg1632_1664
private theorem seg1664_1728 : ∀ j, 1664≤j → j<1728 → cellCheck j=true :=
  joinRuns (i:=1664) (a:=32) (b:=32) seg1664_1696 seg1696_1728
private theorem seg1728_1792 : ∀ j, 1728≤j → j<1792 → cellCheck j=true :=
  joinRuns (i:=1728) (a:=32) (b:=32) seg1728_1760 seg1760_1792
private theorem seg1792_1856 : ∀ j, 1792≤j → j<1856 → cellCheck j=true :=
  joinRuns (i:=1792) (a:=32) (b:=32) seg1792_1824 seg1824_1856
private theorem seg1856_1920 : ∀ j, 1856≤j → j<1920 → cellCheck j=true :=
  joinRuns (i:=1856) (a:=32) (b:=32) seg1856_1888 seg1888_1920
private theorem seg1920_1984 : ∀ j, 1920≤j → j<1984 → cellCheck j=true :=
  joinRuns (i:=1920) (a:=32) (b:=32) seg1920_1952 seg1952_1984
private theorem seg1984_2048 : ∀ j, 1984≤j → j<2048 → cellCheck j=true :=
  joinRuns (i:=1984) (a:=32) (b:=32) seg1984_2016 seg2016_2048
private theorem seg0_128 : ∀ j, 0≤j → j<128 → cellCheck j=true :=
  joinRuns (i:=0) (a:=64) (b:=64) seg0_64 seg64_128
private theorem seg128_256 : ∀ j, 128≤j → j<256 → cellCheck j=true :=
  joinRuns (i:=128) (a:=64) (b:=64) seg128_192 seg192_256
private theorem seg256_384 : ∀ j, 256≤j → j<384 → cellCheck j=true :=
  joinRuns (i:=256) (a:=64) (b:=64) seg256_320 seg320_384
private theorem seg384_512 : ∀ j, 384≤j → j<512 → cellCheck j=true :=
  joinRuns (i:=384) (a:=64) (b:=64) seg384_448 seg448_512
private theorem seg512_640 : ∀ j, 512≤j → j<640 → cellCheck j=true :=
  joinRuns (i:=512) (a:=64) (b:=64) seg512_576 seg576_640
private theorem seg640_768 : ∀ j, 640≤j → j<768 → cellCheck j=true :=
  joinRuns (i:=640) (a:=64) (b:=64) seg640_704 seg704_768
private theorem seg768_896 : ∀ j, 768≤j → j<896 → cellCheck j=true :=
  joinRuns (i:=768) (a:=64) (b:=64) seg768_832 seg832_896
private theorem seg896_1024 : ∀ j, 896≤j → j<1024 → cellCheck j=true :=
  joinRuns (i:=896) (a:=64) (b:=64) seg896_960 seg960_1024
private theorem seg1024_1152 : ∀ j, 1024≤j → j<1152 → cellCheck j=true :=
  joinRuns (i:=1024) (a:=64) (b:=64) seg1024_1088 seg1088_1152
private theorem seg1152_1280 : ∀ j, 1152≤j → j<1280 → cellCheck j=true :=
  joinRuns (i:=1152) (a:=64) (b:=64) seg1152_1216 seg1216_1280
private theorem seg1280_1408 : ∀ j, 1280≤j → j<1408 → cellCheck j=true :=
  joinRuns (i:=1280) (a:=64) (b:=64) seg1280_1344 seg1344_1408
private theorem seg1408_1536 : ∀ j, 1408≤j → j<1536 → cellCheck j=true :=
  joinRuns (i:=1408) (a:=64) (b:=64) seg1408_1472 seg1472_1536
private theorem seg1536_1664 : ∀ j, 1536≤j → j<1664 → cellCheck j=true :=
  joinRuns (i:=1536) (a:=64) (b:=64) seg1536_1600 seg1600_1664
private theorem seg1664_1792 : ∀ j, 1664≤j → j<1792 → cellCheck j=true :=
  joinRuns (i:=1664) (a:=64) (b:=64) seg1664_1728 seg1728_1792
private theorem seg1792_1920 : ∀ j, 1792≤j → j<1920 → cellCheck j=true :=
  joinRuns (i:=1792) (a:=64) (b:=64) seg1792_1856 seg1856_1920
private theorem seg1920_2048 : ∀ j, 1920≤j → j<2048 → cellCheck j=true :=
  joinRuns (i:=1920) (a:=64) (b:=64) seg1920_1984 seg1984_2048
private theorem seg0_256 : ∀ j, 0≤j → j<256 → cellCheck j=true :=
  joinRuns (i:=0) (a:=128) (b:=128) seg0_128 seg128_256
private theorem seg256_512 : ∀ j, 256≤j → j<512 → cellCheck j=true :=
  joinRuns (i:=256) (a:=128) (b:=128) seg256_384 seg384_512
private theorem seg512_768 : ∀ j, 512≤j → j<768 → cellCheck j=true :=
  joinRuns (i:=512) (a:=128) (b:=128) seg512_640 seg640_768
private theorem seg768_1024 : ∀ j, 768≤j → j<1024 → cellCheck j=true :=
  joinRuns (i:=768) (a:=128) (b:=128) seg768_896 seg896_1024
private theorem seg1024_1280 : ∀ j, 1024≤j → j<1280 → cellCheck j=true :=
  joinRuns (i:=1024) (a:=128) (b:=128) seg1024_1152 seg1152_1280
private theorem seg1280_1536 : ∀ j, 1280≤j → j<1536 → cellCheck j=true :=
  joinRuns (i:=1280) (a:=128) (b:=128) seg1280_1408 seg1408_1536
private theorem seg1536_1792 : ∀ j, 1536≤j → j<1792 → cellCheck j=true :=
  joinRuns (i:=1536) (a:=128) (b:=128) seg1536_1664 seg1664_1792
private theorem seg1792_2048 : ∀ j, 1792≤j → j<2048 → cellCheck j=true :=
  joinRuns (i:=1792) (a:=128) (b:=128) seg1792_1920 seg1920_2048
private theorem seg0_512 : ∀ j, 0≤j → j<512 → cellCheck j=true :=
  joinRuns (i:=0) (a:=256) (b:=256) seg0_256 seg256_512
private theorem seg512_1024 : ∀ j, 512≤j → j<1024 → cellCheck j=true :=
  joinRuns (i:=512) (a:=256) (b:=256) seg512_768 seg768_1024
private theorem seg1024_1536 : ∀ j, 1024≤j → j<1536 → cellCheck j=true :=
  joinRuns (i:=1024) (a:=256) (b:=256) seg1024_1280 seg1280_1536
private theorem seg1536_2048 : ∀ j, 1536≤j → j<2048 → cellCheck j=true :=
  joinRuns (i:=1536) (a:=256) (b:=256) seg1536_1792 seg1792_2048
private theorem seg0_1024 : ∀ j, 0≤j → j<1024 → cellCheck j=true :=
  joinRuns (i:=0) (a:=512) (b:=512) seg0_512 seg512_1024
private theorem seg1024_2048 : ∀ j, 1024≤j → j<2048 → cellCheck j=true :=
  joinRuns (i:=1024) (a:=512) (b:=512) seg1024_1536 seg1536_2048
private theorem seg0_2048 : ∀ j, 0≤j → j<2048 → cellCheck j=true :=
  joinRuns (i:=0) (a:=1024) (b:=1024) seg0_1024 seg1024_2048
theorem cellStripe0 : ∀ j, 0≤j → j<2048 → cellCheck j=true := seg0_2048
end SplineGap.Dual.Witness
