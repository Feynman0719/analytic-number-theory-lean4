import CellStripe0
import CellStripe2048
import CellStripe4096
import CellStripe6144
import CellStripe8192
import CellStripe10240
import CellStripe12288
import CellStripe14336
import CellStripe16384
import CellStripe18432
import CellStripe20480
import CellStripe22528
import CellStripe24576
import CellStripe26624
import CellStripe28672
import CellStripe30720
namespace SplineGap.Dual.Witness
private theorem seg0_4096 : ∀ j, 0≤j → j<4096 → cellCheck j=true :=
  joinRuns (i:=0) (a:=2048) (b:=2048) cellStripe0 cellStripe2048
private theorem seg4096_8192 : ∀ j, 4096≤j → j<8192 → cellCheck j=true :=
  joinRuns (i:=4096) (a:=2048) (b:=2048) cellStripe4096 cellStripe6144
private theorem seg8192_12288 : ∀ j, 8192≤j → j<12288 → cellCheck j=true :=
  joinRuns (i:=8192) (a:=2048) (b:=2048) cellStripe8192 cellStripe10240
private theorem seg12288_16384 : ∀ j, 12288≤j → j<16384 → cellCheck j=true :=
  joinRuns (i:=12288) (a:=2048) (b:=2048) cellStripe12288 cellStripe14336
private theorem seg16384_20480 : ∀ j, 16384≤j → j<20480 → cellCheck j=true :=
  joinRuns (i:=16384) (a:=2048) (b:=2048) cellStripe16384 cellStripe18432
private theorem seg20480_24576 : ∀ j, 20480≤j → j<24576 → cellCheck j=true :=
  joinRuns (i:=20480) (a:=2048) (b:=2048) cellStripe20480 cellStripe22528
private theorem seg24576_28672 : ∀ j, 24576≤j → j<28672 → cellCheck j=true :=
  joinRuns (i:=24576) (a:=2048) (b:=2048) cellStripe24576 cellStripe26624
private theorem seg28672_32768 : ∀ j, 28672≤j → j<32768 → cellCheck j=true :=
  joinRuns (i:=28672) (a:=2048) (b:=2048) cellStripe28672 cellStripe30720
private theorem seg0_8192 : ∀ j, 0≤j → j<8192 → cellCheck j=true :=
  joinRuns (i:=0) (a:=4096) (b:=4096) seg0_4096 seg4096_8192
private theorem seg8192_16384 : ∀ j, 8192≤j → j<16384 → cellCheck j=true :=
  joinRuns (i:=8192) (a:=4096) (b:=4096) seg8192_12288 seg12288_16384
private theorem seg16384_24576 : ∀ j, 16384≤j → j<24576 → cellCheck j=true :=
  joinRuns (i:=16384) (a:=4096) (b:=4096) seg16384_20480 seg20480_24576
private theorem seg24576_32768 : ∀ j, 24576≤j → j<32768 → cellCheck j=true :=
  joinRuns (i:=24576) (a:=4096) (b:=4096) seg24576_28672 seg28672_32768
private theorem seg0_16384 : ∀ j, 0≤j → j<16384 → cellCheck j=true :=
  joinRuns (i:=0) (a:=8192) (b:=8192) seg0_8192 seg8192_16384
private theorem seg16384_32768 : ∀ j, 16384≤j → j<32768 → cellCheck j=true :=
  joinRuns (i:=16384) (a:=8192) (b:=8192) seg16384_24576 seg24576_32768
private theorem seg0_32768 : ∀ j, 0≤j → j<32768 → cellCheck j=true :=
  joinRuns (i:=0) (a:=16384) (b:=16384) seg0_16384 seg16384_32768
theorem allCellChecks (i : ℕ) (h : i<32768) : cellCheck i=true :=
  seg0_32768 i (Nat.zero_le _) h
end SplineGap.Dual.Witness
