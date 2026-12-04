import PackedWindow
import WitnessData
set_option maxRecDepth 16384
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 150000
open Finset
namespace SplineGap.Dual.Witness
def valXr := chunkValue XRealBlocks (2^87) 9 0
def valXi := chunkValue XImagBlocks (2^87) 9 0
def valHr := chunkValue HRealBlocks (2^87) 10 0
def valHi := chunkValue HImagBlocks (2^87) 10 0
def valAC := chunkValue ChirpACBlocks (2^199) 11 0
def valBE := chunkValue ChirpBEBlocks (2^199) 11 0
def valBoth := chunkValue ChirpBothBlocks (2^199) 11 0
theorem exactAC : valXr*valHr=valAC := by decide +kernel
theorem exactBE : valXi*valHi=valBE := by decide +kernel
theorem exactBoth : (valXr+valXi)*(valHr+valHi)=valBoth := by decide +kernel
end SplineGap.Dual.Witness
