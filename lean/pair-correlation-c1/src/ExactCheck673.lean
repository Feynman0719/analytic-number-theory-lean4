module
public import PCRoundData

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
open W10RGridReflection
namespace PC22
theorem ck673 : checkThrough (fun i => roundCheck (673+i)) 7 = true := by decide +kernel
end PC22
