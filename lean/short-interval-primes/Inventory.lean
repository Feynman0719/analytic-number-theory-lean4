import TargetDraft
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let modules : Array String := #["CriticalMoment", "ExpSumWindow", "ExponentialDifference", "FirstDerivative", "GrowthDensity", "HighMass", "HighZeros", "HigherDerivative", "LogPhase", "PhasePrefixes", "RegionInverse", "RegionNumerics", "SecondDerivative", "SquareInterpolation", "StripBranches", "TargetDraft", "ThirdDerivative", "TrackARegion", "UniformGrowthDensity", "VkBlock", "VkBoxAvg", "VkBoxMeasure", "VkCore", "VkGrowth", "VkGrowthPow", "VkLandau", "VkMid", "VkPointwise", "VkPowRegion", "VkRegion", "VkRegionGrowth", "VkScale", "VkShift", "VkSpacing", "VkTaylor", "VkWindow", "VkWindows", "VmvtBaseCase", "VmvtDefs", "VmvtFourier", "VmvtHolder", "VmvtHolderTwo", "VmvtLinnik", "VmvtMeanValue", "VmvtPrimeCount", "VmvtPrimeEff", "VmvtShifted", "VmvtStep", "VmvtStepFull", "VmvtSummit", "VmvtSummit2", "VmvtTransversal", "VmvtTransversal2", "VmvtTransversal3", "WeylBlocks", "WeylCritical", "WeylDensity", "WeylWindow", "ZeroEnvelope", "ZetaTruncation"]
  for (n, info) in env.constants.toList do
    if n.isInternalDetail then continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx]!
    if !modules.contains m.toString then continue
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | _ => "other"
    IO.println s!"{m} {kind} {n}"
