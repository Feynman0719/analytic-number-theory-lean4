import ThreeInteger
noncomputable section
namespace CMQR.Three
abbrev k := ThreeInteger.k
abbrev L := ThreeInteger.L
theorem lower : (L:ℝ) ≤ C k := ThreeInteger.lower
theorem numerical : D (k:ℝ) < 887671352/1000000000 := ThreeInteger.numerical
end CMQR.Three
