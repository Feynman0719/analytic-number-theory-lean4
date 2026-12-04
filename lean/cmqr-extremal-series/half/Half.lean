import HalfInteger
noncomputable section
namespace CMQR.Half
abbrev k := HalfInteger.k
abbrev L := HalfInteger.L
theorem lower : (L:ℝ) ≤ C k := HalfInteger.lower
theorem numerical : D (k:ℝ) < 664360599/1000000000 := HalfInteger.numerical
end CMQR.Half
