#!/bin/sh
set -eu
cd "$(dirname "$0")"
for mod in ZeroCount PrimeNumberTheoremAnd/Rectangle PrimeNumberTheoremAnd/Mathlib/Analysis/Meromorphic/DivisorSupport PrimeNumberTheoremAnd/ResidueCalcOnRectangles PrimeNumberTheoremAnd/RectangleArgumentPrinciple
do
 sh env.sh lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
