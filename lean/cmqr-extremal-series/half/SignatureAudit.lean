import Extremum
import Cayley
import Laplace
import Spectrum
import Score
import Taylor
import Polys
import Certificate
import Instance
import DualGeometry
import Stair
import DualPolynomial
import Chart
import IntegerArea
import HalfInteger
import ThreeInteger
import Half
import Three
import Arithmetic
import Progressions
import Functional
import Amplitude
import Assembly
import ClosedTail
import Interpolation
import PackedChart
import ShapeBounds
import StairData
import StairTransformCheck
import PackedShape
import PackedCells0
import PackedCells1
import PackedCells2
import PackedCells3
import PackedCells4
import PackedCells5
import PackedCells6
import PackedCover
import TwoSided
#print axioms CMQR.weakDualScore
#print axioms CMQR.weakDual
#print axioms CMQR.cayleyParseval
#print axioms CMQR.integrableMoment
#print axioms CMQR.laplaceMoment
#print axioms CMQR.rescale
#print axioms CMQR.inverseSpectrum
#print axioms CMQR.continuousProfile
#print axioms CMQR.forwardSpectrum
#print axioms CMQR.modelIntegrable
#print axioms CMQR.modelTotal
#print axioms CMQR.witnessScore
#print axioms CMQR.truncLower
#print axioms CMQR.truncUpper
#print axioms CMQR.evReal
#print axioms CMQR.evComplexReal
#print axioms CMQR.asPoly
#print axioms CMQR.asPower
#print axioms CMQR.evAdd
#print axioms CMQR.evScale
#print axioms CMQR.evMul
#print axioms CMQR.evComp
#print axioms CMQR.expSpecAux
#print axioms CMQR.costBound
#print axioms CMQR.scoresBounded
#print axioms CMQR.fromCertificate
#print axioms CMQR.chordBound
#print axioms CMQR.cutInt
#print axioms CMQR.dirNe
#print axioms CMQR.cutTransform
#print axioms CMQR.stairInt
#print axioms CMQR.stairBox
#print axioms CMQR.stairTransform
#print axioms CMQR.abValue
#print axioms CMQR.normPolyValue
#print axioms CMQR.gridMajorant
#print axioms CMQR.linZSpec
#print axioms CMQR.chartSpec
#print axioms CMQR.positiveCoeffs
#print axioms CMQR.chartSound
#print axioms CMQR.halfZSpec
#print axioms CMQR.areaScaled
#print axioms CMQR.zSplit
#print axioms CMQR.zCertSound
#print axioms CMQR.HalfInteger.expand
#print axioms CMQR.HalfInteger.majorCheck
#print axioms CMQR.HalfInteger.areaCheck
#print axioms CMQR.HalfInteger.matchArea
#print axioms CMQR.HalfInteger.lower
#print axioms CMQR.HalfInteger.numerical
#print axioms CMQR.ThreeInteger.expand
#print axioms CMQR.ThreeInteger.majorCheck
#print axioms CMQR.ThreeInteger.areaCheck
#print axioms CMQR.ThreeInteger.matchArea
#print axioms CMQR.ThreeInteger.lower
#print axioms CMQR.ThreeInteger.numerical
#print axioms CMQR.Half.lower
#print axioms CMQR.Half.numerical
#print axioms CMQR.Three.lower
#print axioms CMQR.Three.numerical
#print axioms CMQR.cubicNonresidue
#print axioms CMQR.leastPrimeBound
#print axioms CMQR.negativeIntegrable
#print axioms CMQR.gainIntegrableIff
#print axioms CMQR.gainSplit
#print axioms CMQR.radiusBox
#print axioms CMQR.errorsSound
#print axioms CMQR.radialPolar
#print axioms CMQR.stairNormOfData
#print axioms CMQR.twoSidedOfStair
#print axioms CMQR.normEvBound
#print axioms CMQR.stairTail
#print axioms CMQR.scalarInterpolation
#print axioms CMQR.packAt
#print axioms CMQR.sumAdd
#print axioms CMQR.sumScale
#print axioms CMQR.packZero
#print axioms CMQR.packedPositive
#print axioms CMQR.chartPointSound
#print axioms CMQR.productBound
#print axioms CMQR.shapeMass
#print axioms CMQR.gapMass
#print axioms CMQR.packEquality
#print axioms CMQR.Staircase.abCheck
#print axioms CMQR.Staircase.gapIdentity
#print axioms CMQR.Staircase.point0
#print axioms CMQR.Staircase.point1
#print axioms CMQR.Staircase.point2
#print axioms CMQR.Staircase.point3
#print axioms CMQR.Staircase.point4
#print axioms CMQR.Staircase.point5
#print axioms CMQR.Staircase.point6
#print axioms CMQR.Staircase.point7
#print axioms CMQR.Staircase.point8
#print axioms CMQR.Staircase.point9
#print axioms CMQR.Staircase.point10
#print axioms CMQR.Staircase.point11
#print axioms CMQR.Staircase.point12
#print axioms CMQR.Staircase.point13
#print axioms CMQR.Staircase.point14
#print axioms CMQR.Staircase.point15
#print axioms CMQR.Staircase.point16
#print axioms CMQR.Staircase.point17
#print axioms CMQR.Staircase.point18
#print axioms CMQR.Staircase.point19
#print axioms CMQR.Staircase.point20
#print axioms CMQR.Staircase.point21
#print axioms CMQR.Staircase.point22
#print axioms CMQR.Staircase.point23
#print axioms CMQR.Staircase.point24
#print axioms CMQR.Staircase.point25
#print axioms CMQR.Staircase.point26
#print axioms CMQR.Staircase.point27
#print axioms CMQR.Staircase.point28
#print axioms CMQR.Staircase.point29
#print axioms CMQR.Staircase.point30
#print axioms CMQR.Staircase.point31
#print axioms CMQR.Staircase.point32
#print axioms CMQR.Staircase.point33
#print axioms CMQR.Staircase.point34
#print axioms CMQR.Staircase.valueSpec
#print axioms CMQR.Staircase.positive
#print axioms CMQR.stairNumerical
#print axioms CMQR.D_half_two_sided
#print CMQR.Admissible
#print CMQR.C
#print CMQR.D
#print CMQR.GRHExplicitInput
#check CMQR.D_half_two_sided
#check CMQR.cubicNonresidue
#check CMQR.leastPrimeBound
