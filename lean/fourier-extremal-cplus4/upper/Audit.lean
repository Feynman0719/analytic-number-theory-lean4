import AbsCheck
import Cells
import CertifiedNorms
import CertifiedTail
import ChebData
import Density
import ElementaryErrors
import Extremal
import FormulaErrors
import FourierResult
import GlobalPolys
import Homogeneous
import Inverse
import LaplaceBounds
import Malko
import Mass
import MassBlock0
import MassBlock1
import MassBlock10
import MassBlock11
import MassBlock12
import MassBlock13
import MassBlock14
import MassBlock15
import MassBlock16
import MassBlock17
import MassBlock18
import MassBlock19
import MassBlock2
import MassBlock20
import MassBlock21
import MassBlock22
import MassBlock23
import MassBlock3
import MassBlock4
import MassBlock5
import MassBlock6
import MassBlock7
import MassBlock8
import MassBlock9
import MassPatch
import MassRational
import MassSum
import NormBlock0
import NormBlock1
import NormBlock2
import NormBlock3
import NormBlock4
import NormBlock5
import NormBlock6
import NormBlock7
import NormBlock8
import NormCells
import NormCheck
import NormSum
import Packed
import Period
import PrimeResult
import PrimeTransfer
import RationalCheck
import Reflect
import Scales
import Smooth
import SourceErrors
import Spline
import SplineTables
import Support
import Table
import TailBlock0
import TailBlock1
import TailBlock2
import TailBlock3
import TailBlock4
import TailBlock5
import TailBlock6
import TailBlock7
import TailBlock8
import TailCells
import TailCheck
import TailSum
import Transform
import ZPoly
#print axioms SplineGap.absUpper
#print axioms SplineGap.floorSound
#print axioms SplineGap.integrateVal
#print axioms SplineGap.nextVal
#print axioms SplineGap.splineCell
#print axioms SplineGap.W_sup
#print axioms SplineGap.norm0Bound
#print axioms SplineGap.norm1Bound
#print axioms SplineGap.norm2Bound
#print axioms SplineGap.boundaryAtOne
#print axioms SplineGap.riseEstimate
#print axioms SplineGap.certifiedTail
#print axioms SplineGap.certifiedK
#print axioms SplineGap.chebSpec
#print axioms SplineGap.zsumSpec
#print axioms SplineGap.cpSpec
#print axioms SplineGap.pIntSpec
#print axioms SplineGap.knotValue
#print axioms SplineGap.knotIntSpec
#print axioms SplineGap.kIntSpec
#print axioms SplineGap.densityInverse
#print axioms SplineGap.kernelFourier
#print axioms SplineGap.densityFinite
#print axioms SplineGap.exteriorMajorant
#print axioms SplineGap.powerMajorant
#print axioms SplineGap.admissibleWitness
#print axioms SplineGap.witnessMember
#print axioms SplineGap.ratiosNonempty
#print axioms SplineGap.ratiosBounded
#print axioms SplineGap.inverseBound
#print axioms SplineGap.scaledZeroError
#print axioms SplineGap.mainErrorBound
#print axioms SplineGap.trivialErrorBound
#print axioms SplineGap.certifiedMass
#print axioms SplineGap.strictQuotient
#print axioms SplineGap.unconditional
#print axioms SplineGap.positiveNumSpec
#print axioms SplineGap.negativeNumSpec
#print axioms SplineGap.homSpec
#print axioms SplineGap.zequalSpec
#print axioms SplineGap.nodeRatio
#print axioms SplineGap.numeratorSpec
#print axioms SplineGap.splineWindow
#print axioms SplineGap.splineContinuous
#print axioms SplineGap.W_continuous
#print axioms SplineGap.splineEven
#print axioms SplineGap.W_even
#print axioms SplineGap.inverseFourier
#print axioms SplineGap.forwardOfInverse
#print axioms SplineGap.forwardFourier
#print axioms SplineGap.weightedIntegral
#print axioms SplineGap.laplaceIntegrable
#print axioms SplineGap.mainEstimate
#print axioms SplineGap.trivialSum
#print axioms SplineGap.trivialContribution
#print axioms SplineGap.analyticTransfer
#print axioms SplineGap.phaseAdd
#print axioms SplineGap.phaseNorm
#print axioms SplineGap.momentShift
#print axioms SplineGap.integrableSincPower
#print axioms SplineGap.momentIntegrable
#print axioms SplineGap.F_expansion
#print axioms SplineGap.F_integrable
#print axioms SplineGap.F_continuous
#print axioms SplineGap.massPositive
#print axioms SplineGap.massBound0
#print axioms SplineGap.massBound1
#print axioms SplineGap.massBound2
#print axioms SplineGap.massBound3
#print axioms SplineGap.massBound4
#print axioms SplineGap.massBound5
#print axioms SplineGap.massBound6
#print axioms SplineGap.massBound7
#print axioms SplineGap.massBound40
#print axioms SplineGap.massBound41
#print axioms SplineGap.massBound42
#print axioms SplineGap.massBound43
#print axioms SplineGap.massBound44
#print axioms SplineGap.massBound45
#print axioms SplineGap.massBound46
#print axioms SplineGap.massBound47
#print axioms SplineGap.massBound48
#print axioms SplineGap.massBound49
#print axioms SplineGap.massBound50
#print axioms SplineGap.massBound51
#print axioms SplineGap.massBound52
#print axioms SplineGap.massBound53
#print axioms SplineGap.massBound54
#print axioms SplineGap.massBound55
#print axioms SplineGap.massBound56
#print axioms SplineGap.massBound57
#print axioms SplineGap.massBound58
#print axioms SplineGap.massBound59
#print axioms SplineGap.massBound60
#print axioms SplineGap.massBound61
#print axioms SplineGap.massBound62
#print axioms SplineGap.massBound63
#print axioms SplineGap.massBound64
#print axioms SplineGap.massBound65
#print axioms SplineGap.massBound66
#print axioms SplineGap.massBound67
#print axioms SplineGap.massBound68
#print axioms SplineGap.massBound69
#print axioms SplineGap.massBound70
#print axioms SplineGap.massBound71
#print axioms SplineGap.massBound72
#print axioms SplineGap.massBound73
#print axioms SplineGap.massBound74
#print axioms SplineGap.massBound75
#print axioms SplineGap.massBound76
#print axioms SplineGap.massBound77
#print axioms SplineGap.massBound78
#print axioms SplineGap.massBound79
#print axioms SplineGap.massBound8
#print axioms SplineGap.massBound9
#print axioms SplineGap.massBound10
#print axioms SplineGap.massBound11
#print axioms SplineGap.massBound80
#print axioms SplineGap.massBound81
#print axioms SplineGap.massBound82
#print axioms SplineGap.massBound83
#print axioms SplineGap.massBound84
#print axioms SplineGap.massBound85
#print axioms SplineGap.massBound86
#print axioms SplineGap.massBound87
#print axioms SplineGap.massBound88
#print axioms SplineGap.massBound89
#print axioms SplineGap.massBound90
#print axioms SplineGap.massBound91
#print axioms SplineGap.massBound92
#print axioms SplineGap.massBound93
#print axioms SplineGap.massBound94
#print axioms SplineGap.massBound95
#print axioms SplineGap.massBound12
#print axioms SplineGap.massBound13
#print axioms SplineGap.massBound14
#print axioms SplineGap.massBound15
#print axioms SplineGap.massBound16
#print axioms SplineGap.massBound17
#print axioms SplineGap.massBound18
#print axioms SplineGap.massBound19
#print axioms SplineGap.massBound20
#print axioms SplineGap.massBound21
#print axioms SplineGap.massBound22
#print axioms SplineGap.massBound23
#print axioms SplineGap.massBound24
#print axioms SplineGap.massBound25
#print axioms SplineGap.massBound26
#print axioms SplineGap.massBound27
#print axioms SplineGap.massBound28
#print axioms SplineGap.massBound29
#print axioms SplineGap.massBound30
#print axioms SplineGap.massBound31
#print axioms SplineGap.massBound32
#print axioms SplineGap.massBound33
#print axioms SplineGap.massBound34
#print axioms SplineGap.massBound35
#print axioms SplineGap.massBound36
#print axioms SplineGap.massBound37
#print axioms SplineGap.massBound38
#print axioms SplineGap.massBound39
#print axioms SplineGap.fractionContinuous
#print axioms SplineGap.patchCheck
#print axioms SplineGap.integerAreaBounds_sound
#print axioms SplineGap.integerPatchCheck
#print axioms SplineGap.densityPolynomial
#print axioms SplineGap.profilePolynomial
#print axioms SplineGap.massRationalIntegral
#print axioms SplineGap.patchSum
#print axioms SplineGap.massPatchSum
#print axioms SplineGap.normCell0
#print axioms SplineGap.normCell1
#print axioms SplineGap.normCell2
#print axioms SplineGap.normCell3
#print axioms SplineGap.normCell4
#print axioms SplineGap.normCell5
#print axioms SplineGap.normCell6
#print axioms SplineGap.normCell7
#print axioms SplineGap.normCell8
#print axioms SplineGap.normCell9
#print axioms SplineGap.normCell10
#print axioms SplineGap.normCell11
#print axioms SplineGap.normCell12
#print axioms SplineGap.normCell13
#print axioms SplineGap.normCell14
#print axioms SplineGap.normCell15
#print axioms SplineGap.normCell16
#print axioms SplineGap.normCell17
#print axioms SplineGap.normCell18
#print axioms SplineGap.normCell19
#print axioms SplineGap.normCell20
#print axioms SplineGap.normCell21
#print axioms SplineGap.normCell22
#print axioms SplineGap.normCell23
#print axioms SplineGap.normCell24
#print axioms SplineGap.normCell25
#print axioms SplineGap.normCell26
#print axioms SplineGap.normCell27
#print axioms SplineGap.normCell28
#print axioms SplineGap.normCell29
#print axioms SplineGap.normCell30
#print axioms SplineGap.normCell31
#print axioms SplineGap.normCell32
#print axioms SplineGap.normCell33
#print axioms SplineGap.normCell34
#print axioms SplineGap.normCell35
#print axioms SplineGap.normCell36
#print axioms SplineGap.normCell37
#print axioms SplineGap.normCell38
#print axioms SplineGap.normCell39
#print axioms SplineGap.normCell40
#print axioms SplineGap.normCell41
#print axioms SplineGap.normCell42
#print axioms SplineGap.normCell43
#print axioms SplineGap.normCell44
#print axioms SplineGap.normCell45
#print axioms SplineGap.normCell46
#print axioms SplineGap.normCell47
#print axioms SplineGap.normCell48
#print axioms SplineGap.normCell49
#print axioms SplineGap.normCell50
#print axioms SplineGap.normCell51
#print axioms SplineGap.normCell52
#print axioms SplineGap.normCell53
#print axioms SplineGap.normCell54
#print axioms SplineGap.normCell55
#print axioms SplineGap.normCell56
#print axioms SplineGap.normCell57
#print axioms SplineGap.normCell58
#print axioms SplineGap.normCell59
#print axioms SplineGap.normCell60
#print axioms SplineGap.normCell61
#print axioms SplineGap.normCell62
#print axioms SplineGap.normCell63
#print axioms SplineGap.normCell64
#print axioms SplineGap.normCell65
#print axioms SplineGap.normCell66
#print axioms SplineGap.normCell67
#print axioms SplineGap.normCell68
#print axioms SplineGap.normCell69
#print axioms SplineGap.normCell70
#print axioms SplineGap.normCell71
#print axioms SplineGap.normCell72
#print axioms SplineGap.normCell73
#print axioms SplineGap.normCell74
#print axioms SplineGap.normCell75
#print axioms SplineGap.normCell76
#print axioms SplineGap.normCell77
#print axioms SplineGap.normCell78
#print axioms SplineGap.normCell79
#print axioms SplineGap.normCell80
#print axioms SplineGap.normCell81
#print axioms SplineGap.normCell82
#print axioms SplineGap.normCell83
#print axioms SplineGap.normCell84
#print axioms SplineGap.normCell85
#print axioms SplineGap.normCell86
#print axioms SplineGap.normCell87
#print axioms SplineGap.normCell88
#print axioms SplineGap.normCell89
#print axioms SplineGap.normCell90
#print axioms SplineGap.normCell91
#print axioms SplineGap.normCell92
#print axioms SplineGap.normCell93
#print axioms SplineGap.normCell94
#print axioms SplineGap.normCell95
#print axioms SplineGap.normCell96
#print axioms SplineGap.normCell97
#print axioms SplineGap.normCell98
#print axioms SplineGap.normCell99
#print axioms SplineGap.normCell100
#print axioms SplineGap.normCell101
#print axioms SplineGap.normCell102
#print axioms SplineGap.normCell103
#print axioms SplineGap.normCell104
#print axioms SplineGap.normCell105
#print axioms SplineGap.normCell106
#print axioms SplineGap.normCell107
#print axioms SplineGap.normCell108
#print axioms SplineGap.normCell109
#print axioms SplineGap.normCell110
#print axioms SplineGap.normCell111
#print axioms SplineGap.normCell112
#print axioms SplineGap.normCell113
#print axioms SplineGap.normCell114
#print axioms SplineGap.normCell115
#print axioms SplineGap.normCell116
#print axioms SplineGap.normCell117
#print axioms SplineGap.normCell118
#print axioms SplineGap.normCell119
#print axioms SplineGap.normCell120
#print axioms SplineGap.normCell121
#print axioms SplineGap.normCell122
#print axioms SplineGap.normCell123
#print axioms SplineGap.normCell124
#print axioms SplineGap.normCell125
#print axioms SplineGap.normCell126
#print axioms SplineGap.normCell127
#print axioms SplineGap.normCell128
#print axioms SplineGap.normCell129
#print axioms SplineGap.normCell130
#print axioms SplineGap.normCell131
#print axioms SplineGap.normCell132
#print axioms SplineGap.normCell133
#print axioms SplineGap.normCell134
#print axioms SplineGap.normCell135
#print axioms SplineGap.normCell136
#print axioms SplineGap.normCell137
#print axioms SplineGap.normCell138
#print axioms SplineGap.normCell139
#print axioms SplineGap.normCell140
#print axioms SplineGap.normCell141
#print axioms SplineGap.normCell142
#print axioms SplineGap.normCell143
#print axioms SplineGap.normCell144
#print axioms SplineGap.normCell145
#print axioms SplineGap.normCell146
#print axioms SplineGap.normCell147
#print axioms SplineGap.normCell148
#print axioms SplineGap.normCell149
#print axioms SplineGap.normCell150
#print axioms SplineGap.normCell151
#print axioms SplineGap.normCell152
#print axioms SplineGap.normCell153
#print axioms SplineGap.normCell154
#print axioms SplineGap.normCell155
#print axioms SplineGap.normCell156
#print axioms SplineGap.normCell157
#print axioms SplineGap.normCell158
#print axioms SplineGap.normCell159
#print axioms SplineGap.normCell160
#print axioms SplineGap.normCell161
#print axioms SplineGap.normCell162
#print axioms SplineGap.zdiffSpec
#print axioms SplineGap.rowClosure
#print axioms SplineGap.rowDerivatives
#print axioms SplineGap.normsChecked
#print axioms SplineGap.norm0Sum
#print axioms SplineGap.norm1Sum
#print axioms SplineGap.norm2Sum
#print axioms SplineGap.riseSum
#print axioms SplineGap.residualPacked
#print axioms SplineGap.D_nonnegative
#print axioms SplineGap.scaledExpansion
#print axioms SplineGap.densityEven
#print axioms SplineGap.periodOne
#print axioms SplineGap.densityPeriod
#print axioms SplineGap.periodization
#print axioms SplineGap.witnessMargin
#print axioms SplineGap.primeInterval
#print axioms SplineGap.small
#print axioms SplineGap.finiteRange
#print axioms SplineGap.margin
#print axioms SplineGap.transferFromBounds
#print axioms SplineGap.patchSpec
#print axioms SplineGap.patchApprox
#print axioms SplineGap.affineSpec
#print axioms SplineGap.boxSound
#print axioms SplineGap.pevalContinuous
#print axioms SplineGap.areaSound
#print axioms SplineGap.certifySound
#print axioms SplineGap.largeLog
#print axioms SplineGap.scaleEstimates
#print axioms SplineGap.splineDiff
#print axioms SplineGap.splineC1
#print axioms SplineGap.splineC2
#print axioms SplineGap.W_C2
#print axioms SplineGap.W1continuous
#print axioms SplineGap.W2continuous
#print axioms SplineGap.W1odd
#print axioms SplineGap.W2even
#print axioms SplineGap.W1support
#print axioms SplineGap.W2support
#print axioms SplineGap.zeroErrorBound
#print axioms SplineGap.exteriorErrorBound
#print axioms SplineGap.digitCount
#print axioms SplineGap.digitSum
#print axioms SplineGap.quotientBounds
#print axioms SplineGap.boxIntegrable
#print axioms SplineGap.boxIntegral
#print axioms SplineGap.splineIntegrable
#print axioms SplineGap.splineIntegral
#print axioms SplineGap.shiftIntegrable
#print axioms SplineGap.shiftIntegral
#print axioms SplineGap.weightIntegrable
#print axioms SplineGap.W_integrable
#print axioms SplineGap.tailIntegrable
#print axioms SplineGap.F_at_zero
#print axioms SplineGap.tab0_spec
#print axioms SplineGap.tab1_spec
#print axioms SplineGap.tab2_spec
#print axioms SplineGap.tab3_spec
#print axioms SplineGap.tab4_spec
#print axioms SplineGap.tab5_spec
#print axioms SplineGap.tab6_spec
#print axioms SplineGap.tab7_spec
#print axioms SplineGap.tab8_spec
#print axioms SplineGap.tab9_spec
#print axioms SplineGap.tab10_spec
#print axioms SplineGap.tab11_spec
#print axioms SplineGap.tab12_spec
#print axioms SplineGap.tab13_spec
#print axioms SplineGap.splineSupport
#print axioms SplineGap.W_support
#print axioms SplineGap.cellOutside
#print axioms SplineGap.tableStep
#print axioms SplineGap.tailBound28
#print axioms SplineGap.tailBound29
#print axioms SplineGap.tailBound30
#print axioms SplineGap.tailBound31
#print axioms SplineGap.tailBound32
#print axioms SplineGap.tailBound33
#print axioms SplineGap.tailBound34
#print axioms SplineGap.tailBound35
#print axioms SplineGap.tailBound36
#print axioms SplineGap.tailBound37
#print axioms SplineGap.tailBound38
#print axioms SplineGap.tailBound39
#print axioms SplineGap.tailBound40
#print axioms SplineGap.tailBound41
#print axioms SplineGap.tailBound42
#print axioms SplineGap.tailBound43
#print axioms SplineGap.tailBound44
#print axioms SplineGap.tailBound45
#print axioms SplineGap.tailBound46
#print axioms SplineGap.tailBound47
#print axioms SplineGap.tailBound48
#print axioms SplineGap.tailBound49
#print axioms SplineGap.tailBound50
#print axioms SplineGap.tailBound51
#print axioms SplineGap.tailBound52
#print axioms SplineGap.tailBound53
#print axioms SplineGap.tailBound54
#print axioms SplineGap.tailBound55
#print axioms SplineGap.tailBound56
#print axioms SplineGap.tailBound57
#print axioms SplineGap.tailBound58
#print axioms SplineGap.tailBound59
#print axioms SplineGap.tailBound60
#print axioms SplineGap.tailBound61
#print axioms SplineGap.tailBound62
#print axioms SplineGap.tailBound63
#print axioms SplineGap.tailBound64
#print axioms SplineGap.tailBound65
#print axioms SplineGap.tailBound66
#print axioms SplineGap.tailBound67
#print axioms SplineGap.tailBound68
#print axioms SplineGap.tailBound69
#print axioms SplineGap.tailBound70
#print axioms SplineGap.tailBound71
#print axioms SplineGap.tailBound72
#print axioms SplineGap.tailBound73
#print axioms SplineGap.tailBound74
#print axioms SplineGap.tailBound75
#print axioms SplineGap.tailBound76
#print axioms SplineGap.tailBound77
#print axioms SplineGap.tailBound78
#print axioms SplineGap.tailBound79
#print axioms SplineGap.tailBound80
#print axioms SplineGap.tailBound81
#print axioms SplineGap.tailBound82
#print axioms SplineGap.tailBound83
#print axioms SplineGap.tailBound84
#print axioms SplineGap.tailBound85
#print axioms SplineGap.tailBound86
#print axioms SplineGap.tailBound87
#print axioms SplineGap.tailBound88
#print axioms SplineGap.tailBound89
#print axioms SplineGap.tailBound90
#print axioms SplineGap.tailBound91
#print axioms SplineGap.tailBound92
#print axioms SplineGap.tailBound93
#print axioms SplineGap.tailBound94
#print axioms SplineGap.tailBound95
#print axioms SplineGap.tailBound96
#print axioms SplineGap.tailBound97
#print axioms SplineGap.tailBound98
#print axioms SplineGap.tailBound99
#print axioms SplineGap.tailBound100
#print axioms SplineGap.tailBound101
#print axioms SplineGap.tailBound102
#print axioms SplineGap.tailBound103
#print axioms SplineGap.tailBound104
#print axioms SplineGap.tailBound105
#print axioms SplineGap.tailBound106
#print axioms SplineGap.tailBound107
#print axioms SplineGap.tailBound108
#print axioms SplineGap.tailBound109
#print axioms SplineGap.tailBound110
#print axioms SplineGap.tailBound111
#print axioms SplineGap.tailBound112
#print axioms SplineGap.tailBound113
#print axioms SplineGap.tailBound114
#print axioms SplineGap.tailBound115
#print axioms SplineGap.tailBound116
#print axioms SplineGap.tailBound117
#print axioms SplineGap.tailBound118
#print axioms SplineGap.tailBound119
#print axioms SplineGap.tailBound120
#print axioms SplineGap.tailBound121
#print axioms SplineGap.tailBound122
#print axioms SplineGap.tailBound123
#print axioms SplineGap.tailBound124
#print axioms SplineGap.tailBound125
#print axioms SplineGap.tailBound126
#print axioms SplineGap.tailBound127
#print axioms SplineGap.tailBound128
#print axioms SplineGap.tailBound129
#print axioms SplineGap.tailBound130
#print axioms SplineGap.tailBound131
#print axioms SplineGap.tailBound132
#print axioms SplineGap.tailBound133
#print axioms SplineGap.tailBound134
#print axioms SplineGap.tailBound135
#print axioms SplineGap.tailBound136
#print axioms SplineGap.tailBound137
#print axioms SplineGap.tailBound138
#print axioms SplineGap.tailBound139
#print axioms SplineGap.tailBound140
#print axioms SplineGap.tailBound141
#print axioms SplineGap.tailBound142
#print axioms SplineGap.tailBound143
#print axioms SplineGap.tailBound144
#print axioms SplineGap.tailBound145
#print axioms SplineGap.tailBound146
#print axioms SplineGap.tailBound147
#print axioms SplineGap.tailBound148
#print axioms SplineGap.tailBound149
#print axioms SplineGap.tailBound150
#print axioms SplineGap.tailBound151
#print axioms SplineGap.tailBound152
#print axioms SplineGap.tailBound153
#print axioms SplineGap.tailBound154
#print axioms SplineGap.tailBound155
#print axioms SplineGap.tailBound156
#print axioms SplineGap.tailBound157
#print axioms SplineGap.tailBound158
#print axioms SplineGap.tailBound159
#print axioms SplineGap.tailBound160
#print axioms SplineGap.tailBound161
#print axioms SplineGap.tailBound162
#print axioms SplineGap.witnessCell
#print axioms SplineGap.rightPartContinuous
#print axioms SplineGap.tailWindow
#print axioms SplineGap.exactWeightSpec
#print axioms SplineGap.checkedValue
#print axioms SplineGap.checkedCellBound
#print axioms SplineGap.tailFiniteSum
#print axioms SplineGap.momentFourier
#print axioms SplineGap.momentBox
#print axioms SplineGap.momentSpline
#print axioms SplineGap.zval_eq
#print axioms SplineGap.zaddSpec
#print axioms SplineGap.zmulCSpec
#print axioms SplineGap.zmulSpec
#print axioms SplineGap.zcompSpec
#print axioms SplineGap.zpwrSpec
#print axioms SplineGap.zvalBound
#print axioms SplineGap.zscaleSpec
