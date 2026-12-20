module

public import NullPenrose.Characteristic.CoordinateContraction
public import NullPenrose.Characteristic.CoordinateCovariance
public import NullPenrose.Characteristic.CoordinateEinstein
public import NullPenrose.Characteristic.CoordinateGauge
public import NullPenrose.Characteristic.CoordinateInvariant
public import NullPenrose.Characteristic.CoordinateJets
public import NullPenrose.Characteristic.CoordinateLinear
public import NullPenrose.Characteristic.CoordinateMap
public import NullPenrose.Characteristic.CoordinatePullback
public import NullPenrose.Characteristic.CoordinateTetrad
public import NullPenrose.Characteristic.CoordinateTrace
public import NullPenrose.Characteristic.GaugeAdmissible
public import NullPenrose.Characteristic.GaugeChange
public import NullPenrose.Characteristic.GaugeChart
public import NullPenrose.Characteristic.GaugeClock
public import NullPenrose.Characteristic.GaugeConstruction
public import NullPenrose.Characteristic.GaugeInitial
public import NullPenrose.Characteristic.GaugeInput
public import NullPenrose.Characteristic.GaugeInverse
public import NullPenrose.Characteristic.GaugeLapse
public import NullPenrose.Characteristic.GaugeMap
public import NullPenrose.Characteristic.GaugeMetric
public import NullPenrose.Characteristic.GaugeNormal
public import NullPenrose.Characteristic.GaugePositive
public import NullPenrose.Characteristic.GaugeRaw
public import NullPenrose.Characteristic.GaugeScreen
public import NullPenrose.Characteristic.GaugeShift
public import NullPenrose.Characteristic.GaussianBrioschi
public import NullPenrose.Characteristic.GaussianCoordinates
public import NullPenrose.Characteristic.GaussianEinstein
public import NullPenrose.Characteristic.GaussianFrame
public import NullPenrose.Characteristic.GaussianGauss
public import NullPenrose.Characteristic.GaussianHessian
public import NullPenrose.Characteristic.GaussianIntrinsic
public import NullPenrose.Characteristic.GaussianNormal
public import NullPenrose.Characteristic.GaussianOptics
public import NullPenrose.Characteristic.GaussianPenrose
public import NullPenrose.Characteristic.GaussianProduct
public import NullPenrose.Characteristic.GaussianPullback
public import NullPenrose.Characteristic.GaussianRestriction
public import NullPenrose.Characteristic.GaussianRiemann
public import NullPenrose.Characteristic.GaussianSection
public import NullPenrose.Characteristic.GaussianTransport
public import NullPenrose.Restart.Angular
public import NullPenrose.Restart.Balance
public import NullPenrose.Restart.ChargedEquality
public import NullPenrose.Restart.ChargedSharp
public import NullPenrose.Restart.ChargedThreshold
public import NullPenrose.Restart.ClippedStokes
public import NullPenrose.Restart.Coulomb
public import NullPenrose.Restart.Crossing
public import NullPenrose.Restart.Cutoff
public import NullPenrose.Restart.Discard
public import NullPenrose.Restart.Fit
public import NullPenrose.Restart.FitBochner
public import NullPenrose.Restart.FitCap
public import NullPenrose.Restart.FitMap
public import NullPenrose.Restart.Lapse
public import NullPenrose.Restart.LayerMaxwell
public import NullPenrose.Restart.LayerObservation
public import NullPenrose.Restart.LayerRays
public import NullPenrose.Restart.LayerSharpness
public import NullPenrose.Restart.LayerSpacetime
public import NullPenrose.Restart.Matching
public import NullPenrose.Restart.Motion
public import NullPenrose.Restart.Price
public import NullPenrose.Restart.Radial
public import NullPenrose.Restart.RadialAspect
public import NullPenrose.Restart.RadialAtlas
public import NullPenrose.Restart.RadialChart
public import NullPenrose.Restart.RadialConnection
public import NullPenrose.Restart.RadialMaxwell
public import NullPenrose.Restart.RadialNull
public import NullPenrose.Restart.RadialRicci
public import NullPenrose.Restart.ReissnerNordstrom
public import NullPenrose.Restart.Tight
public import NullPenrose.ShearedComplete.D3Finite
public import NullPenrose.ShearedComplete.D3Infinity
public import NullPenrose.ShearedComplete.D3Ray
public import NullPenrose.ShearedComplete.MaxwellCarried
public import NullPenrose.ShearedComplete.MaxwellCoulomb
public import NullPenrose.ShearedComplete.MaxwellCovariance
public import NullPenrose.ShearedComplete.MaxwellCylinder
public import NullPenrose.ShearedComplete.MaxwellDivergence
public import NullPenrose.ShearedComplete.MaxwellDominant
public import NullPenrose.ShearedComplete.MaxwellDual
public import NullPenrose.ShearedComplete.MaxwellDyonic
public import NullPenrose.ShearedComplete.MaxwellField
public import NullPenrose.ShearedComplete.MaxwellFields
public import NullPenrose.ShearedComplete.MaxwellFrame
public import NullPenrose.ShearedComplete.MaxwellGauss
public import NullPenrose.ShearedComplete.MaxwellInvariant
public import NullPenrose.ShearedComplete.MaxwellLaws
public import NullPenrose.ShearedComplete.MaxwellLevels
public import NullPenrose.ShearedComplete.MaxwellMetric
public import NullPenrose.ShearedComplete.MaxwellMetricFlux
public import NullPenrose.ShearedComplete.MaxwellMomentum
public import NullPenrose.ShearedComplete.MaxwellObserver
public import NullPenrose.ShearedComplete.MaxwellPressure
public import NullPenrose.ShearedComplete.MaxwellProjection
public import NullPenrose.ShearedComplete.MaxwellRest
public import NullPenrose.ShearedComplete.MaxwellRotation
public import NullPenrose.ShearedComplete.MaxwellSquares
public import NullPenrose.ShearedComplete.MaxwellStokes
public import NullPenrose.ShearedComplete.MaxwellTilt
public import NullPenrose.ShearedComplete.MaxwellTrace
public import NullPenrose.ShearedComplete.MaxwellVoltage
public import NullPenrose.ShearedComplete.MaxwellWork
public import NullPenrose.ShearedComplete.RNAngularIntegral
public import NullPenrose.ShearedComplete.RNBarrier
public import NullPenrose.ShearedComplete.RNBase
public import NullPenrose.ShearedComplete.RNBeam
public import NullPenrose.ShearedComplete.RNBeamInt

/-!
# Public axiom checks for NullPenrose, shard 8
-/

public section
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.evaluate
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.lower_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.lower_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.pair_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.pair_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.trace_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.trace_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.trace.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.trace.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.contract
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.riemann' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.riemann
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.R_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.R_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.chart.congr_simp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.chart.congr_simp
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.chart_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.chart_frame
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.lower_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.lower_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.tensor
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.valid
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.frame.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.frame.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.einstein_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.einstein_map
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.ricci_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.ricci_map
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.riemann_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.riemann_map
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.scalar_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.scalar_map
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.valid
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.tetrad.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.tetrad.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.map.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.map.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.standard.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.standard.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.adapted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.adapted
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.affine
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.basis
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.cut
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.horizontal_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.horizontal_const
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.incoming
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.outgoing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.outgoing
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.symbol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.HorizonFrame.symbol
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.inaffinity.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.inaffinity.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.einstein_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.einstein_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.ricci_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.ricci_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.scalar_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.scalar_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.einstein_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.einstein_first
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.ricci_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.ricci_first
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.ricci_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.ricci_last
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.trace_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.trace_linear
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Coordinates.dd.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Coordinates.dd.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.J_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.J_inner
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.J_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.J_outer
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.lower
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.principal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.principal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.second
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.R1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.R1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.R2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.R2
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.R3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.R3
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.R4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.R4
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.k_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.k_add
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.k_add'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.k_add'
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.k_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.k_smul
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.k_smul'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.k_smul'
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.D_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.D_C2
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.H.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.H.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.H_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.H_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.H_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.H_normal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.H_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.H_symm
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.J.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.J.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.J_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.J_symm
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.along_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.along_map
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.metric_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.metric_C2
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.metric_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.metric_first
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.mk.inj
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.mk.injEq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.move
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.move₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.move₂
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.near
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.path
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.smooth
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.sphere
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.angular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.angular
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.center
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.coordinates
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.diff
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.first
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.hx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.hx
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.koszul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.koszul
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.linear
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.lower
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.second
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.At.tangent
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.D_C3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.D_C3
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.form_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.form_C2
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.metric
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.mk.inj
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.mk.injEq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.pullback_C3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.pullback_C3
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.push.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.push.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.push_C3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.push_C3
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.push_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.push_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Change.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Change.smooth
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Coordinates.d.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Coordinates.d.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.L.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.L.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Param.metric.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Param.metric.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.contract_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.contract_metric
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.contract_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.contract_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.hl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.hl
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.hn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.hn
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.hu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.hu
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.hv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.hv
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.hx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.hx
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.ll' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.ll
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.ln' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.ln
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.lu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.lu
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.lv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.lv
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.nl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.nl
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.nn
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.normal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.nt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.nt
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.nu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.nu
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.nv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.nv
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.pack_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.pack_read
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.read_pack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.read_pack
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.reconstruct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.reconstruct
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.ul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.ul
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.un' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.un
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.uu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.uu
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.uv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.uv
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.vl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.vl
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.vn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.vn
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.vu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.vu
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.vv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.Valid.vv
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.contract.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.contract.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.contract_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.contract_add
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.contract_add'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.contract_add'
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.contract_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.contract_symm
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.mk.inj
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.mk.injEq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.pack.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.pack.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.read.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.read.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.Split.angular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.Split.angular
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.Split.hl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.Split.hl
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.Split.hn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.Split.hn
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.Split.hx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.Split.hx
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.Split.lower_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.Split.lower_normal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.compatible
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.R_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.R_normal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.R_standard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.R_standard
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.einstein.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.einstein.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.einstein_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.einstein_standard
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.ricci.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.ricci.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.ricci_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.ricci_standard
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.scalar.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.scalar.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.scalar_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Tetrad.scalar_standard
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.admissible
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.dominant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.dominant
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.frame_l' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.frame_l
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.frame_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.frame_metric
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.frame_n' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.frame_n
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.future' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.future
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.metric_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.metric_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.stress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.stress
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.valid
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.backward_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.backward_derivative
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.old_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.old_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.old_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.old_derivative
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.old_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.old_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.old_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.old_mem
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.old_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.old_rate
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.old_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.old_strict
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.old_time' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.old_time
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.old_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.old_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.radial_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.radial_comp
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.scale.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.scale.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.scale_C5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.scale_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.scale_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.scale_pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.scale_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.scale_rate
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.time_old' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.time_old
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.center.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.center.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.incoming_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.incoming_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.initial
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.normalizedFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.normalizedFrame
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.origin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.origin
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.outgoing_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.outgoing_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.pulled.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.pulled.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.pulled_C3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.pulled_C3
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.terminal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.τ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.τ.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.affine
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.cut
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.endRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.endRate
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.exists_lapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.exists_lapse
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.final' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.final
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.final_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.final_scale
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.finish_C5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.finish_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.finish_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.finish_pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.hT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.hT
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.inaffinity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.inaffinity
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.initial
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.mk.inj
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.mk.injEq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.physical
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.primitive.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.primitive.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.rate.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.rate.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.rate_C5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.rate_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.rate_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.rate_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.rate_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.rate_pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.second
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.speed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.speed
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.speed_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.speed_final
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.speed_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.speed_rate
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.terminal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.unique_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.unique_rate
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.unique_time' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Clock.unique_time
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.fid_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.fid_lower
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.admissible
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.expanding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.expanding
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.rate_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.rate_unit
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unitAt.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unitAt.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unit_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unit_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unit_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unit_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unit_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unit_valid
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.H_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.H_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.K_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.K_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.expansion_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.expansion_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.horizontal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.horizontal_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.initialValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.initialValid
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.initialVector_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.initialVector_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.n_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.n_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.shift_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.shift_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.β_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.β_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.accel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.accel
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.accel_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.accel_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.center_C5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.center_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.clock_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.clock_mem
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.cut
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.frame
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.label' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.label
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.metric
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.mk.inj
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.mk.injEq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.oldBase.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.oldBase.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.old_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.old_mem
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.regular
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.screen_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.screen_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.sky
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.split
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.α_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.α_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.α_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.α_pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.τ_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.τ_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.τ_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.τ_rate
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.ψ_C4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.ψ_C4
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.ψ_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.ψ_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.map_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.map_tangent
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.sphere_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.sphere_deriv
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.invQ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.invQ.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.invQ_C4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.invQ_C4
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.invQ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.invQ_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.invQ_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.invQ_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.invQ_plane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.invQ_plane
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.read.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.read.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.read_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.read_dot
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.sharp.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.sharp.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.sharp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.sharp_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.sharp_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.sharp_smooth
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.sharp_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.sharp_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.back_fwd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.back_fwd
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.backward_C5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.backward_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.bijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.bijective
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.forward_C5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.forward_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.fwd_back' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.fwd_back
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.lower
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.mk.inj
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.mk.injEq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.nondegenerate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.nondegenerate
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.positive
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.smooth
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.time_C5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.time_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.time_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.time_bound
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.time_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.time_deriv
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.time_onto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.time_onto
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.time_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.time_rate
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.time_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.time_strict
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.time_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Lapse.time_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.inverse_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.inverse_smooth
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.derivative_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.derivative_axis
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.derivative_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.derivative_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.derivative_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.derivative_other
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.map_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.map_at
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.map_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.map_axis
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.map_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.map_center
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.map_vertical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.map_vertical
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.push_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.push_other
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.second_ell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.second_ell
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.second_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.second_other
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.step.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.step.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.step_C4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.step_C4
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.step_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.step_deriv
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.step_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.step_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.step_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.step_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.velocity.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.velocity.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.velocity_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.velocity_deriv
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.velocity_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.velocity_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.A_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.A_linear
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.q_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.q_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.q_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.q_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.q_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.q_pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.q_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.q_symm
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.radial_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.radial_q
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.radial_q_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.radial_q_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.rate_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.rate_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.rate_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.rate_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.induced_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.induced_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.induced_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.induced_smooth
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.E.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.E.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.E_C4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.E_C4
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.E_E' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.E_E
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.E_n' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.E_n
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.L.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.L.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.L_C4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.L_C4
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.L_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.L_add
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.L_ell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.L_ell
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.L_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.L_other
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.L_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.L_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.L_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.L_smul
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.L_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.L_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.block_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.block_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.drift.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.drift.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.drift_C4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.drift_C4
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.drift_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.drift_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.n.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.n.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.n_C4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.n_C4
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.n_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.n_null
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.n_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.n_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.shift.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.shift.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.shift_C4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.shift_C4
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.shift_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.shift_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.shift_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.shift_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.β.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.β.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.β_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.β_linear
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.τ_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.τ_split
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.R.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.R.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.R_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.R_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.R_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.R_pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.extension
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.graph
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.positive
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.positive_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.positive_block
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.round
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.size.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.size.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.size_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.size_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.size_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.size_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.symmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.symmetric
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.cut
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.expanding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.expanding
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.frame
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.mk.inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.mk.inj
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.mk.injEq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.smooth
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.spacelike' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.spacelike
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.A.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.A.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.A_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.A_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.A_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.A_add
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.A_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.A_ne
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.A_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.A_smul
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.T_C6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.T_C6
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.T_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.T_pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.angular_C5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.angular_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.angular_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.angular_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.bij' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.bij
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.conformal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.mk.inj
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.mk.injEq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.point_C6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.point_C6
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.sky
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.smooth
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.κ_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.κ_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.affine
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.cut
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.det_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.det_pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.expanding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.expanding
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.graph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.graph
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.hR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.hR
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.hT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.hT
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.inaffinity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.inaffinity
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.initial
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.mk.inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.mk.inj
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.mk.injEq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.normalized
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.pull.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.pull.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.pull_C5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.pull_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.pull_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.pull_block
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.pull_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.pull_rate
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.radius_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.radius_exists
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.rateSmooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.rateSmooth
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.size
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.slope.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.slope.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.slope_C5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.slope_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.slope_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.slope_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.slope_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.slope_pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.smooth
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.symmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.symmetric
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.terminal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.tr_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.ScreenData.tr_pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.acceleration.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.acceleration.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.accelerationForm.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.accelerationForm.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.accelerationForm_C4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.accelerationForm_C4
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.accelerationForm_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.accelerationForm_linear
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.acceleration_C4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.acceleration_C4
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.acceleration_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.acceleration_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.incoming
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.outgoing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Input.outgoing
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.coordinates
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.pull_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.pull_second
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Coordinates.R.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Coordinates.R.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Coordinates.normals.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Coordinates.normals.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Coordinates.principal.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Coordinates.principal.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Coordinates.screen.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Coordinates.screen.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Coordinates.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Coordinates.split
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.inverse_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.inverse_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.lower_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.lower_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.J.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.J.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.J_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.J_C2
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.J_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.J_deriv
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.J_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.J_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.J_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.J_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.N.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.N.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.coordinate.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.coordinate.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.derivative_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.derivative_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.disk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.disk
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.left
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.near_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.near_disk
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.point.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.point.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.point_C3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.point_C3
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.point_angular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.point_angular
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.point_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.point_deriv
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.point_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.point_dot
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.point_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.point_mem
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.point_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.point_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.right
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.root.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.root.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.root_C3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.root_C3
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.root_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.root_diff
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.root_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.root_pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.root_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.root_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.second.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.second.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.second_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.second_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.second_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.second_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.smooth_d' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.smooth_d
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.smooth_dd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.smooth_dd
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Normal.zero_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Normal.zero_disk
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.optical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.optical
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.admissible_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.admissible_iff
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.curvature_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.curvature_entry
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.dominant_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.dominant_iff
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.expansion.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.expansion.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.expansion_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.expansion_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.stress_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.stress_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.stress_ll' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.stress_ll
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.stress_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.stress_mixed
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.stress_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.stress_other
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.mixedRicci' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.mixedRicci
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.scalar.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.scalar.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.screenEinstein' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.screenEinstein
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.screenRicci' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.screenRicci
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.dominant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.dominant
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.trapped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.trapped
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.B.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.B.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.B_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.B_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.B_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.B_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.E_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.E_block
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.E_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.E_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.E_plane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.E_plane
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Future.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Future.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.I_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.I_block
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.I_plane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.I_plane
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.det_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.det_pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.frame_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.frame_inverse
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.future_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.future_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.inverse_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.inverse_frame
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.level
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.lorentz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.lorentz
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.metric
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.null_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.null_product
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.orthogonal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.brioschi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.brioschi_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.gauss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.gauss
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.intrinsic_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.intrinsic_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.lower_ell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.lower_ell
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.lower_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.lower_other
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.normals_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.normals_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.sectional_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.sectional_eq
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.intrinsicGauss.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.intrinsicGauss.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.G_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.G_null
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.K_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.K_axis
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.K_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.K_null
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.K_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.K_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.d_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.d_null
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.d_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.d_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.longitudinal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.longitudinal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.longitudinal_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.longitudinal_second
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.metric_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.metric_rate
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.probe.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.probe.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.probe_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.probe_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.probe_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.probe_diff
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.atH_foot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.atH_foot
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.ell_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.ell_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.ell_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.ell_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.other_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.other_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Orthonormal.ha' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Orthonormal.ha
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Orthonormal.haa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Orthonormal.haa
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Orthonormal.hab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Orthonormal.hab
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Orthonormal.hb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Orthonormal.hb
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Orthonormal.hbb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Orthonormal.hbb
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.brioschi_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.brioschi_frame
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.frame_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.frame_choice
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.intrinsic_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.intrinsic_closed
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Coordinates.swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Coordinates.swap
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.either_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.either_frame
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.R_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.R_diff
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.angular_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.angular_metric
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.projected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.projected
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.symbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.symbol
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.d_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.d_normal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.projected_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.projected_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.projected_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.projected_diff
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.symbol_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.symbol_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.symbol_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.symbol_diff
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Dominant.convergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Dominant.convergence
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.longitudinal_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.longitudinal_entry
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.null_ricci' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.null_ricci
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.null_stress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.null_stress
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.stress.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.stress.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.tidal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.tidal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.focus_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.focus_identity
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.frame_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.frame_square
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.frame_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.frame_trace
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.inFrame.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.inFrame.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.aspect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.aspect
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.boosted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.boosted
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.dipole_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.dipole_integrable
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.energy_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.energy_integrable
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.measured_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.measured_cont
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.pair_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.pair_integrable
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.penrose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.penrose
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.rigidity
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.timelike' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.Admissible.timelike
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.flux_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.flux_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.measured_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.measured_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.rest_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.rest_iff
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.torsion.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.torsion.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.productMetric.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.productMetric.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.product_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.product_C2
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.product_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.product_add
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.product_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.product_derivative
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.product_origin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.product_origin
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.product_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.product_smul
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.product_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.product_symm
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.product_torsion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.product_torsion
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.product_transverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.product_transverse
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.D.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.D.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.D2.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.D2.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.first_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.first_coordinate
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.normalPair.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.normalPair.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.normal_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.normal_diff
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.normal_origin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.normal_origin
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.point_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.point_path
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.pull.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.pull.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.pull_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.pull_C2
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.pull_origin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.pull_origin
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.pull_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.pull_rate
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.rate.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.rate.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.rate_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.rate_diff
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.second_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.second_coordinate
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.contraction_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.contraction_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.restriction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.restriction
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.symbol_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.symbol_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Chart.symbol_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Chart.symbol_rate
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.symbol.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.symbol.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.G.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.G.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.G_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.G_symm
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.G_symm'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.G_symm'
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.K_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.K_symm
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.Q.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.Q.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.Q_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.Q_symm
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.R.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.R.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.R_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.R_first
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.R_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.R_flip
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.R_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.R_formula
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.R_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.R_last
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.R_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.R_linear
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.R_skew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.R_skew
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.R_skew'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.R_skew'
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.contraction.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.contraction.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.contraction_flip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.contraction_flip
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.einstein.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.einstein.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.einstein_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.einstein_linear
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.einstein_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.einstein_split
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.ricci.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.ricci.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.ricci_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.ricci_linear
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.ricci_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.ricci_symm
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.term.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.term.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.term_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.term_symm
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Raw.term_symm'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Raw.term_symm'
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.inner.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.inner.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.inner_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.inner_symm
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.ambient_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.ambient_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.correction_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.correction_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.cov_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.cov_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.cov_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.cov_tangent
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.curvature_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.curvature_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.extend.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.extend.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.extend_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.extend_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.extend_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.extend_commute
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.extend_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.extend_diff
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.extend_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.extend_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.extend_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.extend_sub
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.extend_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.extend_twice
/--
info: 'NullPenrose.ShearedFit.Horizon.field_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.field_tangent
/--
info: 'NullPenrose.ShearedFit.Horizon.flat_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.flat_smul
/--
info: 'NullPenrose.ShearedFit.Horizon.flat_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.flat_sub
/--
info: 'NullPenrose.ShearedFit.Horizon.tangent_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.tangent_rate
/--
info: 'NullPenrose.ShearedFit.Horizon.tangent_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.tangent_sub
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.connection_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.connection_proj
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.cov_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.cov_flat
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.cov_section' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.cov_section
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.frame_normal_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.frame_normal_deriv
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.sectionV.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.sectionV.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.section_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.section_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.section_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.section_C2
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.section_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.section_diff
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.section_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.section_proj
/--
info: 'NullPenrose.ShearedFit.Horizon.Data.section_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Data.section_tangent
/--
info: 'NullPenrose.ShearedFit.Horizon.field.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.field.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.flat_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.flat_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.flat_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.flat_diff
/--
info: 'NullPenrose.ShearedFit.RN.KY.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.KY.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.adjusted.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.adjusted.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.adjusted_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.adjusted_regular
/--
info: 'NullPenrose.ShearedFit.RN.Test.adjusted_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.adjusted_tan
/--
info: 'NullPenrose.ShearedFit.RN.Test.b_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.b_dot
/--
info: 'NullPenrose.ShearedFit.RN.Test.baseline.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.baseline.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.baseline_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.baseline_div
/--
info: 'NullPenrose.ShearedFit.RN.Test.baseline_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.baseline_zero
/--
info: 'NullPenrose.ShearedFit.RN.Test.change_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.change_div
/--
info: 'NullPenrose.ShearedFit.RN.Test.change_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.change_zero
/--
info: 'NullPenrose.ShearedFit.RN.Test.d.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.d.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.div_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.div_linear
/--
info: 'NullPenrose.ShearedFit.RN.Test.field.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.field.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.field_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.field_at
/--
info: 'NullPenrose.ShearedFit.RN.Test.field_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.field_component
/--
info: 'NullPenrose.ShearedFit.RN.Test.field_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.field_diff
/--
info: 'NullPenrose.ShearedFit.RN.Test.field_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.field_regular
/--
info: 'NullPenrose.ShearedFit.RN.Test.inner_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.inner_rep
/--
info: 'NullPenrose.ShearedFit.RN.Test.outer_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.outer_col
/--
info: 'NullPenrose.ShearedFit.RN.Test.outer_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.outer_diff
/--
info: 'NullPenrose.ShearedFit.RN.Test.outer_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.outer_rep
/--
info: 'NullPenrose.ShearedFit.RN.Test.scalar_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.scalar_component
/--
info: 'NullPenrose.ShearedFit.RN.Test.scale.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.scale.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.scale_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.scale_deriv
/--
info: 'NullPenrose.ShearedFit.RN.Test.scale_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.scale_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Test.sky_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.sky_cancellation
/--
info: 'NullPenrose.ShearedFit.RN.Test.split_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.split_field
/--
info: 'NullPenrose.ShearedFit.RN.Test.trace_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.trace_component
/--
info: 'NullPenrose.ShearedFit.RN.Test.y.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.y.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.linear.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.linear.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.wedge.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.wedge.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.flat
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.flat_average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.flat_average
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.measured_average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.measured_average
/--
info: 'NullPenrose.ShearedFit.RN.RoundRadii.coframe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RoundRadii.coframe
/--
info: 'NullPenrose.ShearedFit.RN.RoundRadii.delay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RoundRadii.delay
/--
info: 'NullPenrose.ShearedFit.RN.RoundRadii.horizon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RoundRadii.horizon
/--
info: 'NullPenrose.ShearedFit.RN.RoundRadii.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RoundRadii.initial
/--
info: 'NullPenrose.ShearedFit.RN.RoundRadii.j_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RoundRadii.j_zero
/--
info: 'NullPenrose.ShearedFit.RN.RoundRadii.radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RoundRadii.radius
/--
info: 'NullPenrose.ShearedFit.RN.RoundRadii.rms_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RoundRadii.rms_eq
/--
info: 'NullPenrose.ShearedFit.RN.RoundRadii.volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RoundRadii.volume
/--
info: 'NullPenrose.ShearedFit.RN.cc_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.cc_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.continuous_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.continuous_defect
/--
info: 'NullPenrose.ShearedFit.RN.defect_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.defect_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.defect_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.defect_zero
/--
info: 'NullPenrose.ShearedFit.RN.integral_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.integral_defect
/--
info: 'NullPenrose.ShearedFit.RN.measured_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.measured_balance
/--
info: 'NullPenrose.ShearedFit.RN.observed.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.observed.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.observed_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.observed_eq
/--
info: 'NullPenrose.ShearedFit.RN.pressure.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.pressure.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.pressure_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.pressure_integrable
/--
info: 'NullPenrose.ShearedFit.RN.pressure_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.pressure_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.round_of_surplus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.round_of_surplus
/--
info: 'NullPenrose.ShearedFit.RN.surcharge.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.surcharge.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.surcharge_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.surcharge_integrable
/--
info: 'NullPenrose.ShearedFit.RN.surplus.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.surplus.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.surplus_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.surplus_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.equality_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.equality_iff
/--
info: 'NullPenrose.ShearedFit.RN.charged_equality_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.charged_equality_iff
/--
info: 'NullPenrose.ShearedFit.RN.equality_alternative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.equality_alternative
/--
info: 'NullPenrose.ShearedFit.RN.round_of_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.round_of_equality
/--
info: 'NullPenrose.ShearedFit.RN.charged_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.charged_energy
/--
info: 'NullPenrose.ShearedFit.RN.chargedsharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.chargedsharp
/--
info: 'NullPenrose.ShearedFit.RN.Layer.infimum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.infimum
/--
info: 'NullPenrose.ShearedFit.RN.Layer.infimum_attained_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.infimum_attained_iff
/--
info: 'NullPenrose.ShearedFit.RN.Layer.range_contains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.range_contains
/--
info: 'NullPenrose.ShearedFit.RN.Layer.range_oriented' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.range_oriented
/--
info: 'NullPenrose.ShearedFit.RN.Layer.strict_below_extremality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.strict_below_extremality
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.totalCharge.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.totalCharge.eq_1
/--
info: 'NullPenrose.Characteristic.Momentum.Regular.clipped_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Regular.clipped_deriv
/--
info: 'NullPenrose.Characteristic.Momentum.clipped_stokes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.clipped_stokes
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.angular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.angular
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.continuous
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.cost
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.exterior_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.exterior_continuous
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.exterior_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.exterior_level
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.exterior_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.exterior_measurable
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.exterior_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.exterior_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.exterior_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.exterior_prod
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.level_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.level_cost
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.outside
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.price_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.price_eq
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.price_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.price_level
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.price_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.price_prod
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.price_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.price_split
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.price_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.price_swap
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.price_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.price_zero
/--
info: 'NullPenrose.ShearedFit.RN.Current.T_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.T_cont
/--
info: 'NullPenrose.ShearedFit.RN.Current.e.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.e.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Current.exterior.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.exterior.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Current.exterior_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.exterior_indicator
/--
info: 'NullPenrose.ShearedFit.RN.Current.exterior_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.exterior_integral
/--
info: 'NullPenrose.ShearedFit.RN.Current.price.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.price.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Current.price_restart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.price_restart
/--
info: 'NullPenrose.ShearedFit.RN.Current.price_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.price_translate
/--
info: 'NullPenrose.ShearedFit.RN.Current.u_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.u_cont
/--
info: 'NullPenrose.Restart.derivative_clipped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Restart.derivative_clipped
/--
info: 'NullPenrose.Restart.derivative_clipped_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Restart.derivative_clipped_full
/--
info: 'NullPenrose.Restart.smooth_clipped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Restart.smooth_clipped
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.mk.congr_simp
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.rδ''.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.rδ''.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.acceleration.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.acceleration.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.acceleration_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.acceleration_outer
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.acceleration_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.acceleration_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.correction.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.correction.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.correction_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.correction_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.correction_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.correction_zero
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.density.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.density.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.density_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.density_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.density_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.density_outer
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.density_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.density_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.ha
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.hab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.hab
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.hδ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.hδ
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.positive.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.positive.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.positive_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.positive_eq
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.positive_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.positive_pos
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.positive_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.positive_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.radius.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.radius.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.radius_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.radius_eq
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.radius_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.radius_outer
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.radius_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.radius_pos
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.radius_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.radius_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.radius_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.radius_zero
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.speed.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.speed.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.speed_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.speed_outer
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.speed_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.speed_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.convex_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.convex_primitive
/--
info: 'NullPenrose.ShearedFit.RN.Layer.cutoff.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.cutoff.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.derivative
/--
info: 'NullPenrose.ShearedFit.RN.Layer.primitive.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.primitive.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.primitive_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.primitive_le
/--
info: 'NullPenrose.ShearedFit.RN.Layer.primitive_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.primitive_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Layer.primitive_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.primitive_pos
/--
info: 'NullPenrose.ShearedFit.RN.Layer.primitive_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.primitive_zero
/--
info: 'NullPenrose.ShearedFit.RN.Layer.ratio.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.ratio.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.ratio_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.ratio_eq
/--
info: 'NullPenrose.ShearedFit.RN.Layer.ratio_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.ratio_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.ratio_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.ratio_zero
/--
info: 'NullPenrose.ShearedFit.RN.Layer.smooth_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.smooth_primitive
/--
info: 'NullPenrose.ShearedFit.RN.Layer.smooth_χ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.smooth_χ
/--
info: 'NullPenrose.ShearedFit.RN.Layer.smooth_χ'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.smooth_χ'
/--
info: 'NullPenrose.ShearedFit.RN.Layer.smooth_χ''' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.smooth_χ''
/--
info: 'NullPenrose.ShearedFit.RN.Layer.χ''_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.χ''_zero
/--
info: 'NullPenrose.ShearedFit.RN.Layer.χ'_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.χ'_zero
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.discarded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.discarded
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.electric_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.electric_flux
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.electric_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.electric_sq
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.flux
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.optimized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.optimized
/--
info: 'NullPenrose.ShearedFit.RN.Current.Electric.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Electric.bound
/--
info: 'NullPenrose.ShearedFit.RN.Current.Electric.conserved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Electric.conserved
/--
info: 'NullPenrose.ShearedFit.RN.Current.Electric.dominated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Electric.dominated
/--
info: 'NullPenrose.ShearedFit.RN.Current.Electric.measurable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Electric.measurable
/--
info: 'NullPenrose.ShearedFit.RN.area_le_rms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.area_le_rms
/--
info: 'NullPenrose.ShearedFit.RN.area_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.area_sq
/--
info: 'NullPenrose.ShearedFit.RN.intercept_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.intercept_integrable
/--
info: 'NullPenrose.ShearedFit.RN.intercept_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.intercept_pos
/--
info: 'NullPenrose.ShearedFit.RN.intercept_power' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.intercept_power
/--
info: 'NullPenrose.ShearedFit.RN.radius_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.radius_bound
/--
info: 'NullPenrose.ShearedFit.RN.radius_sq_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.radius_sq_cont
/--
info: 'NullPenrose.ShearedFit.RN.radius_sq_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.radius_sq_integrable
/--
info: 'NullPenrose.ShearedFit.RN.rms_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.rms_pos
/--
info: 'NullPenrose.ShearedFit.RN.rms_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.rms_square
/--
info: 'NullPenrose.ShearedFit.RN.Kernel.capped.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Kernel.capped.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Window.confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.confined
/--
info: 'NullPenrose.ShearedFit.RN.Window.correction.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.correction.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Window.correction_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.correction_max
/--
info: 'NullPenrose.ShearedFit.RN.Window.curlSource.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.curlSource.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Window.divSource.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.divSource.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Window.mean_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.mean_eq
/--
info: 'NullPenrose.ShearedFit.RN.Window.scale_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.scale_eq
/--
info: 'NullPenrose.ShearedFit.RN.Window.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.solution
/--
info: 'NullPenrose.ShearedFit.RN.exists_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.exists_solution
/--
info: 'NullPenrose.ShearedFit.RN.large_delay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.large_delay
/--
info: 'NullPenrose.ShearedFit.RN.large_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.large_scale
/--
info: 'NullPenrose.ShearedFit.RN.Window.arg.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.arg.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Window.bochner_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.bochner_bound
/--
info: 'NullPenrose.ShearedFit.RN.Window.correction_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.correction_bound
/--
info: 'NullPenrose.ShearedFit.RN.Window.correction_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.correction_eq
/--
info: 'NullPenrose.ShearedFit.RN.Window.correction_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.correction_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Window.curl_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.curl_bound
/--
info: 'NullPenrose.ShearedFit.RN.Window.curl_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.curl_eq
/--
info: 'NullPenrose.ShearedFit.RN.Window.curl_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.curl_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Window.div_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.div_bound
/--
info: 'NullPenrose.ShearedFit.RN.Window.div_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.div_eq
/--
info: 'NullPenrose.ShearedFit.RN.Window.div_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.div_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Window.field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.field
/--
info: 'NullPenrose.ShearedFit.RN.Window.maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.maximum
/--
info: 'NullPenrose.ShearedFit.RN.Cap.damp.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.damp.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Cap.damp_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.damp_cont
/--
info: 'NullPenrose.ShearedFit.RN.Cap.damp_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.damp_deriv
/--
info: 'NullPenrose.ShearedFit.RN.Cap.damp_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.damp_length
/--
info: 'NullPenrose.ShearedFit.RN.Cap.damp_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.damp_low
/--
info: 'NullPenrose.ShearedFit.RN.Cap.damp_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.damp_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Cap.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.gap
/--
info: 'NullPenrose.ShearedFit.RN.Cap.high' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.high
/--
info: 'NullPenrose.ShearedFit.RN.Cap.intercept.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.intercept.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Cap.intercept_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.intercept_bound
/--
info: 'NullPenrose.ShearedFit.RN.Cap.intercept_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.intercept_cont
/--
info: 'NullPenrose.ShearedFit.RN.Cap.intercept_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.intercept_eq
/--
info: 'NullPenrose.ShearedFit.RN.Cap.intercept_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.intercept_le
/--
info: 'NullPenrose.ShearedFit.RN.Cap.intercept_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.intercept_orth
/--
info: 'NullPenrose.ShearedFit.RN.Cap.intercept_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.intercept_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Cap.inverse.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.inverse.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Cap.inverse_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.inverse_anti
/--
info: 'NullPenrose.ShearedFit.RN.Cap.inverse_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.inverse_cont
/--
info: 'NullPenrose.ShearedFit.RN.Cap.inverse_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.inverse_eq
/--
info: 'NullPenrose.ShearedFit.RN.Cap.inverse_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.inverse_lower
/--
info: 'NullPenrose.ShearedFit.RN.Cap.inverse_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.inverse_orth
/--
info: 'NullPenrose.ShearedFit.RN.Cap.inverse_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.inverse_pos
/--
info: 'NullPenrose.ShearedFit.RN.Cap.inverse_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.inverse_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Cap.inverse_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.inverse_upper
/--
info: 'NullPenrose.ShearedFit.RN.Cap.le_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.le_self
/--
info: 'NullPenrose.ShearedFit.RN.Cap.le_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.le_top
/--
info: 'NullPenrose.ShearedFit.RN.Cap.low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.low
/--
info: 'NullPenrose.ShearedFit.RN.Cap.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.Cap.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.Cap.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.Cap.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.mono
/--
info: 'NullPenrose.ShearedFit.RN.Cap.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Cap.pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.pos
/--
info: 'NullPenrose.ShearedFit.RN.Cap.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.positive
/--
info: 'NullPenrose.ShearedFit.RN.Cap.ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.ratio
/--
info: 'NullPenrose.ShearedFit.RN.Cap.ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.ratio_le
/--
info: 'NullPenrose.ShearedFit.RN.Cap.scalar_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.scalar_orth
/--
info: 'NullPenrose.ShearedFit.RN.Cap.scalar_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.scalar_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Cap.scale.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.scale.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Cap.scale_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.scale_low
/--
info: 'NullPenrose.ShearedFit.RN.Cap.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.scale_pos
/--
info: 'NullPenrose.ShearedFit.RN.Cap.scale_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.scale_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Cap.scale_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.scale_sq
/--
info: 'NullPenrose.ShearedFit.RN.Cap.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.smooth
/--
info: 'NullPenrose.ShearedFit.RN.Cap.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.sub
/--
info: 'NullPenrose.ShearedFit.RN.Cap.subcritical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.subcritical
/--
info: 'NullPenrose.ShearedFit.RN.Cap.weight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.weight.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Cap.weight_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.weight_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Cap.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cap.zero
/--
info: 'NullPenrose.ShearedFit.RN.Kernel.capped_angular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Kernel.capped_angular
/--
info: 'NullPenrose.ShearedFit.RN.Kernel.capped_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Kernel.capped_bound
/--
info: 'NullPenrose.ShearedFit.RN.Kernel.capped_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Kernel.capped_cont
/--
info: 'NullPenrose.ShearedFit.RN.Kernel.capped_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Kernel.capped_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Lker.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Lker.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Window.a_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.a_cont
/--
info: 'NullPenrose.ShearedFit.RN.Window.arg_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.arg_cont
/--
info: 'NullPenrose.ShearedFit.RN.Window.avg_inv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.avg_inv_le
/--
info: 'NullPenrose.ShearedFit.RN.Window.avg_inv_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.avg_inv_pos
/--
info: 'NullPenrose.ShearedFit.RN.Window.balance.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.balance.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Window.balance_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.balance_bound
/--
info: 'NullPenrose.ShearedFit.RN.Window.balance_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.balance_cont
/--
info: 'NullPenrose.ShearedFit.RN.Window.balance_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.balance_mean
/--
info: 'NullPenrose.ShearedFit.RN.Window.centered.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.centered.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Window.centered_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.centered_bound
/--
info: 'NullPenrose.ShearedFit.RN.Window.centered_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.centered_cont
/--
info: 'NullPenrose.ShearedFit.RN.Window.centered_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.centered_mean
/--
info: 'NullPenrose.ShearedFit.RN.Window.clamp.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.clamp.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Window.clamp_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.clamp_cont
/--
info: 'NullPenrose.ShearedFit.RN.Window.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.fixed
/--
info: 'NullPenrose.ShearedFit.RN.Window.high' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.high
/--
info: 'NullPenrose.ShearedFit.RN.Window.inv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.inv_apply
/--
info: 'NullPenrose.ShearedFit.RN.Window.inv_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.inv_bound
/--
info: 'NullPenrose.ShearedFit.RN.Window.inv_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.inv_pos
/--
info: 'NullPenrose.ShearedFit.RN.Window.low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.low
/--
info: 'NullPenrose.ShearedFit.RN.Window.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.lower
/--
info: 'NullPenrose.ShearedFit.RN.Window.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.Window.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.Window.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.Window.pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.pos
/--
info: 'NullPenrose.ShearedFit.RN.Window.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.positive
/--
info: 'NullPenrose.ShearedFit.RN.Window.range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.range
/--
info: 'NullPenrose.ShearedFit.RN.Window.shift.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.shift.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Window.shift_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.shift_avg
/--
info: 'NullPenrose.ShearedFit.RN.Window.shift_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.shift_cont
/--
info: 'NullPenrose.ShearedFit.RN.Window.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.smooth
/--
info: 'NullPenrose.ShearedFit.RN.Window.sources.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.sources.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Window.sources_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.sources_bounded
/--
info: 'NullPenrose.ShearedFit.RN.Window.sources_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.sources_cont
/--
info: 'NullPenrose.ShearedFit.RN.Window.sources_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.sources_mean
/--
info: 'NullPenrose.ShearedFit.RN.Window.start_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.start_apply
/--
info: 'NullPenrose.ShearedFit.RN.Window.start_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.start_mean
/--
info: 'NullPenrose.ShearedFit.RN.Window.time_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.time_apply
/--
info: 'NullPenrose.ShearedFit.RN.Window.time_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.time_bound
/--
info: 'NullPenrose.ShearedFit.RN.Window.top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.top
/--
info: 'NullPenrose.ShearedFit.RN.Window.update_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.update_cont
/--
info: 'NullPenrose.ShearedFit.RN.Window.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.upper
/--
info: 'NullPenrose.ShearedFit.RN.Window.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.valid
/--
info: 'NullPenrose.ShearedFit.RN.Window.values_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.values_apply
/--
info: 'NullPenrose.ShearedFit.RN.Window.values_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Window.values_bound
/--
info: 'NullPenrose.ShearedFit.RN.mean_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.mean_pos
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.at_join' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.at_join
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.beyond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.beyond
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.exterior
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.exterior_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.exterior_second
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.lapse.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.lapse.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.lapse_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.lapse_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.lapse_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.lapse_zero
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.layer_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.layer_integral
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.mass.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.mass.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.positive_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.positive_derivative
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.source.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.source.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.source_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.source_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.speed_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.speed_derivative
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.speed_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.speed_pos
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.total.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.total.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.total_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.total_derivative
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.total_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.total_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.transverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.transverse
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.transverse_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.transverse_derivative
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.obs.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.obs.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.charge
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.current_star_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.current_star_zero
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.current_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.current_zero
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.electric_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.electric_density
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.equations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.equations
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.exact_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.exact_equality
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.exact_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.exact_radial
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.field.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.field.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.flat_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.flat_energy
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.graph_electric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.graph_electric
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.graph_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.graph_flux
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.graph_magnetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.graph_magnetic
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.magnetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.magnetic
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.observation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.observation
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.residual_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.residual_zero
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.split
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.star_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.star_zero
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.surcharge_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.surcharge_eq
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.volume_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.volume_term
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Q.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Q.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.magneticCharge.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.magneticCharge.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.matterDEC.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.matterDEC.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.mk.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.normSq.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.normSq.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.remainingJ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.remainingJ.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.angular_measurement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.angular_measurement
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.areaRadius.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.areaRadius.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.areaRadius_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.areaRadius_eq
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.area_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.area_ratio
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.cut_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.cut_constant
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.cut_dipole' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.cut_dipole
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.cut_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.cut_energy
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.electricCharge.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.electricCharge.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.electric_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.electric_cuts
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.expansion_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.expansion_strict
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.initial_area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.initial_area
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.initial_speed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.initial_speed
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.magneticCharge.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.magneticCharge.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.magnetic_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.magnetic_cuts
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.strict_focusing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.strict_focusing
/--
info: 'NullPenrose.ShearedFit.RN.Layer.dipole_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.dipole_const
/--
info: 'NullPenrose.ShearedFit.RN.Layer.point_label' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.point_label
/--
info: 'NullPenrose.ShearedFit.RN.Layer.point_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.point_level
/--
info: 'NullPenrose.ShearedFit.RN.Layer.sign_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.sign_sq
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.C_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.C_eq
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.D.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.D.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.D_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.D_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.area
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.axes_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.axes_id
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.cost_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.cost_eq
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.coulomb.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.coulomb.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.coulomb_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.coulomb_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.jet_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.jet_zero
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.momentum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.momentum
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.outer_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.outer_zero
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.ray.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.ray.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.ray_E' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.ray_E
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.ray_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.ray_r
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.realization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.realization
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.trace_zero
/--
info: 'NullPenrose.ShearedFit.RN.Layer.attainable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.attainable
/--
info: 'NullPenrose.ShearedFit.RN.Layer.sequence_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.sequence_tendsto
/--
info: 'NullPenrose.ShearedFit.RN.Layer.sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.sharpness
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.F.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.F.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.dominant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.dominant
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.exterior_electrovac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.exterior_electrovac
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.field_components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.field_components
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.focus_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.focus_expansion
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.g.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.g.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.lorentzian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.lorentzian
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.marginal
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.matter.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.matter.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.matter_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.matter_row
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.maxwell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.maxwell
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.mixed
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.normal_electric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.normal_electric
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.positive_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.positive_second
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.profile.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.profile.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.radius_eq_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.radius_eq_sky
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.tangential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.tangential
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.tidal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.tidal
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.transverse_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.transverse_expansion
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.angular.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.angular.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.mk.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.radialPart.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.radialPart.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Current.imInsert.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.imInsert.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Current.insert.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.insert.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Current.reInsert.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.reInsert.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Term.corr.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.corr.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Term.dens_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.dens_integrable
/--
info: 'NullPenrose.ShearedFit.RN.Term.first.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.first.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Term.matched_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.matched_sum
/--
info: 'NullPenrose.ShearedFit.RN.Term.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.mk.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.Term.second.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.second.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.Tm_im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.Tm_im
/--
info: 'NullPenrose.ShearedFit.RN.Test.Tm_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.Tm_re
/--
info: 'NullPenrose.ShearedFit.RN.Test.arg_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.arg_eq
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam_expansion
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam_moment
/--
info: 'NullPenrose.ShearedFit.RN.Test.combine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.combine
/--
info: 'NullPenrose.ShearedFit.RN.Test.cross_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.cross_eq
/--
info: 'NullPenrose.ShearedFit.RN.Test.im_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.im_entry
/--
info: 'NullPenrose.ShearedFit.RN.Test.shift_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.shift_lt
/--
info: 'NullPenrose.ShearedFit.RN.Test.trace_dens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.trace_dens
/--
info: 'NullPenrose.ShearedFit.RN.Test.trace_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.trace_sum
/--
info: 'NullPenrose.ShearedFit.RN.Test.twist_dens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.twist_dens
/--
info: 'NullPenrose.ShearedFit.RN.Test.twist_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.twist_sum
/--
info: 'NullPenrose.ShearedFit.RN.Test.xerr.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.xerr.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.xerr_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.xerr_eq
/--
info: 'NullPenrose.ShearedFit.RN.Test.xerr_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.xerr_int
/--
info: 'NullPenrose.ShearedFit.RN.Test.yerr.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.yerr.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.yerr_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.yerr_eq
/--
info: 'NullPenrose.ShearedFit.RN.Test.yerr_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.yerr_int
/--
info: 'NullPenrose.ShearedFit.RN.fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.fit
/--
info: 'NullPenrose.ShearedFit.RN.imTerm.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.imTerm.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.reTerm.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.reTerm.congr_simp
/--
info: 'NullPenrose.AdaptedFrame.ψ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.AdaptedFrame.ψ.eq_1
/--
info: 'NullPenrose.RoundRay.roundShear.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.roundShear.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.axesTrial.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.axesTrial.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.axes_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.axes_angle
/--
info: 'NullPenrose.ShearedFit.RN.axes_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.axes_col
/--
info: 'NullPenrose.ShearedFit.RN.axes_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.axes_flux
/--
info: 'NullPenrose.ShearedFit.RN.axes_frame_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.axes_frame_eq
/--
info: 'NullPenrose.ShearedFit.RN.axes_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.axes_matrix
/--
info: 'NullPenrose.ShearedFit.RN.axes_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.axes_mixed
/--
info: 'NullPenrose.ShearedFit.RN.axes_optical_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.axes_optical_eq
/--
info: 'NullPenrose.ShearedFit.RN.axes_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.axes_outer
/--
info: 'NullPenrose.ShearedFit.RN.axes_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.axes_slope
/--
info: 'NullPenrose.ShearedFit.RN.axes_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.axes_vec
/--
info: 'NullPenrose.ShearedFit.RN.axes_w' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.axes_w
/--
info: 'NullPenrose.ShearedFit.RN.before.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.before.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.col.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.col.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.col_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.col_translate
/--
info: 'NullPenrose.ShearedFit.RN.flux.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.flux.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.flux_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.flux_continuous
/--
info: 'NullPenrose.ShearedFit.RN.flux_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.flux_deriv
/--
info: 'NullPenrose.ShearedFit.RN.flux_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.flux_translate
/--
info: 'NullPenrose.ShearedFit.RN.mixed.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.mixed.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.mixed_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.mixed_translate
/--
info: 'NullPenrose.ShearedFit.RN.shift_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.shift_derivative
/--
info: 'NullPenrose.ShearedFit.RN.total.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.total.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.total_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.total_translate
/--
info: 'NullPenrose.ShearedFit.RN.translated.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.translated.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.translated_coframe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.translated_coframe
/--
info: 'NullPenrose.ShearedFit.RN.translated_components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.translated_components
/--
info: 'NullPenrose.ShearedFit.RN.translated_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.translated_expansion
/--
info: 'NullPenrose.ShearedFit.RN.translated_focus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.translated_focus
/--
info: 'NullPenrose.ShearedFit.RN.translated_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.translated_graph
/--
info: 'NullPenrose.ShearedFit.RN.translated_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.translated_inner
/--
info: 'NullPenrose.ShearedFit.RN.translated_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.translated_ne
/--
info: 'NullPenrose.ShearedFit.RN.translated_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.translated_outer
/--
info: 'NullPenrose.ShearedFit.RN.translated_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.translated_radius
/--
info: 'NullPenrose.ShearedFit.RN.translated_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.translated_u
/--
info: 'NullPenrose.ShearedFit.RN.translated_α₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.translated_α₂
/--
info: 'NullPenrose.ShearedFit.RN.translated_β₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.translated_β₂
/--
info: 'NullPenrose.ShearedFit.RN.w.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.w.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.w_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.w_limit
/--
info: 'NullPenrose.ShearedFit.RN.w_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.w_translate
/--
info: 'NullPenrose.ShearedFit.Trial.angle.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Trial.angle.eq_1
/--
info: 'NullPenrose.ShearedFit.Trial.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Trial.mk.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_ae
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_cases
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_eq
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_eq_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_eq_flat
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_inner
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_integrable
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_level
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_level_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_level_integrable
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_measurable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_measurable
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_outer
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_prod
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_prod_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_prod_zero
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_restart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_restart
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_sky
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_swap
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_translate
/--
info: 'NullPenrose.ShearedFit.RN.emptyPrice_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.emptyPrice_zero
/--
info: 'NullPenrose.ShearedFit.RN.innerPrice_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.innerPrice_continuous
/--
info: 'NullPenrose.ShearedFit.RN.innerPrice_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.innerPrice_eq
/--
info: 'NullPenrose.ShearedFit.RN.integrable_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.integrable_split
/--
info: 'NullPenrose.ShearedFit.RN.kinetic.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.kinetic.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.outerPrice_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.outerPrice_continuous
/--
info: 'NullPenrose.ShearedFit.RN.radialShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.radialShift
/--
info: 'NullPenrose.ShearedFit.RN.volume.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.volume.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Radial.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.cost
/--
info: 'NullPenrose.ShearedFit.RN.Radial.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.cross
/--
info: 'NullPenrose.ShearedFit.RN.Radial.current' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.current
/--
info: 'NullPenrose.ShearedFit.RN.Radial.equality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.equality
/--
info: 'NullPenrose.ShearedFit.RN.Radial.metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.metric
/--
info: 'NullPenrose.ShearedFit.RN.Radial.observation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.observation
/--
info: 'NullPenrose.ShearedFit.RN.Radial.outer_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.outer_cost
/--
info: 'NullPenrose.ShearedFit.RN.Radial.pressure_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.pressure_formula
/--
info: 'NullPenrose.ShearedFit.RN.Radial.ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.ray
/--
info: 'NullPenrose.ShearedFit.RN.Radial.scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.scaled
/--
info: 'NullPenrose.ShearedFit.RN.Radial.theta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.theta
/--
info: 'NullPenrose.ShearedFit.RN.Radial.vacuum_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.vacuum_radial
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.Z_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.Z_zero
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.aspect.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.aspect.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.aspect_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.aspect_eq
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.divergence_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.divergence_zero
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.electric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.electric
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.gauss_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.gauss_eq
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.norm_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.norm_zero
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.sectional_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.sectional_eq
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Z.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Z.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.angles.eq_1' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.angles.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.gauss.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.gauss.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.normalConnection.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.normalConnection.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.sectional.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.sectional.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.coverage
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.field_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.field_pullback
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.globalField.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.globalField.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.globalMetric.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.globalMetric.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.metric_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.metric_pullback
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.chart.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.chart.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.chart_coords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.chart_coords
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.chart_patch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.chart_patch
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.chart_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.chart_smooth
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.coords.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.coords.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.coords_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.coords_chart
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.coords_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.coords_smooth
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.covered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.covered
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.line.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.line.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.line_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.line_component
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.line_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.line_derivative
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.line_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.line_eq
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.line_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.line_scale
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.orientation.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.orientation.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.orientation_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.orientation_eq
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.orientation_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.orientation_pos
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.patch.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.patch.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.patch_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.patch_open
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.push.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.push.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.push_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.push_dot
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.pushforward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.pushforward
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.scale_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.scale_identity
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.scale_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.scale_inverse
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.spherical_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.spherical_tangent
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.stereo.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.stereo.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.stereo_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.stereo_unit
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.variation.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.variation.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.σ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.σ.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.determinant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.determinant
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.dual
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.height.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.height.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.height_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.height_pos
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.height_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.height_smooth
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.metric.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.metric.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.metric_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.metric_smooth
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.pos
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.signature' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.signature
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.smooth_a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.smooth_a
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.smooth_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.smooth_r
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.volume
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.dualTable.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.dualTable.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.metricTable.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.metricTable.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.metricTable_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.metricTable_det
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.metricTable_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.metricTable_inv
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.minkowski.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.minkowski.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.minkowski_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.minkowski_pullback
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.orthonormal.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.orthonormal.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.orthonormal_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.orthonormal_det
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.scale_pos
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.scale_x' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.scale_x
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.scale_z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.scale_z
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.connection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.connection
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.constant_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.constant_derivative
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.height_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.height_derivative
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.metric_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.metric_derivative
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.temporal_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.temporal_derivative
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.u.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.u.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.u_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.u_ratio
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.w.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.w.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.christoffel.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.christoffel.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.connection_algebra' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.connection_algebra
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.gammaTable.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.gammaTable.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.gradientTable.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.gradientTable.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.pd.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.pd.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.field.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.field.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.field_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.field_dual
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.field_skew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.field_skew
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.field_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.field_smooth
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.maxwell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.maxwell
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.maxwell_stress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.maxwell_stress
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.closed_electric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.closed_electric
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.closed_magnetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.closed_magnetic
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.electricTable.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.electricTable.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.hodge.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.hodge.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.hodge_electric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.hodge_electric
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.magneticTable.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.magneticTable.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.raised.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.raised.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.raised_electric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.raised_electric
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.stress.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.stress.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.stress_electric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.stress_electric
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.affine
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.inward.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.inward.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.inward_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.inward_derivative
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.inward_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.inward_expansion
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.outgoing_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.outgoing_derivative
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.outgoing_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.outgoing_expansion
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.torsion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.torsion
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.umbilic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.umbilic
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.covariant.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.covariant.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.expansion.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.expansion.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.future_components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.future_components
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.generator.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.generator.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.metric_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.metric_pair
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.null_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.null_both
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.observer.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.observer.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.outgoing.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.outgoing.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.pair.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.pair.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.second.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.second.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.transverse.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.transverse.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.angular_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.angular_eq
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.divergenceTable.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.divergenceTable.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.divergence_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.divergence_eq
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.einstein_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.einstein_eq
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.gradient_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.gradient_eq
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.longitudinal.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.longitudinal.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.mixed.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.mixed.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.mixed_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.mixed_derivative
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.radialMixed.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.radialMixed.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.ricci_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.ricci_eq
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.scalar_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.scalar_eq
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.tangential.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.tangential.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.tidal.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.tidal.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.traceTable.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.traceTable.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Profile.w_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Profile.w_derivative
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.contraction.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.contraction.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.contraction_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.contraction_eq
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.divergence.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.divergence.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.einstein.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.einstein.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.gradient.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.gradient.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.logarithmic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.logarithmic
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.quadratic.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.quadratic.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.quadratic_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.quadratic_eq
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.ricci.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.ricci.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.scalar.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.scalar.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.spherical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.spherical
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.xx.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.xx.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.zz.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.zz.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.connection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.connection
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.electric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.electric
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.energy
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.equality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.equality
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.focus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.focus
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.magnetic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.magnetic
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.metric
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.mixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.mixed
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.pressure
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.radial
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.radiation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.radiation
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.radius
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.tail
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.theta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.ReissnerNordstrom.theta
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.density.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.density.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.electric_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.electric_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.radiation_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.radiation_zero
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.rigid
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.star.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.star.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.trace.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.trace.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.current.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.current.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.average_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.average_eq
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.connection_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.connection_zero
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.energy_eq
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.extend_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.extend_inner
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.extend_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.extend_sphere
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.flux_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.flux_fields
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.gap.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.gap.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.gap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.gap_eq
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.gap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.gap_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.gap_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.gap_zero
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.pressure_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.pressure_zero
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.radial
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.round_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.round_integral
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.round_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.round_lower
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.tail_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.tail_eq
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.tight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.tight
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.zero_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.zero_cases
/--
info: 'NullPenrose.ShearedFit.RN.Current.Coulomb.zero_of_sq_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Coulomb.zero_of_sq_P
/--
info: 'NullPenrose.ShearedFit.RN.Radial.connection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.connection
/--
info: 'NullPenrose.ShearedFit.RN.Radial.energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.energy
/--
info: 'NullPenrose.ShearedFit.RN.Radial.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.pressure
/--
info: 'NullPenrose.ShearedFit.RN.Radial.tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.tail
/--
info: 'NullPenrose.ShearedFit.RN.Radial.toRoundRadii' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Radial.toRoundRadii
/--
info: 'NullPenrose.ShearedFit.RN.ae_off_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.ae_off_finite
/--
info: 'NullPenrose.ShearedFit.RN.finite_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.finite_constant
/--
info: 'NullPenrose.ShearedFit.RN.finite_jump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.finite_jump
/--
info: 'NullPenrose.ShearedFit.RN.finite_nonincreasing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.finite_nonincreasing
/--
info: 'NullPenrose.ShearedFit.RN.finite_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.finite_remainder
/--
info: 'NullPenrose.ShearedFit.RN.finite_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.finite_segment
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.Dm_asym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.Dm_asym
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.M_asym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.M_asym
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.M_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.M_ratio
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.P_asym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.P_asym
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.bend.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.bend.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.bend_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.bend_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.r.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.r.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.r_asym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.r_asym
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.r_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.r_diff
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.r_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.r_ratio
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.slope.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.slope.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.slope_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.slope_cont
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.slope_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.slope_diff
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.slope_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.slope_ge
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.slope_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.slope_tends
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.tangent
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.u_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.u_pos
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.α_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.α_ratio
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.α₁_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.α₁_tends
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.β₁_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.β₁_tends
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.ρ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.ρ.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.ρ_asym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.ρ_asym
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.ρ_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.ρ_ratio
/--
info: 'NullPenrose.ShearedFit.RN.ofPM_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.ofPM_tends
/--
info: 'NullPenrose.ShearedFit.RN.scaled_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.scaled_limit
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.A.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.A.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.Dm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.Dm.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.M.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.M.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.M_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.M_det
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.P.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.P.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.W.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.W.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.at_break_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.at_break_ne
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.before' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.before
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.continuousOn_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.continuousOn_P
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.continuousOn_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.continuousOn_r
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.continuousOn_α' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.continuousOn_α
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.continuousOn_β' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.continuousOn_β
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.continuousOn_ρ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.continuousOn_ρ
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.finite
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.first
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.flux
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.hT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.hT
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.hasDerivAt_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.hasDerivAt_P
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.hasDerivAt_ρ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.hasDerivAt_ρ
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.hdet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.hdet
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.hj0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.hj0
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.hα' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.hα
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.hα₁c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.hα₁c
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.hβ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.hβ
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.past' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.past
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.r_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.r_pos
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.r_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.r_sq
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.second_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.second_off
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.start
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.trace
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.velocity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.velocity
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.α_lim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.α_lim
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.α_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.α_ne
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.α₁_lim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.α₁_lim
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.β_lim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.β_lim
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.β₁_lim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.β₁_lim
/--
info: 'NullPenrose.ShearedFit.RN.D3Ray.ρ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D3Ray.ρ_pos
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.closed
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.continuous_carried' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.continuous_carried
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.density_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.density_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.ds_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.ds_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.initial
/--
info: 'NullPenrose.ShearedFit.RN.Current.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.mk.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.A.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.A.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.B.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.B.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.H.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.H.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.conserved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.conserved
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.conserved_magnetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.conserved_magnetic
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.continuous_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.continuous_trace
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.coulomb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.coulomb
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.electric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.electric
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.electric_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.electric_le
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.ge.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.ge.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.gm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.gm.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.level_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.level_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.magnetic_level_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.magnetic_level_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.measurable_electric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.measurable_electric
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.outside_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.outside_energy
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.trace_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.electric_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.electric_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.magnetic_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.magnetic_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.matter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.matter
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.transformed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.transformed
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.after' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.after
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.before' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.before
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.cont
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.eqn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.eqn
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.finite_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.finite_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.interior_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.interior_cont
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.reg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.reg
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.slice
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.tangent
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.time
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Weight.cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Weight.cont
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Weight.deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Weight.deriv
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Weight.domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Weight.domain
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Weight.integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Weight.integrable
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Weight.reg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Weight.reg
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Weight.start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Weight.start
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Weight.tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Weight.tail
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.angular.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.angular.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.div_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.div_continuous
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.div_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.div_weighted
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.regular_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.regular_weighted
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.weighted.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.weighted.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.divergence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.divergence
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.ds.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.ds.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.pair_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.pair_derivative
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.push_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.push_C1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.push_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.push_y
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.pushed.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.pushed.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.split
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.tangent_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.tangent_pair
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.dominant_of_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.dominant_of_remaining
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.metric_quarter_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.metric_quarter_turn
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.total_dominant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.total_dominant
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.frame.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.frame.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.frame_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.frame_inj
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.frame_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.frame_linear
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.pair_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.pair_sq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.rotate.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.rotate.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_J
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_dec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_dec
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_norm
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_star
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_t' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_t
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.connection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.connection
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.delay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.delay
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.electric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.electric
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.energy
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.magnetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.magnetic
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.pressure
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.radial
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.radiation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.radiation
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.round
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.saturation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Dyonic.saturation
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.dyonic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.dyonic_iff
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.dyonic_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.dyonic_of_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Equations.dec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Equations.dec
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Equations.electric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Equations.electric
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Equations.magnetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Equations.magnetic
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.dominant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.dominant
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.electric_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.electric_flux
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.flux
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.hb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.hb
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.hp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.hp
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.ht' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.ht
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.magnetic_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.magnetic_flux
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.normSq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.normSq_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.project_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.project_star
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.raised' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.raised
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.residual_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.residual_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.smooth_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.smooth_star
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.tangent
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.RN_of_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.RN_of_fields
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.chargedFields_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.chargedFields_iff
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.charged_area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.charged_area
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.charged_delay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.charged_delay
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.charged_sheet_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.charged_sheet_iff
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.fields_of_RN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.fields_of_RN
/--
info: 'NullPenrose.ShearedFit.RN.Current.active.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.active.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Dominant.rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Dominant.rotate
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.active_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.active_det
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.angular_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.angular_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.angular_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.angular_tangent
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.current_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.current_tan
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.epsilon_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.epsilon_vec
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.vec_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.vec_wedge
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.gauss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.gauss
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.work_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.work_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Work.inside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Work.inside
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Work.outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Work.outside
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.charge_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.charge_bound
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.charged_sheet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.charged_sheet
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.active_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.active_pos
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.basis_project' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.basis_project
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.cone
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.laws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.laws
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.on_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.on_tail
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.rotated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.rotated
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.voltage_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.voltage_identities
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.work' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.work
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.interior.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.interior.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.continuous_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.continuous_div
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.continuous_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.continuous_graph
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.continuous_graphTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.continuous_graphTerm
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.gated_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.gated_bound
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.gated_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.gated_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.gated_reg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.gated_reg
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.gated_stokes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.gated_stokes
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.gated_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.gated_tendsto
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.integrable_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.integrable_level
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Flux.level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Flux.level
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.boundary.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.boundary.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.closedLevel.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.closedLevel.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.gate.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.gate.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.gate_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.gate_bound
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.gate_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.gate_integral
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.gate_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.gate_limit
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.gated.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.gated.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.onGraph.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.onGraph.eq_1
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.induced_DEC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.induced_DEC
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.induced_focus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.induced_focus
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.induced_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.induced_graph
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.induced_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.induced_metric
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.induced_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.induced_mixed
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.induced_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.induced_norm
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.induced_raised' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.induced_raised
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.induced_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.induced_star
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.induced_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.induced_volume
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.measured.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.measured.eq_1
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.charge.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.charge.eq_1
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.chargedAspect.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.chargedAspect.eq_1
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.div_electric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.div_electric
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.div_magnetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.div_magnetic
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.induced_aspect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.induced_aspect
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.induced_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.induced_charge
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.induced_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.induced_density
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.induced_electric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.induced_electric
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.induced_equations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.induced_equations
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.induced_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.induced_mean
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.induced_potential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.induced_potential
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.boost_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.boost_tail
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.boost_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.boost_threshold
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.continuous_measured' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.continuous_measured
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.continuous_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.continuous_tail
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.cost.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.cost.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.energy_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.intercept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.intercept
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.invariant_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.invariant_of_bound
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.pair_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.pair_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.threshold.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.threshold.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.threshold_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.threshold_pos
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.J.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.J.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.closed_electric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.closed_electric
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.closed_magnetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.closed_magnetic
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.cross_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.cross_map
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.div_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.div_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.frame_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.frame_push
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.frame_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.frame_star
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.push_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.push_cross
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.push_n' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.push_n
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.push_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.push_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.push_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.push_tan
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.star_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.star_push
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.turn_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.turn_J
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.cross
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.pressure_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.pressure_formula
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.scaled_pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.scaled_pressure
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.vacuum_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.vacuum_rest
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.coulombTrace.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.coulombTrace.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.coulombTrace_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.coulombTrace_deriv
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.coulombTrace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.coulombTrace_zero
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.condition_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.condition_iff
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.condition_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.condition_limit
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.drift_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.drift_wedge
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.electric_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.electric_pairing
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.magnetic_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.magnetic_pairing
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.connection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.connection
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.delay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.delay
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.electric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.electric
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.energy
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.magnetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.magnetic
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.pressure
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.radiation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.radiation
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.saturation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.Rest.saturation
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.boost_dyonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.boost_dyonic
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.charged_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.charged_pair
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.charged_pair_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.charged_pair_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.electric_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.electric_y
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.invariant_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.invariant_iff
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.magnetic_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.magnetic_y
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.radiation_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.radiation_y
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.carried.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.carried.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.field.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.field.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.charge_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.charge_linear
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.current_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.current_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.initial_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.initial_integrable
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.linear_current' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.linear_current
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.linear_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.linear_div
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.orient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.orient
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_H
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_charge
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_equations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_equations
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_magnetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.rotate_magnetic
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.total_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.total_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Field.trace_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Field.trace_linear
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Dominant.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Dominant.bound
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Dominant.energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Dominant.energy
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Dominant.excess_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Dominant.excess_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Dominant.null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Dominant.null
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.completed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.completed
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.matter.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.matter.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.nonnegative
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.residual.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.residual.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.split
/--
info: 'NullPenrose.ShearedFit.RN.remaining.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.remaining.eq_1
/--
info: 'NullPenrose.Characteristic.Momentum.Regular.leibniz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Regular.leibniz
/--
info: 'NullPenrose.Characteristic.Momentum.graphTerm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.graphTerm.eq_1
/--
info: 'NullPenrose.Characteristic.Momentum.stokes_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.stokes_graph
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.complete
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.condition_rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.condition_rotate
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.condition_tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.condition_tilt
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.cost_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.cost_identity
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.current_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.current_identity
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.dec_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.dec_transport
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.matJ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.matJ.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.pythagoras' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.pythagoras
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.transportCost.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.transportCost.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.boost_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.boost_H
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.boost_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.boost_charge
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.boost_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.boost_ge
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.boost_gm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.boost_gm
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.boost_magnetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.boost_magnetic
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.boost_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.boost_total
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.time
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.Gauge.trace_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.Gauge.trace_push
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.potential.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.potential.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.regular_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.regular_of_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.voltage_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.voltage_weight
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.φ_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.φ_regular
/--
info: 'NullPenrose.ShearedFit.RN.Test.φ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.φ.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.charge.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.charge.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.cofactor_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.cofactor_wedge
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.cross.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.cross.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.electric_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.electric_pair
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.focusing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.focusing
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.momentum.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.momentum.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.pair.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.pair.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.row_work' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.row_work
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.stress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.stress
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.wedge_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.wedge_eq
/--
info: 'NullPenrose.ShearedFit.RN.Maxwell.work_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Maxwell.work_eq
/--
info: 'NullPenrose.ShearedFit.RN.coupling.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.coupling.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.epsilon.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.epsilon.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.insertRow.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.insertRow.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.rowOne.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.rowOne.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.sq.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.sq.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.drift_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.drift_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.free.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.free.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.free_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.free_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.free_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.free_int
/--
info: 'NullPenrose.ShearedFit.RN.Test.angular_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.angular_eq
/--
info: 'NullPenrose.ShearedFit.RN.Test.angular_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.angular_inner
/--
info: 'NullPenrose.ShearedFit.RN.Test.angular_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.angular_int
/--
info: 'NullPenrose.ShearedFit.RN.Test.angular_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.angular_outer
/--
info: 'NullPenrose.ShearedFit.RN.Test.gap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.gap_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Test.inner_col_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.inner_col_cont
/--
info: 'NullPenrose.ShearedFit.RN.Test.radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.radial
/--
info: 'NullPenrose.ShearedFit.RN.Test.zEnd.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.zEnd.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.D.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.D_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D_eq
/--
info: 'NullPenrose.ShearedFit.RN.D_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D_pos
/--
info: 'NullPenrose.ShearedFit.RN.D_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.D_sq
/--
info: 'NullPenrose.ShearedFit.RN.Q_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Q_eq
/--
info: 'NullPenrose.ShearedFit.RN.Q_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Q_pos
/--
info: 'NullPenrose.ShearedFit.RN.Sub.coarse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.coarse
/--
info: 'NullPenrose.ShearedFit.RN.Sub.range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.range
/--
info: 'NullPenrose.ShearedFit.RN.Sub.ratio_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.ratio_lt
/--
info: 'NullPenrose.ShearedFit.RN.Sub.ratio_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.ratio_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.barrier.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.barrier.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.barrier_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.barrier_cont
/--
info: 'NullPenrose.ShearedFit.RN.barrier_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.barrier_le
/--
info: 'NullPenrose.ShearedFit.RN.barrier_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.barrier_le_one
/--
info: 'NullPenrose.ShearedFit.RN.barrier_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.barrier_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.collar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.collar
/--
info: 'NullPenrose.ShearedFit.RN.critical_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.critical_point
/--
info: 'NullPenrose.ShearedFit.RN.f_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.f_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.f_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.f_pos
/--
info: 'NullPenrose.ShearedFit.RN.factor.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.factor.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.factor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.factor_bounds
/--
info: 'NullPenrose.ShearedFit.RN.factor_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.factor_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.peak_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.peak_lower
/--
info: 'NullPenrose.ShearedFit.RN.peak_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.peak_pos
/--
info: 'NullPenrose.ShearedFit.RN.peak_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.peak_upper
/--
info: 'NullPenrose.ShearedFit.RN.speed.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.speed.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.speed_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.speed_pos
/--
info: 'NullPenrose.ShearedFit.RN.voltage_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.voltage_sq
/--
info: 'NullPenrose.ShearedFit.RN.Sub.K_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.K_cont
/--
info: 'NullPenrose.ShearedFit.RN.Sub.k_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.k_cont
/--
info: 'NullPenrose.ShearedFit.RN.Sub.k_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.k_eq
/--
info: 'NullPenrose.ShearedFit.RN.Sub.ratio_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.ratio_diff
/--
info: 'NullPenrose.ShearedFit.RN.Sub.shiftK_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.shiftK_cont
/--
info: 'NullPenrose.ShearedFit.RN.Sub.shiftY_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.shiftY_cont
/--
info: 'NullPenrose.ShearedFit.RN.Sub.slope_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.slope_diff
/--
info: 'NullPenrose.ShearedFit.RN.Sub.sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.sum_eq
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_dk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_dk
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_shiftK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_shiftK
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_shiftY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_shiftY
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_sum
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_ux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_ux
/--
info: 'NullPenrose.ShearedFit.RN.Sub.trace_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.trace_diff
/--
info: 'NullPenrose.ShearedFit.RN.Sub.x_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.x_diff
/--
info: 'NullPenrose.ShearedFit.RN.Sub.x_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.x_eq
/--
info: 'NullPenrose.ShearedFit.RN.baseX.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.baseX.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.baseY.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.baseY.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.shiftedK.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.shiftedK.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.shiftedY.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.shiftedY.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.slope.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.slope.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.tracePrimitive.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.tracePrimitive.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.xPrimitive.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.xPrimitive.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.h' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.h
/--
info: 'NullPenrose.ShearedFit.RN.Beam.hd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.hd
/--
info: 'NullPenrose.ShearedFit.RN.Beam.hi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.hi
/--
info: 'NullPenrose.ShearedFit.RN.Beam.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.Beam.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.Beam.C_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.C_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.G_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.G_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.K.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.K.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.M_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.M_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.M_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.M_tail
/--
info: 'NullPenrose.ShearedFit.RN.Beam.TX.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.TX.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.TY.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.TY.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.T_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.T_pos
/--
info: 'NullPenrose.ShearedFit.RN.Beam.insert_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.insert_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.l_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.l_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.srcB.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.srcB.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.srcB_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.srcB_int
/--
info: 'NullPenrose.ShearedFit.RN.Beam.srcX.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.srcX.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.srcX_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.srcX_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.srcX_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.srcX_int
/--
info: 'NullPenrose.ShearedFit.RN.Beam.srcY.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.srcY.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.srcY_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.srcY_int
/--
info: 'NullPenrose.ShearedFit.RN.Beam.u.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.u.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Λ_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Λ_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Ξ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Ξ.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Ξ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Ξ_zero
/--
info: 'NullPenrose.ShearedFit.RN.Beam.κ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.κ.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.TX_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.TX_eq
/--
info: 'NullPenrose.ShearedFit.RN.Test.TY_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.TY_eq
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam_M_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam_M_outer
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam_t_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam_t_outer
/--
info: 'NullPenrose.ShearedFit.RN.continuous_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.continuous_tail
/--
info: 'NullPenrose.ShearedFit.RN.finite_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.finite_correction
/--
info: 'NullPenrose.ShearedFit.RN.shifted.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.shifted.eq_1
