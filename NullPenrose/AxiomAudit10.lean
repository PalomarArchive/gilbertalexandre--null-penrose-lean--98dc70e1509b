module

public import NullPenrose.Characteristic.CoordinateExpansion
public import NullPenrose.Characteristic.CoordinateFuture
public import NullPenrose.Characteristic.CutAcceleration
public import NullPenrose.Characteristic.CutConnection
public import NullPenrose.Characteristic.CutFlux
public import NullPenrose.Characteristic.CutFrame
public import NullPenrose.Characteristic.CutGeometry
public import NullPenrose.Characteristic.CutMeasure
public import NullPenrose.Characteristic.CutPenrose
public import NullPenrose.Characteristic.CutPressure
public import NullPenrose.Characteristic.CutPush
public import NullPenrose.Characteristic.CutTrace
public import NullPenrose.Characteristic.GaugeArea
public import NullPenrose.Characteristic.GaugeMeasure
public import NullPenrose.Characteristic.GaugeSky
public import NullPenrose.Characteristic.MobiusFrame
public import NullPenrose.Characteristic.MobiusPrelude
public import NullPenrose.MaximalTrace
public import NullPenrose.Restart.LayerInvariant
public import NullPenrose.Restart.LayerRealized
public import NullPenrose.Restart.LayerScreen
public import NullPenrose.Restart.LayerSequence
public import NullPenrose.Restart.PulseAmplitude
public import NullPenrose.Restart.PulseBump
public import NullPenrose.Restart.PulseDerivatives
public import NullPenrose.Restart.PulseDivergence
public import NullPenrose.Restart.PulseExact
public import NullPenrose.Restart.PulsePotential
public import NullPenrose.Restart.PulseProfiles
public import NullPenrose.Restart.PulseRadius
public import NullPenrose.Restart.PulseReturn
public import NullPenrose.Restart.PulseSmooth
public import NullPenrose.Restart.SharpWitness
public import NullPenrose.ShearedComplete.AffineCross
public import NullPenrose.ShearedComplete.AffineCurvature
public import NullPenrose.ShearedComplete.AffineCut
public import NullPenrose.ShearedComplete.AffineDominant
public import NullPenrose.ShearedComplete.AffineMeasured
public import NullPenrose.ShearedComplete.AffineProfile
public import NullPenrose.ShearedComplete.AffineSharpness
public import NullPenrose.ShearedComplete.AffineSphere
public import NullPenrose.ShearedComplete.AffineSpin
public import NullPenrose.ShearedComplete.AxialDivergence
public import NullPenrose.ShearedComplete.D3Comparison
public import NullPenrose.ShearedComplete.D3Cone
public import NullPenrose.ShearedComplete.D3Equality
public import NullPenrose.ShearedComplete.D3Est
public import NullPenrose.ShearedComplete.D3Jacobi
public import NullPenrose.ShearedComplete.D3Layers
public import NullPenrose.ShearedComplete.D3Mean
public import NullPenrose.Uniformization.FGRadialLimit
public import NullPenrose.Uniformization.FGRadialPressure
public import NullPenrose.Uniformization.FGSchwarzschild
public import NullPenrose.Uniformization.FGSheetComparison
public import NullPenrose.Uniformization.FGStaticAtlas
public import NullPenrose.Uniformization.FGStaticBoundary
public import NullPenrose.Uniformization.FGStaticExpansion
public import NullPenrose.Uniformization.FGStaticExterior
public import NullPenrose.Uniformization.FGStaticIntrinsic
public import NullPenrose.Uniformization.FGStaticMatching
public import NullPenrose.Uniformization.FGStaticODE
public import NullPenrose.Uniformization.FGStaticPhysical
public import NullPenrose.Uniformization.FGStaticStrip
public import NullPenrose.Uniformization.FGStaticTraces
public import NullPenrose.Uniformization.FGStaticWitness
public import NullPenrose.Uniformization.FGTrajectory
public import NullPenrose.Uniformization.FGZeroCost
public import NullPenrose.Uniformization.SachsConstraints
public import NullPenrose.Uniformization.SachsCurvature
public import NullPenrose.Uniformization.SachsDerivative
public import NullPenrose.Uniformization.SachsDifferential
public import NullPenrose.Uniformization.SachsDominant
public import NullPenrose.Uniformization.SachsEinstein
public import NullPenrose.Uniformization.SachsForms
public import NullPenrose.Uniformization.SachsGauss
public import NullPenrose.Uniformization.SachsLorentz
public import NullPenrose.Uniformization.SachsLowered
public import NullPenrose.Uniformization.SachsMetric
public import NullPenrose.Uniformization.SachsMixed
public import NullPenrose.Uniformization.SachsPressure
public import NullPenrose.Uniformization.SachsProjection
public import NullPenrose.Uniformization.SachsRaychaudhuri
public import NullPenrose.Uniformization.SachsRegular
public import NullPenrose.Uniformization.SachsRicci
public import NullPenrose.Uniformization.SachsShape
public import NullPenrose.Uniformization.SachsSmooth
public import NullPenrose.Uniformization.SachsTangency
public import NullPenrose.Uniformization.SachsTrace
public import NullPenrose.Uniformization.SachsUpper
public import NullPenrose.Uniformization.SachsVariation
public import NullPenrose.Uniformization.SobolevContinuousGradient
public import NullPenrose.Uniformization.SobolevConvolution
public import NullPenrose.Uniformization.SobolevDistribution
public import NullPenrose.Uniformization.SobolevFrameCalculus
public import NullPenrose.Uniformization.SobolevHessian
public import NullPenrose.Uniformization.SobolevMatchedChart
public import NullPenrose.Uniformization.SobolevMatchedForm
public import NullPenrose.Uniformization.SobolevMatchedGauss
public import NullPenrose.Uniformization.SobolevMatchedMetric
public import NullPenrose.Uniformization.SobolevMatchedRegularity
public import NullPenrose.Uniformization.SobolevMollifier
public import NullPenrose.Uniformization.SobolevSachs
public import NullPenrose.Uniformization.SobolevSourceCurvature
public import NullPenrose.Uniformization.SobolevTargetCurvature
public import NullPenrose.Uniformization.SobolevTerminal
public import NullPenrose.Uniformization.SobolevTransportFrame
public import NullPenrose.Uniformization.SobolevWeakTransport

/-!
# Public axiom checks for NullPenrose, shard 10
-/

public section
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.gradient_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.gradient_limit
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.intercept_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.intercept_limit
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.pressure_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.pressure_limit
/--
info: 'NullPenrose.Uniformization.FG.Rest.cost_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.cost_le
/--
info: 'NullPenrose.Uniformization.FG.Rest.integral_limit_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.integral_limit_const
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.angular_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.angular_square
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.cross
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.divergence_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.divergence_zero
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.level_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.level_radius
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.pressure
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.pressureField_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.pressureField_derivative
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.scaled
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.trace_zero
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.boundary
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.penrose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.penrose
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.schwarzschild_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.schwarzschild_iff
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.schwarzschild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.schwarzschild
/--
info: 'NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.affine
/--
info: 'NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.current
/--
info: 'NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.delay_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.delay_limit
/--
info: 'NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.delay_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.delay_mono
/--
info: 'NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.energy
/--
info: 'NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.focusing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.focusing
/--
info: 'NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.metric
/--
info: 'NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.optical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.optical
/--
info: 'NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.pressure
/--
info: 'NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.radial
/--
info: 'NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.radius
/--
info: 'NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.sampled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.sampled
/--
info: 'NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.theta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.theta
/--
info: 'NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.times' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.times
/--
info: 'NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.torsion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.SchwarzschildLimit.torsion
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.rawLabels_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.rawLabels_comp
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.rawLabels_oriented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.rawLabels_oriented
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.mk.inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.mk.inj
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.mk.injEq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.positive
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.smooth
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.speed_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.speed_eq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.area
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.initialSlope_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.initialSlope_bound
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.initialSlope_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.initialSlope_deriv
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.initialSlope_reg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.initialSlope_reg
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.matter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.matter
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.metric
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.mk.inj
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.mk.injEq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.positive
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.positive_speed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.positive_speed
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.pressure
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.smooth
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.speed_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.speed_eq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.speed_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.speed_pos
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.speed_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.speed_smooth
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.torsion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.torsion
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.e_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.e_cont
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.initial
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.mk.inj
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.mk.injEq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.p_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.p_cont
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.radius.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.radius.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.radius_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.radius_cont
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.regular
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.tangent
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.w_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.w_cont
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.atlas_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.atlas_point
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.atlas_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.atlas_radius
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.classical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.classical
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.compact_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.compact_eq
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.mass
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.q_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.q_bound
/--
info: 'NullPenrose.Uniformization.FG.Static.id_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.id_positive
/--
info: 'NullPenrose.Uniformization.FG.LastCut.atCoefficient.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.atCoefficient.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.area
/--
info: 'NullPenrose.Uniformization.FG.Static.compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.compatible
/--
info: 'NullPenrose.Uniformization.FG.Static.dipole_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.dipole_eq
/--
info: 'NullPenrose.Uniformization.FG.Static.endpoint.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.endpoint.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.endpoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.endpoint_eq
/--
info: 'NullPenrose.Uniformization.FG.Static.endpoint_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.endpoint_gt
/--
info: 'NullPenrose.Uniformization.FG.Static.exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.exhaustion
/--
info: 'NullPenrose.Uniformization.FG.Static.exterior_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.exterior_mass
/--
info: 'NullPenrose.Uniformization.FG.Static.finite.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.finite.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.matching' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.matching
/--
info: 'NullPenrose.Uniformization.FG.Static.potential_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.potential_mass
/--
info: 'NullPenrose.Uniformization.FG.Static.radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.radial
/--
info: 'NullPenrose.Uniformization.FG.Static.reading_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.reading_limit
/--
info: 'NullPenrose.Uniformization.FG.Static.saturates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.saturates
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.angular_coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.angular_coefficient
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.dNe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.dNe
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.dReg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.dReg
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.d_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.d_second
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.qNe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.qNe
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.qReg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.qReg
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.q_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.q_jet
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.q_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.q_second
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.qdNe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.qdNe
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.speed_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.speed_jet
/--
info: 'NullPenrose.Uniformization.FG.Static.first_event' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.first_event
/--
info: 'NullPenrose.Uniformization.FG.Static.first_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.first_regular
/--
info: 'NullPenrose.Uniformization.FG.Data.IsNull.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.IsNull.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Data.tilt.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.tilt.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.boundary_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.boundary_value
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.d_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.d_smooth
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.data.congr_simp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.data.congr_simp
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.dz_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.dz_eq
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.d₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.d₀
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.gaa_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.gaa_mul
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.gtt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.gtt_eq
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.mixed_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.mixed_zero
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.null
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.potential.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.potential.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.potential_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.potential_eq
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.q_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.q_sq
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.radius.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.radius.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.radius_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.radius_deriv
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.radius_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.radius_limit
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.static_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.static_metric
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.tilt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.tilt_zero
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.mk.congr_simp
/--
info: 'NullPenrose.Uniformization.FG.Static.aligned_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.aligned_identity
/--
info: 'NullPenrose.Uniformization.FG.Static.clock.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.clock.congr_simp
/--
info: 'NullPenrose.Uniformization.FG.Static.gauge.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.gauge.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.intrinsic_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.intrinsic_witness
/--
info: 'NullPenrose.Uniformization.FG.Static.radial_axes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.radial_axes
/--
info: 'NullPenrose.Uniformization.FG.Static.radial_labels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.radial_labels
/--
info: 'NullPenrose.Uniformization.FG.Static.roundQ_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.roundQ_block
/--
info: 'NullPenrose.Uniformization.FG.Static.roundQ_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.roundQ_radius
/--
info: 'NullPenrose.Uniformization.FG.LastCut.affineConnection.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.affineConnection.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.affine_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.affine_zero
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.raw_pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.raw_pressure
/--
info: 'NullPenrose.Uniformization.FG.Static.affineBoost.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.affineBoost.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.boost_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.boost_normalized
/--
info: 'NullPenrose.Uniformization.FG.Static.boost_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.boost_positive
/--
info: 'NullPenrose.Uniformization.FG.Static.matched_strips' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.matched_strips
/--
info: 'NullPenrose.Uniformization.FG.Static.matching_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.matching_affine
/--
info: 'NullPenrose.Uniformization.FG.Static.pressure.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.pressure.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.strip.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.strip.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.D.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.D.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.D_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.D_smooth
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.D₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.D₀
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.evolution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.evolution
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.mk.inj
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.mk.injEq
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.ode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.ode
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.q₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.q₀
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.regular
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.smooth
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.time₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.time₀
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.valid
/--
info: 'NullPenrose.Uniformization.FG.Static.lapse.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.lapse.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.lapse_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.lapse_zero
/--
info: 'NullPenrose.Uniformization.FG.Static.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.solution
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.rawPg.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.rawPg.eq_1
/--
info: 'NullPenrose.ShearedFit.Tensor.dual.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Tensor.dual.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.branch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.branch
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.cross
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.delay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.delay
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.equality_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.equality_data
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.expansion
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.graph_connection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.graph_connection
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.graph_pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.graph_pressure
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.graph_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.graph_radius
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.physical.congr_simp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.physical.congr_simp
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.physical_area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.physical_area
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.pressure.congr_simp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.pressure.congr_simp
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.pressure_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.pressure_cont
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.pressure_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.pressure_formula
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.pressure_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.pressure_initial
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.pressure_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.pressure_nonneg
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.radial_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.radial_fields
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.ray_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.ray_radius
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.saturated
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.time
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.Jm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.Jm.eq_1
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.aC.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.aC.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.acceleration' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.acceleration
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.angular_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.angular_zero
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.area
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.beta_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.beta_zero
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.block_acceleration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.block_acceleration
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.block_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.block_metric
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.block_velocity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.block_velocity
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.current_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.current_zero
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.dominant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.dominant
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.focus_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.focus_zero
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.metric.congr_simp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.metric.congr_simp
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.metricField.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.metricField.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.smooth
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.split
/--
info: 'NullPenrose.Uniformization.FG.Static.Strip.velocity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Strip.velocity
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.Q_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.Q_eq
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.Z_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.Z_zero
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.fixed_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.fixed_eq
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.gaa_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.gaa_diff
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.normal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.normal_eq
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.pressure_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.pressure_eq
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.radial_daa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.radial_daa
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.shift_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.shift_zero
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.slice_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.slice_eq
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.squash_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.squash_eq
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.theta_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.theta_eq
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.time_daa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.time_daa
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.time_trace_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.time_trace_zero
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.timelike_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.timelike_eq
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.trace_eq
/--
info: 'NullPenrose.Uniformization.FG.Static.Solution.w_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.Solution.w_zero
/--
info: 'NullPenrose.ShearedFit.Physical.pairing.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Physical.pairing.eq_1
/--
info: 'NullPenrose.ShearedFit.Physical.shiftE.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Physical.shiftE.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Rest.Clock.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Clock.mk.congr_simp
/--
info: 'NullPenrose.Uniformization.FG.Static.clock.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.clock.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Static.observed_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.observed_radial
/--
info: 'NullPenrose.Uniformization.FG.Static.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Static.witness
/--
info: 'NullPenrose.Uniformization.FG.Flow.contDiffAt_superpose_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.contDiffAt_superpose_succ
/--
info: 'NullPenrose.Uniformization.FG.Flow.contracting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.contracting
/--
info: 'NullPenrose.Uniformization.FG.Flow.deriv_update' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.deriv_update
/--
info: 'NullPenrose.Uniformization.FG.Flow.extend_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.extend_cont
/--
info: 'NullPenrose.Uniformization.FG.Flow.hasFDerivAt_of_evaluations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.hasFDerivAt_of_evaluations
/--
info: 'NullPenrose.Uniformization.FG.Flow.integrand_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.integrand_cont
/--
info: 'NullPenrose.Uniformization.FG.Flow.iterate.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.iterate.congr_simp
/--
info: 'NullPenrose.Uniformization.FG.Flow.pointwise_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.pointwise_apply
/--
info: 'NullPenrose.Uniformization.FG.Flow.superpose_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.superpose_apply
/--
info: 'NullPenrose.Uniformization.FG.Flow.superpose_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.superpose_derivative
/--
info: 'NullPenrose.Uniformization.FG.Flow.update.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.update.congr_simp
/--
info: 'NullPenrose.Uniformization.FG.Flow.update_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.update_bound
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.radial_of_equality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.radial_of_equality
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.affine
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.energy
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.finite_connection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.finite_connection
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.initial_connection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.initial_connection
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.matter_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.matter_zero
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.pressure
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.pressure_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.pressure_zero
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.torsion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.torsion
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.weighted_connection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.weighted_connection
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.weighted_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.weighted_initial
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.cost.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.cost.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.radial_of_good' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.radial_of_good
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.zero_on_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.zero_on_ray
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Fields.curvature.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Fields.curvature.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Fields.div.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Fields.div.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Fields.divShear.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Fields.divShear.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Fields.square.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Fields.square.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.D_raised' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.D_raised
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.acceleration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.acceleration
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.connection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.connection
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.connection_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.connection_equation
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.derivative_kappa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.derivative_kappa
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.derivative_pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.derivative_pressure
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.derivative_w' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.derivative_w
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.divergence
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.incoming
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.induces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.induces
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.luminosity_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.luminosity_equation
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.metric
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.mixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.mixed
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.outgoing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.outgoing
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.pressure
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.raised' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.raised
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.regular
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.square
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.w_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.w_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.z_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.z_dot
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.liftForm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.liftForm_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.R.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.R.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.R_skew' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.R_skew
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_spatial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_spatial
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.projected_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.projected_move
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.radial_components' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.radial_components
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.bracket.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.bracket.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.bracket.eq_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.bracket.eq_2
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.correction.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.correction.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.correction.eq_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.correction.eq_2
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.project_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.project_D
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.line_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.line_deriv
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_add_left
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_add_middle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_add_middle
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_add_right
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_ellell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_ellell
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_horizontal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_horizontal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_smul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_smul_left
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_smul_middle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_smul_middle
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_smul_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_smul_right
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_w' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_w
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_N_angular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_N_angular
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_add
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_add'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_add'
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_angular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_angular
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_angular_N' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_angular_N
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_deriv
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_ell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_ell
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_ell'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_ell'
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_smul
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_smul'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_smul'
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.shift.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.shift.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.line.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.line.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.line_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.line_deriv
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.line_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.line_fst
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.line_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.line_zero
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Label.axis.inj' does not depend on any axioms
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Label.axis.inj
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Label.axis.injEq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Label.axis.injEq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Label.axis.sizeOf_spec' does not depend on any axioms
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Label.axis.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Label.inward.sizeOf_spec' does not depend on any axioms
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Label.inward.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Label.out.sizeOf_spec' does not depend on any axioms
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Label.out.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowerD_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowerD_const
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.metric_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.metric_deriv
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.frame.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.frame.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.frame.eq_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.frame.eq_2
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.frame.eq_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.frame.eq_3
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.frame_axis_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.frame_axis_deriv
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.frame_diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.frame_diff
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.frame_screen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.frame_screen
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.lowerD.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.lowerD.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.lowered.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.lowered.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.lowered_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.lowered_axis
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.lowered_out' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.lowered_out
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.total.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.total.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.total_arg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.total_arg
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.total_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.total_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.total_diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.total_diff
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.total_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.total_left
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.total_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.total_right
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Dominant.causal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Dominant.causal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Dominant.future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Dominant.future
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.current_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.current_norm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.current_null_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.current_null_pair
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.current_screen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.current_screen
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lift_screen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lift_screen
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.signs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.signs
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.transverse_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.transverse_nonneg
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.cone
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.current_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.current_pair
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.transverse_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.transverse_norm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.current.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.current.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.transverseCurrent.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.transverseCurrent.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.einstein_LN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.einstein_LN
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.incoming_curvature' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.incoming_curvature
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.incoming_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.incoming_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.pressure_differentiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.pressure_differentiable
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.pressure_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.pressure_radial
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.trace_incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.trace_incoming
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.divW.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.divW.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.einsteinLN.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.einsteinLN.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.nablaW.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.nablaW.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.squareW.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.squareW.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.N_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.N_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.co_K_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.co_K_left
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.co_K_middle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.co_K_middle
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lapse
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.n_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.n_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.pressure_K' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.pressure_K
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.projected_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.projected_metric
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.second_symmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.second_symmetric
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.shift
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.connection.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.connection.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.ell_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.ell_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.nonaffinity.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.nonaffinity.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.pressure.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.pressure.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.screen_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.screen_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.screen_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.screen_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.second.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.second.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.screen.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.screen.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.D_L' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.D_L
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.D_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.D_sphere
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.D_Γ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.D_Γ
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.L_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.L_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.action_L' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.action_L
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.double_angular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.double_angular
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.gauss_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.gauss_equation
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.intrinsic.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.intrinsic.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.intrinsicTerm.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.intrinsicTerm.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.projection_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.projection_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.kernel
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.nondegenerate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.nondegenerate
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.null' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.null
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.positive_screen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.positive_screen
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.screen_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.screen_tan
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.split
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.split_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.split_pair
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.symm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.tangent.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.tangent.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.frame_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.frame_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_acceleration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_acceleration
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_angular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_angular
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_in_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_in_swap
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_incoming
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_nn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_nn
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_oo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_oo
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_out_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_out_swap
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_outgoing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_outgoing
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_torsion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lowered_torsion
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.frame_inward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.frame_inward
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.frame_out' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.frame_out
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.lowered_kappa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.lowered_kappa
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.lowered_w' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.lowered_w
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.horizontal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.horizontal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.mk.inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.mk.inj
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.mk.injEq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.radial
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.restrict_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.restrict_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.N.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.N.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_N' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_N
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_N'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_N'
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_add
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_add'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_add'
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_angular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_angular
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_ell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_ell
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_ell'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_ell'
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_smul
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_smul'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.g_smul'
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.hForm.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.hForm.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.hForm_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.hForm_unit
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.mk.inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.mk.inj
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.mk.injEq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.n.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.n.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.null_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.null_pair
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.screenPart.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.screenPart.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.angular.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.angular.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.ell.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.ell.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.codazzi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.codazzi
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.double_out' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.double_out
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.mixed_generator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.mixed_generator
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.ricci_LA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.ricci_LA
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.tangent_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.tangent_action
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.trace_codazzi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.trace_codazzi
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.ricciLA.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.ricciLA.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.d.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Field.d.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Induces.acceleration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Induces.acceleration
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Induces.connection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Induces.connection
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Induces.coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Induces.coordinates
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Induces.identification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Induces.identification
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Induces.mass_aspect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Induces.mass_aspect
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Induces.metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Induces.metric
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Induces.pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Induces.pressure
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Induces.regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Induces.regular
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.co_christoffel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.co_christoffel
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.co_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.co_shift
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.co_shift'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.co_shift'
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.expansion
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.horizontal_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.horizontal_sum
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.screen_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.screen_sum
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.shiftTerm.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.shiftTerm.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.K_out' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.K_out
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.K_screen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.K_screen
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dg_out' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dg_out
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dg_screen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dg_screen
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dh_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dh_symm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.g_screen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.g_screen
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.hDot_projected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.hDot_projected
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.h_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.h_project
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.hDot.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.hDot.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.hDot_angular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.hDot_angular
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.hDot_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.hDot_basis
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.hDot_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.hDot_project
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.expansion_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.expansion_radial
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.nonaffinity_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.nonaffinity_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.outgoing_curvature' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.outgoing_curvature
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.ricci_LL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.ricci_LL
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.trace_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.trace_radial
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.delta.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.delta.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.delta.eq_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.delta.eq_2
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.nabla.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.nabla.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.ricciLL.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.ricciLL.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.collar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.collar
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.cut
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.metric
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.start
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.area' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.area
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.lapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.lapse
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.positive
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.radius
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.symmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.symmetric
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Valid.tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.co_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.co_metric
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.co_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.co_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.co_normal_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.co_normal_last
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.co_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.co_symm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.co_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.co_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.covariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.covariant
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.determinant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.determinant
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.inverse_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.inverse_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.normal_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.normal_last
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.positive
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.start
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.symm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.unit_area' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.RegularMetric.unit_area
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.co.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.co.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.DΓ_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.DΓ_first
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.deriv3_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.deriv3_first
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.deriv3_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.deriv3_symm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.gauss_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.gauss_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.intrinsic_delta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.intrinsic_delta
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.intrinsic_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.intrinsic_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.mixed_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.mixed_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.qInv_ricci' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.qInv_ricci
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.ricci_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.ricci_first
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.screen_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.screen_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.square_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.square_first
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.Γ_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.Γ_first
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.screenRic.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.screenRic.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.DB.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.DB.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.B_component' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.B_component
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.DB_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.DB_divergence
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.DB_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.DB_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.DB_round' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.DB_round
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.DB_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.DB_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.D_B' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.D_B
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.D_B_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.D_B_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.sphere_Γ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.sphere_Γ
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.Γ_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.Γ_sphere
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.Γ_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.Γ_zero
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.K_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_angular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_angular
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_radial
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.ambientMove_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.ambientMove_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.ambientMove_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.ambientMove_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dg_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.frame_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.frame_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.lowered_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.lowered_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.qFull_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.qFull_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.total_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.total_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.DB_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.DB_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.D_B_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.D_B_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.divShear_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.divShear_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.mixed_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.mixed_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.radial_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.radial_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.ricci_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Restriction.ricci_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.gradient_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.gradient_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.B_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.B_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.B_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.B_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.B_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.B_square
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.B_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.B_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.B_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.B_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.C_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.C_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.C_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.C_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.C_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.C_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.S_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.S_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.W_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.W_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dot_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dot_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dot_normal_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dot_normal_last
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dot_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dot_symm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.outgoing_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.outgoing_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.outgoing_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.outgoing_symm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.second_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.second_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.shear_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.shear_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.trace_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.trace_sphere
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.S.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.S.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.outgoing.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.outgoing.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.screen_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.screen_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.B.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.B.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.C.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.C.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.L.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.L.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.L_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.L_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lift_angular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lift_angular
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lift_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.lift_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_ee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_ee
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_ei' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_ei
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_en' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_en
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_ie' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_ie
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_ij' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_ij
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_in' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.move_in
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.Γ_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.Γ_lower
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.Γ_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.Γ_symm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.Γ_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.Γ_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.W.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.W.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dir.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dir.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dir.eq_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.dir.eq_2
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.liftForm.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.liftForm.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.move.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.move.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.qInv.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.qInv.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Γ.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Γ.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.K_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.K_metric
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.K_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.K_symm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.curve_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.curve_valid
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dg_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dg_symm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dh_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dh_contraction
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dh_double_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dh_double_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dh_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dh_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dh_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.Regular.dh_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.coeff_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.coeff_deriv
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.curve.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.curve.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.curve_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.curve_deriv
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.curve_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.curve_zero
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.event_angular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Metric.event_angular
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.point.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.point.eq_1
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.approximate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.approximate
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.classical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.classical
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.coordinate_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.coordinate_dot
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.derivative.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.derivative.eq_1
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.derivative_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.derivative_apply
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.differentiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.differentiable
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.div_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.div_axis
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.div_axis_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.div_axis_mul
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.read.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.read.eq_1
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.read_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.read_joint
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.read_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.read_limit
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.read_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.read_smooth
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.reconstructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.reconstructed
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.resolve_rotation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.resolve_rotation
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.rotation_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.rotation_formula
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.row.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.row.eq_1
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.row_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.row_apply
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.row_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.row_smooth
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.tangent
/--
info: 'NullPenrose.Uniformization.Sobolev.ContinuousGradient.weak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.ContinuousGradient.weak
/--
info: 'NullPenrose.Uniformization.Sobolev.Graph.distributional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Graph.distributional
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.average.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.average.eq_1
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.average_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.average_apply
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.average_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.average_cont
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.average_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.average_integral
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.average_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.average_rot
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.average_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.average_sub
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.concentration' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.concentration
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.tail_bound
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.test_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.test_eq
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.uniform
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.average_continuous_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.average_continuous_bound
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.contraction
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.strong' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.strong
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.weighted
/--
info: 'NullPenrose.Uniformization.Sobolev.Weak.approximate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Weak.approximate
/--
info: 'NullPenrose.Uniformization.Sobolev.Weak.lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Weak.lp
/--
info: 'NullPenrose.Uniformization.Sobolev.graph_c1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.graph_c1
/--
info: 'NullPenrose.Uniformization.Sobolev.weak_iff_lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.weak_iff_lp
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_add
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_comp
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_component' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_component
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_const
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_coord
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_dot
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_mul
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_pt
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_smul
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_sub
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_sum
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.D_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.add
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.comp
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.const
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.derivative_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.derivative_one
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.differentiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.differentiable
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.dot
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.first
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.lower
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.mul
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.smul
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.sub
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.Smooth.sum
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.bracket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.bracket
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.projected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.projected
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.radial_smooth_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.radial_smooth_at
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.second
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.smooth_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.smooth_coord
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.smooth_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.AngularFrame.smooth_pt
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.anti
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.bracket
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.deriv.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.deriv.eq_1
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.deriv_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.deriv_mem
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.dir.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.dir.eq_1
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.dir_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.dir_cont
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.dir_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.dir_deriv
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.inner_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.inner_test
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.pairing
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.parts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.parts
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.second
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.separate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.separate
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.shifted.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.shifted.eq_1
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.shifted_c1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.shifted_c1
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.skew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.skew
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.symmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.symmetry
/--
info: 'NullPenrose.Uniformization.Sobolev.Hessian.symmetry_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Hessian.symmetry_ae
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.F.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.F.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.F_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.F_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.F_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.F_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.H_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.H_cont
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.H_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.H_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.R_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.R_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.U.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.U.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.U_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.U_cont
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.U_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.U_dot
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.U_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.U_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.U_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.U_metric
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.U_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.U_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.area
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.conformal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.coordF_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.coordF_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.covariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.covariant
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.dU.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.dU.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.ext
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.extendsMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.extendsMetric
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.g.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.g.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.grad_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.grad_F
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.inv_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.inv_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.inverse
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.inverse_y' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.inverse_y
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.map
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.matched' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.matched
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.mk.inj
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.mk.injEq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.positive
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_apply
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_basis
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_injective
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_metric
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_sum
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_surjective
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.scale_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.scale_cont
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.scale_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.scale_pos
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.torsion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.torsion
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.y.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.y.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.y_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.y_cont
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.y_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.y_unit
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.D_lifted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.D_lifted
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.div_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.div_target
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.divergence_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.divergence_frame
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.dual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.dual
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.pair
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.pullback
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.regular
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.square
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Form.tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.carry.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.carry.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.carry_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.carry_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.carry_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.carry_pair
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.carry_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.carry_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.carry_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.carry_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.derivativeUp_carry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.derivativeUp_carry
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.derivativeUp_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.derivativeUp_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.lifted.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.lifted.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.lifted_D_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.lifted_D_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.lifted_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.lifted_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.lifted_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.lifted_pair
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.lifted_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.lifted_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.trace_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.trace_natural
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Γ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Γ.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.G_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.G_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.G_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.G_project
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.G_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.G_symm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Q_ricci' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Q_ricci
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.b_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.b_sum
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.curvature_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.curvature_formula
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.curvature_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.curvature_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.deriv3_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.deriv3_symm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.gauss_matched' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.gauss_matched
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.gauss_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.gauss_target
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.inverse_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.inverse_contraction
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.push_project
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.ricci_matched' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.ricci_matched
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.sphere_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.sphere_project
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.sphere_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.sphere_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.grad_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.grad_metric
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.grad_tangency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.grad_tangency
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.weight_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.weight_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.weight_grad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.weight_grad
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyVector.product.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyVector.product.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyVector.product_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyVector.product_deriv
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyVector.product_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyVector.product_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.H_c1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.H_c1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.angularMap.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.angularMap.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.angularMap_c3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.angularMap_c3
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.angularMap_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.angularMap_deriv
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.angularMap_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.angularMap_pt
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.frame.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.frame.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.frame_c1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.frame_c1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.frame_c2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.frame_c2
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.frame_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.frame_deriv
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.frame_diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.frame_diff
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.frame_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.frame_pt
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.rhs_c1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.rhs_c1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.rhs_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.rhs_cont
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.rhs_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.rhs_row
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.y_c1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.y_c1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Γ_c1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Γ_c1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.contDiffOn_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.contDiffOn_dot
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.continuous_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.continuous_dot
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.radial_contDiffOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.radial_contDiffOn
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.upgrade' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.upgrade
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.base.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.base.eq_1
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.base_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.base_eq
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.base_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.base_nonneg
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.comm
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.continuous
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.kernel.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.kernel.eq_1
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.mass
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.nonneg
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.poly_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.poly_apply
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.poly_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.poly_rot
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.poly_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.poly_smooth
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.radial.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.radial.eq_1
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.radial_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.radial_cont
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.radial_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.radial_integral
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.radial_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.radial_nonneg
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.rot_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.rot_kernel
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.skew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.skew
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.slice_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.slice_cont
/--
info: 'NullPenrose.Uniformization.Sobolev.Mollifier.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sobolev.Mollifier.smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.chart
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.expansion
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.identification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.identification
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.lapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.lapse
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.mass_aspect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.mass_aspect
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.metric
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.regular
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.regular_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.regular_dot
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.shift
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.weak_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Coordinates.weak_divergence
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Normalized.lapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Normalized.lapse
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Normalized.shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.Normalized.shift
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.data_moments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.data_moments
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.energy_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.mk.inj
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.mk.injEq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Sachs.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Sachs.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.B.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.B.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.B_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.B_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.B_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.B_symm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.DΓ_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.DΓ_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Q.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Q.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Q_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Q_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Q_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Q_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Q_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Q_sum
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.curvature.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.curvature.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.curvature_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.curvature_sum
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.curvature_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.curvature_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.frame_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.frame_second
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull_B' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull_B
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull_coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull_coefficient
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.source_commutator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.source_commutator
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.sphere_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.sphere_entry
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.transported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.transported
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Γ_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Γ_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Γ_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Γ_project
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.ΓΓ.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.ΓΓ.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.ΓΓ_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.ΓΓ_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.ΓΓ_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.ΓΓ_sum
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.D_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.D_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.D_skew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.D_skew
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.baseD_U' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.baseD_U
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.baseD_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.baseD_comm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.baseD_twice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.baseD_twice
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.commutator.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.commutator.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull_twice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull_twice
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.skew_bracket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.skew_bracket
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_baseD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_baseD
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_skew' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_skew
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.targetCurvature.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.targetCurvature.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.target_commutator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.target_commutator
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Fields.SameCut.connection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Fields.SameCut.connection
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Fields.SameCut.pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Fields.SameCut.pressure
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Fields.SameCut.radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Fields.SameCut.radius
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Fields.SameCut.represents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Fields.SameCut.represents
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Fields.Solves.bondi_penrose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Fields.Solves.bondi_penrose
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Fields.Solves.bondi_penrose_of_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Fields.Solves.bondi_penrose_of_tendsto
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.Fields.Solves.terminal_sheets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.Fields.Solves.terminal_sheets
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.D_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.D_H
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.D_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.D_U
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.D_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.D_scale
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.D_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.D_y
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.D_Γ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.D_Γ
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.b.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.b.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.b_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.b_metric
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.b_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.b_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.b_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.b_project
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.b_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.b_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.baseD.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.baseD.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.baseD_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.baseD_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull_U
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull_smul
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull_sub
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull_sum
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.pull_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_H
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_U' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_U
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_b
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_scale
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_y' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_y
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_y1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_y1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_Γ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.smooth_Γ
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.transport_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.transport_frame
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.correction.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.correction.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.correction_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.correction_dot
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.defect.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.defect.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.defect_skew' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.defect_skew
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.defect_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.defect_symm
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.rhs.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.rhs.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.rhs_bracket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.rhs_bracket
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.rhs_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.rhs_metric
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.rhs_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.rhs_normal
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.transport.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.transport.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.transport_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.transport_dot
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.transport_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.transport_metric
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.transport_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.transport_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.weak_connection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.weak_connection
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Γ_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Γ_cont
/--
info: 'NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Γ_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Luminosity.SkyChart.Γ_symm
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.smooth
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.spacelike' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.spacelike
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.trapped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.trapped
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.expansion_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.expansion_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.screen_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.screen_trace
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.causal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.causal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.dominant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.dominant
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.q_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.q_nonneg
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.pair_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.pair_split
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.accel.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.accel.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.accel_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.accel_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.base.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.base.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.hess.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.hess.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.push_accel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.push_accel
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.push_velocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.push_velocity
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.tangential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.tangential
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.target_velocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.target_velocity
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.velocity.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.velocity.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.velocity_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.velocity_deriv
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.velocity_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.velocity_zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.Z.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.Z.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.Z_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.Z_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.Z_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.Z_dot
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.Z_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.Z_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.connection.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.connection.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.connection_C1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.connection_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.connection_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.connection_dot
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.lower.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.lower.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.lower_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.lower_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.lower_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.lower_linear
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.scaled.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.scaled.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.scaled_connection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.scaled_connection
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.scaled_diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.scaled_diff
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.Z_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.Z_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.Z_geometric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.Z_geometric
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.connection_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.connection_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.connection_symbol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.connection_symbol
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.divergence_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.divergence_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.mixed
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.V_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.V_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.cutFrame_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.cutFrame_valid
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.outgoing_null' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.outgoing_null
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unitVector.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unitVector.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unitVector_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unitVector_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unit_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unit_orthogonal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unit_outgoing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unit_outgoing
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.normal_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.normal_unique
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.V.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.V.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.V_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.V_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.V_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.V_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.angular_shift_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.angular_shift_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.cut_C6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.cut_C6
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.cut_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.cut_split
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.induced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.induced
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.k_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.k_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.k_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.k_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.lapse_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.lapse_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.lapse_clock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.lapse_clock
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.lapse_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.lapse_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.lapse_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.lapse_exists
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.lapse_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.lapse_pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal_C1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal_ell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal_ell
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal_null' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal_null
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal_orthogonal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.outgoing.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.outgoing.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.slope_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.slope_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.slope_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.slope_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.slope_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.slope_pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unscaled.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unscaled.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unscaled_C1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.unscaled_C1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.T_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.T_C2
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.curvature.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.curvature.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.curvature_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.curvature_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.gauss_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.gauss_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.measured_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.measured_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.optical_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.optical_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.surface_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.surface_metric
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.surface_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.surface_radius
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.aspect_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.aspect_normalized
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.boosted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.boosted
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.dipole_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.dipole_integrable
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.energy_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.energy_integrable
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.near_round' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.near_round
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.pair_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.pair_integrable
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.penrose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.penrose
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.rigidity
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.timelike' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.timelike
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.aspect_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.aspect_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.dipole.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.dipole.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.energy.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.energy.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.acceleration_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.acceleration_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.form.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.form.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.form_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.form_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.form_geometric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.form_geometric
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.liftJet_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.liftJet_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.pressure_geometric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.pressure_geometric
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.base_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.base_mem
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.cut_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.cut_deriv
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.dir.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.dir.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.graph_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.graph_metric
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.graph_normal_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.graph_normal_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.k.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.k.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.push_dir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.push_dir
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.push_ell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.push_ell
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.push_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.push_normal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.target.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.target.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.target_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.target_at
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.target_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.target_deriv
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.target_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.target_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal_derivative
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.normal_form
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.outgoing_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.outgoing_derivative
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.outgoing_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.outgoing_expansion
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.outgoing_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.outgoing_form
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.rate_angular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.rate_angular
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.secondForm.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.secondForm.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.slope.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.slope.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.transverse_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.transverse_expansion
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.aC.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.aC.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.density.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.density.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.density_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.density_cont
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.density_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.density_integrable
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.density_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.density_pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.initial_C6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.initial_C6
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.initial_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.initial_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.area
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.initial_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.initial_block
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.initial_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.initial_density
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.initial_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.initial_det
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.pushed_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.pushed_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.gram.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.gram.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.gram_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.gram_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.gram_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.gram_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.homeo_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.homeo_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.integral
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.jac.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.jac.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.jac_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.jac_cont
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.jac_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.jac_sq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.measure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.measure
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.onSphere_bij' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.onSphere_bij
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.onSphere_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.onSphere_cont
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.onSphere_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Sky.onSphere_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.near_round' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.near_round
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.terminal_C6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.terminal_C6
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.terminal_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.terminal_eq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.terminal_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.terminal_normal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.terminal_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Geometry.terminal_symm
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.bij' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.bij
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.derivative
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.forward
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.hF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.hF
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.hφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.hφ
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.inverse
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.left
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.mk.inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.mk.inj
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.mk.injEq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Relabel.unit
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.D_C4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.D_C4
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.U.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.U.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.U_C5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.U_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.U_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.U_apply
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.U_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.U_normal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.U_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.U_tangent
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.Y.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.Y.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.Y_C4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.Y_C4
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.Y_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.Y_normal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.Y_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.Y_tangent
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.b.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.b.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.b_C4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.b_C4
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.b_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.b_pair
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.b_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.b_tan
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.d.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.d.eq_1
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.d_C5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.d_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.derivative
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.isometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.isometry
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.law
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.log_C5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.log_C5
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.maps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.maps
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.mk.inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.mk.inj
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.mk.injEq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.orthogonal
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.pos
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.scale
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.scale_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.scale_derivative
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.smooth
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.surj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.surj
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Conformal.tangent
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.along' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.along
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.deriv
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.derivative
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.exists_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.exists_curve
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.field
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.mk.inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.mk.inj
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.mk.injEq
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.projection
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.unit
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.Curve.zero
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.diff_on_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.diff_on_sphere
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.ext_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.ext_dot
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.ext_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.ext_tangent
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.tg_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Mobius.tg_smooth
/--
info: 'NullPenrose.Lemma10Uniformity.confinement_of_maximal_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.confinement_of_maximal_trace
/--
info: 'NullPenrose.ShearedFit.RN.Layer.arbitrary_graphs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.arbitrary_graphs
/--
info: 'NullPenrose.ShearedFit.RN.Layer.fixed_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.fixed_separation
/--
info: 'NullPenrose.ShearedFit.RN.Layer.invariantMass.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.invariantMass.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.mass_bound
/--
info: 'NullPenrose.ShearedFit.RN.Layer.screen_member' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.screen_member
/--
info: 'NullPenrose.ShearedFit.RN.Layer.sharp_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.sharp_invariant
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.area_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.area_density
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.currentVector.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.currentVector.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.current_calc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.current_calc
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.current_future' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.current_future
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.energy_condition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.energy_condition
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.induced_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.induced_metric
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.measured_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.measured_flux
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.measured_focus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.measured_focus
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.measured_gauss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.measured_gauss
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.measured_pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.measured_pressure
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.residual_current' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.residual_current
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.total_current' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.total_current
/--
info: 'NullPenrose.ShearedFit.RN.RadialChart.Future.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.RadialChart.Future.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.energy.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.energy.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.energy_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.energy_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.initial_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.initial_trace
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.laplace_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.laplace_constant
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.root_flux_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.root_flux_zero
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen.congr_simp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen_Z
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen_area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen_area
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen_aspect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen_aspect
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen_block
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen_charge
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen_closed
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen_cross
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen_dom
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen_gauss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen_gauss
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen_j' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen_j
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen_jet
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen_mixed
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen_potential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen_potential
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen_remaining
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen_root
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.screen_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.screen_volume
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.size.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.size.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.size_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.size_deriv
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.size_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.size_pos
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.size_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.size_second
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.size_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.size_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.tgrad_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.tgrad_constant
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.trace.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.trace.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.trace_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.trace_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.Parameters.zero_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.Parameters.zero_flux
/--
info: 'NullPenrose.ShearedFit.RN.Layer.roundTensor.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.roundTensor.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.round_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.round_block
/--
info: 'NullPenrose.ShearedFit.RN.Layer.round_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.round_jet
/--
info: 'NullPenrose.ShearedFit.RN.Layer.round_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.round_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Layer.round_velocity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.round_velocity
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.fieldFlux.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.fieldFlux.eq_1
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.fieldTrace.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.fieldTrace.eq_1
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.fluxMean.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.fluxMean.eq_1
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.mk.congr_simp
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.potential.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.potential.eq_1
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.rawCross.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.rawCross.eq_1
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.rawDet.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.rawDet.eq_1
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.rawMeasured.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.rawMeasured.eq_1
/--
info: 'NullPenrose.ShearedFit.ScreenMetric.remaining.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.ScreenMetric.remaining.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layer.attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.attained
/--
info: 'NullPenrose.ShearedFit.RN.Layer.before_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.before_cut
/--
info: 'NullPenrose.ShearedFit.RN.Layer.geometric_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.geometric_sharpness
/--
info: 'NullPenrose.ShearedFit.RN.Layer.mass_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.mass_limit
/--
info: 'NullPenrose.ShearedFit.RN.Layer.nonrigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.nonrigid
/--
info: 'NullPenrose.ShearedFit.RN.Layer.thickness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.thickness
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.axis.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.axis.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.coefficient.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.coefficient.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.coefficient_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.coefficient_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.coefficient_sq_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.coefficient_sq_pos
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.hN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.hN
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.ha
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.hab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.hab
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.hd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.hd
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.hdb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.hdb
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.horizon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.horizon
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.mean
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.meridian.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.meridian.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.meridian_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.meridian_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.meridian_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.meridian_sq
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.meridian_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.meridian_tangent
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.norm_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.norm_identity
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.raw.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.raw.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.raw_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.raw_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.weight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.weight.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.weight_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.weight_bounds
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.weight_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.weight_eq
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.weight_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.weight_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.amplitude_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.amplitude_exists
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.even_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.even_moment
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.initialRadius.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.initialRadius.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.meanSq.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.meanSq.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.sky_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.sky_mean
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.active
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.after' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.after
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.mk.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.moment
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.nonneg_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.nonneg_profile
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.part.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.part.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.part_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.part_derivative
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.profile.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.profile.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.profile_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.profile_derivative
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.profile_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.profile_integral
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.profile_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.profile_le
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.profile_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.profile_zero
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.small_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.small_profile
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.smooth_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.smooth_profile
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.smooth_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.smooth_tail
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.tail.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.tail.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.tail_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.tail_derivative
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.tail_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.tail_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Lobe.window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Lobe.window
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.bump.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.bump.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.bump_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.bump_one
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.bump_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.bump_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.bump_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.bump_zero
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.disjoint
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.early.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.early.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.late.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.late.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.moment_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.moment_pos
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.normalized.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.normalized.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.atSheet.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.atSheet.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.divergence.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.divergence.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.divergence_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.divergence_diff
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.divergence_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.divergence_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.divergence_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.divergence_zero
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.dx_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.dx_const
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.dx_dy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.dx_dy
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.dx_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.dx_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.dx_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.dx_spec
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.dy_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.dy_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.dy_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.dy_spec
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.meridian_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.meridian_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.sheet_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.sheet_diff
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.sheet_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.sheet_sky
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.sheet_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.sheet_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.axis_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.axis_dot
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.height_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.height_component
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.height_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.height_derivative
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.height_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.height_norm
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.meridianField.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.meridianField.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.meridian_angular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.meridian_angular
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.meridian_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.meridian_closed
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.meridian_curl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.meridian_curl
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.meridian_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.meridian_div
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.meridian_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.meridian_tangent
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.meridian_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.meridian_exact
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.primitiveX.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.primitiveX.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.primitiveX_dx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.primitiveX_dx
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.primitiveX_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.primitiveX_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.swap_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.swap_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.potential.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.potential.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.potential_after' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.potential_after
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.potential_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.potential_diff
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.potential_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.potential_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.potential_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.potential_zero
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.primitive_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.primitive_diff
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.primitive_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.primitive_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.conformal.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.conformal.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.conformal_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.conformal_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.conformal_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.conformal_tail
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.connection.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.connection.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.connection_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.connection_equation
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.connection_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.connection_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.connection_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.connection_tail
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.cross_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.cross_equation
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.current.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.current.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.current_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.current_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.current_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.current_tail
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.expansion.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.expansion.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.expansion_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.expansion_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.field_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.field_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.flux.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.flux.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.flux_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.flux_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.flux_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.flux_tail
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.initial_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.initial_flux
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.maxwell_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.maxwell_equation
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.potential_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.potential_equation
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.radiation.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.radiation.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.radiation_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.radiation_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.radiation_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.radiation_tail
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.trace.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.trace.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.trace_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.trace_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.trace_zero
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.transverse.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.transverse.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.transverse_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.transverse_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.transverse_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.transverse_tail
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.vectorPotential.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.vectorPotential.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.vectorPotential_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.vectorPotential_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.active_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.active_extension
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.active_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.active_growth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.active_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.active_lower
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.active_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.active_slope
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.active_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.active_upper
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.affine_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.affine_radius
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.b_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.b_pos
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.ceiling_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.ceiling_pos
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.delay.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.delay.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.delay_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.delay_eq
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.delay_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.delay_lower
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.delay_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.delay_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.extended.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.extended.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.extended_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.extended_eq
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.extended_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.extended_pos
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.extended_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.extended_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.lower
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.mixture_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.mixture_bound
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.mixture_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.mixture_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.radius.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.radius.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.radius_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.radius_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.rate.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.rate.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.rate_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.rate_pos
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.root_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.root_growth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.slope.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.slope.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.sqrt_change' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.sqrt_change
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.choice_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.choice_mem
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.choice_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.choice_root
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.choice_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.choice_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.comparison
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.exists_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.exists_root
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.integral.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.integral.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.integral_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.integral_pos
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.integral_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.integral_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.integrand.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.integrand.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.integrand_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.integrand_cont
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.integrand_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.integrand_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.mismatch.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.mismatch.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.mismatch_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.mismatch_cont
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.mismatch_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.mismatch_growth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.mismatch_partial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.mismatch_partial
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.mismatch_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.mismatch_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.mismatch_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.mismatch_strict
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.response_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.response_pos
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.twice_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.twice_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.mixture.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.mixture.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.r.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.r.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.r_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.r_derivative
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.r_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.r_eq
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.r_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.r_eventually
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.r_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.r_initial
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.r_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.r_pos
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.r_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.r_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.r_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.r_tail
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.speed.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.speed.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.speed_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.speed_derivative
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.speed_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.speed_lower
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.speed_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.speed_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.wave.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.wave.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.wave_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.wave_integral
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.wave_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.wave_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.wave_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.wave_sq
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.wave_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.wave_zero
/--
info: 'NullPenrose.ShearedFit.RN.Pulse.Amplitude.weight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Pulse.Amplitude.weight_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Layer.exists_sheet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layer.exists_sheet
/--
info: 'NullPenrose.SharpnessAndBochner.wsq6.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.wsq6.eq_1
/--
info: 'NullPenrose.ShearedComplete.wx7.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.wx7.eq_1
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.angular_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.angular_div
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.cross
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.divergence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.divergence
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.gauss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.gauss
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.lap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.lap
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.square
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.beta
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.du.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.du.eq_1
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.expansion
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.metric_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.metric_jet
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.scalar_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.scalar_jet
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.shape_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.shape_jet
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.velocity_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.velocity_jet
/--
info: 'NullPenrose.SharpnessAndBochner.wx6.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.wx6.eq_1
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.Rpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.Rpos
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.curvature' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.curvature
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.large' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.large
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.log_grad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.log_grad
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.log_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.log_height
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.radius_gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.radius_gradient
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.slope_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.slope_zero
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.terminal_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.terminal_Z
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.mk.congr_simp
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.W.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.W.eq_1
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.W_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.W_at
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.W_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.W_deriv
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.current' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.current
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.derivative
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.dominant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.dominant
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.family.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.family.eq_1
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.initial
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.p.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.p.eq_1
/--
info: 'NullPenrose.SharpnessAndBochner.Zsq6.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.Zsq6.eq_1
/--
info: 'NullPenrose.ShearedComplete.F7.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.F7.eq_1
/--
info: 'NullPenrose.ShearedComplete.Zsq7.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Zsq7.eq_1
/--
info: 'NullPenrose.ShearedComplete.Zx7.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Zx7.eq_1
/--
info: 'NullPenrose.ShearedComplete.dens7.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.dens7.eq_1
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.Z_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.Z_div
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.Z_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.Z_smooth
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.Z_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.Z_sq
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.measured' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.measured
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.pressure
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.W_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.W_smooth
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.adjusted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.adjusted
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.axis.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.axis.eq_1
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.factor_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.factor_pos
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.germ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.germ
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.height
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.height_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.height_bound
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.mk.inj
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.mk.injEq
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.nonzero
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.nonzero'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.nonzero'
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.p_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.p_cont
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.rpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.rpos
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.scale
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.slope
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.smooth_t' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.smooth_t
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.time
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.density_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.density_cont
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.energy
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.initial_area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.initial_area
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.integrable
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.sharp
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.block_acc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.block_acc
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.block_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.block_q
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.block_vel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.block_vel
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.convergence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.convergence
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.focus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.focus
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.mk.inj
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.mk.injEq
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.pos
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.pos_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.pos_at
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.q.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.q.eq_1
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.r.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.r.eq_1
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.radial_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.radial_q
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.radial_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.radial_r
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.radial_vel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.radial_vel
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.rpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.rpos
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.shape
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.smooth
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.smooth_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.smooth_q
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.smooth_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.smooth_r
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.smooth_vel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.smooth_vel
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.time
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Family.vel.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Family.vel.eq_1
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.J
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.connection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.connection
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.delay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.delay
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.gradient
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.saturated
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.volume
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.axial_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.axial_deriv
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.axial_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.axial_div
/--
info: 'NullPenrose.ShearedFit.AffineSphere.Profile.axis_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.AffineSphere.Profile.axis_unit
/--
info: 'NullPenrose.ShearedFit.RN.Complete.Matched.fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.Matched.fit
/--
info: 'NullPenrose.ShearedFit.RN.Complete.Matched.plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.Matched.plus
/--
info: 'NullPenrose.ShearedFit.RN.Complete.beam.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.beam.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Complete.beam_A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.beam_A
/--
info: 'NullPenrose.ShearedFit.RN.Complete.beam_C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.beam_C
/--
info: 'NullPenrose.ShearedFit.RN.Complete.beam_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.beam_L
/--
info: 'NullPenrose.ShearedFit.RN.Complete.beam_M' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.beam_M
/--
info: 'NullPenrose.ShearedFit.RN.Complete.beam_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.beam_c
/--
info: 'NullPenrose.ShearedFit.RN.Complete.beam_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.beam_q
/--
info: 'NullPenrose.ShearedFit.RN.Complete.beam_t' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.beam_t
/--
info: 'NullPenrose.ShearedFit.RN.Complete.beam_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.beam_y
/--
info: 'NullPenrose.ShearedFit.RN.Complete.beam_ρ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.beam_ρ
/--
info: 'NullPenrose.ShearedFit.RN.Complete.carrier.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.carrier.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Complete.carrier_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.carrier_diff
/--
info: 'NullPenrose.ShearedFit.RN.Complete.carrier_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.carrier_price
/--
info: 'NullPenrose.ShearedFit.RN.Complete.carrier_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.carrier_square
/--
info: 'NullPenrose.ShearedFit.RN.Complete.carrier_terms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.carrier_terms
/--
info: 'NullPenrose.ShearedFit.RN.Complete.connection.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.connection.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Complete.cost.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.cost.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Complete.gap.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.gap.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Complete.gap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.gap_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Complete.matter_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.matter_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Complete.optical.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.optical.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Complete.price.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.price.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Complete.radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.radial
/--
info: 'NullPenrose.ShearedFit.RN.Complete.remainder.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.remainder.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Complete.remainder_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.remainder_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Complete.slow_rotated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.slow_rotated
/--
info: 'NullPenrose.ShearedFit.RN.Complete.square.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.square.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Complete.γ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.γ.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.uncharged.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.uncharged.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Complete.cone_rotated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.cone_rotated
/--
info: 'NullPenrose.ShearedFit.RN.Cone.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cone.bound
/--
info: 'NullPenrose.ShearedFit.RN.Cone.det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cone.det
/--
info: 'NullPenrose.ShearedFit.RN.Cone.energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cone.energy
/--
info: 'NullPenrose.ShearedFit.RN.Cone.focus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cone.focus
/--
info: 'NullPenrose.ShearedFit.RN.Cone.mixed_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cone.mixed_zero
/--
info: 'NullPenrose.ShearedFit.RN.Cone.momentum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cone.momentum
/--
info: 'NullPenrose.ShearedFit.RN.Cone.remaining_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cone.remaining_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Cone.source_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cone.source_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Cone.source_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Cone.source_zero
/--
info: 'NullPenrose.ShearedFit.RN.source.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.source.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.source_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.source_eq
/--
info: 'NullPenrose.ShearedFit.RN.sq_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.sq_nonnegative
/--
info: 'NullPenrose.ShearedFit.RN.sq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.sq_zero_iff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.loss.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.loss.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Complete.exact_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.exact_of_gap
/--
info: 'NullPenrose.ShearedFit.RN.Complete.gap_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.gap_of_exact
/--
info: 'NullPenrose.ShearedFit.RN.Complete.iff_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.iff_exact
/--
info: 'NullPenrose.ShearedFit.RN.Complete.lower.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.lower.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Complete.matter.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.matter.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Complete.slots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.slots
/--
info: 'NullPenrose.ShearedFit.RN.Complete.square_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.square_zero
/--
info: 'NullPenrose.ShearedFit.RN.H_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.H_bound
/--
info: 'NullPenrose.ShearedFit.RN.adj_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.adj_bound
/--
info: 'NullPenrose.ShearedFit.RN.block_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.block_bound
/--
info: 'NullPenrose.ShearedFit.RN.columns_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.columns_bound
/--
info: 'NullPenrose.ShearedFit.RN.dot_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.dot_bound
/--
info: 'NullPenrose.ShearedFit.RN.jet_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.jet_bound
/--
info: 'NullPenrose.ShearedFit.RN.linear_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.linear_estimate
/--
info: 'NullPenrose.ShearedFit.RN.scale_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.scale_bound
/--
info: 'NullPenrose.ShearedFit.RN.unit_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.unit_basis
/--
info: 'NullPenrose.ShearedFit.RN.wedge_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.wedge_le
/--
info: 'NullPenrose.ShearedFit.RN.Beam.B_of_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.B_of_constant
/--
info: 'NullPenrose.ShearedFit.RN.Beam.constant_of_matched' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.constant_of_matched
/--
info: 'NullPenrose.ShearedFit.RN.Beam.losses_of_zeroFlux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.losses_of_zeroFlux
/--
info: 'NullPenrose.ShearedFit.RN.Beam.matched_of_zeroFlux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.matched_of_zeroFlux
/--
info: 'NullPenrose.ShearedFit.RN.Beam.v_of_zeroFlux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.v_of_zeroFlux
/--
info: 'NullPenrose.ShearedFit.RN.Beam.zeroFlux_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.zeroFlux_iff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.zeroFlux_of_matched' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.zeroFlux_of_matched
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Φ_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Φ_component
/--
info: 'NullPenrose.ShearedFit.RN.Layered.cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layered.cuts
/--
info: 'NullPenrose.ShearedFit.RN.Layered.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layered.initial
/--
info: 'NullPenrose.ShearedFit.RN.Layered.jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layered.jet
/--
info: 'NullPenrose.ShearedFit.RN.Layered.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layered.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.Layered.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layered.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.Layered.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layered.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.Layered.realize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layered.realize
/--
info: 'NullPenrose.ShearedFit.RN.Layered.regularAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layered.regularAt
/--
info: 'NullPenrose.ShearedFit.RN.Layered.slow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layered.slow
/--
info: 'NullPenrose.ShearedFit.RN.Layers.C.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layers.C.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layers.C_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layers.C_fixed
/--
info: 'NullPenrose.ShearedFit.RN.Layers.branch.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layers.branch.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layers.branch_near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layers.branch_near
/--
info: 'NullPenrose.ShearedFit.RN.Layers.col.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layers.col.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Layers.col_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layers.col_tail
/--
info: 'NullPenrose.ShearedFit.RN.Layers.col_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layers.col_turn
/--
info: 'NullPenrose.ShearedFit.RN.Layers.differentiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layers.differentiable
/--
info: 'NullPenrose.ShearedFit.RN.Layers.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layers.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.Layers.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layers.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.Layers.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layers.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.Layers.smooth_branch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layers.smooth_branch
/--
info: 'NullPenrose.ShearedFit.RN.Layers.step.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Layers.step.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Residual.col.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Residual.col.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Complete.Cancellation.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.Cancellation.initial
/--
info: 'NullPenrose.ShearedFit.RN.Complete.Cancellation.radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.Cancellation.radial
/--
info: 'NullPenrose.ShearedFit.RN.Complete.Cancellation.slow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.Cancellation.slow
/--
info: 'NullPenrose.ShearedFit.RN.Complete.Cancellation.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.Cancellation.zero
/--
info: 'NullPenrose.ShearedFit.RN.Complete.Matched.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.Matched.bound
/--
info: 'NullPenrose.ShearedFit.RN.Complete.Matched.gap_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.Matched.gap_zero
/--
info: 'NullPenrose.ShearedFit.RN.Complete.Matched.meanDifference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.Matched.meanDifference
/--
info: 'NullPenrose.ShearedFit.RN.Complete.Matched.meanFar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.Matched.meanFar
/--
info: 'NullPenrose.ShearedFit.RN.Complete.Matched.meanGap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.Matched.meanGap
/--
info: 'NullPenrose.ShearedFit.RN.Complete.Matched.meanPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.Matched.meanPair
/--
info: 'NullPenrose.ShearedFit.RN.Complete.Matched.squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Complete.Matched.squares
