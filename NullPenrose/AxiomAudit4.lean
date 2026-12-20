module

public import NullPenrose.BochnerFit
public import NullPenrose.BondiAdS
public import NullPenrose.Characteristic.BalanceAndSheared
public import NullPenrose.Characteristic.Boost
public import NullPenrose.Characteristic.BoostBeckner
public import NullPenrose.Characteristic.BoostJacobian
public import NullPenrose.Characteristic.CapFamily
public import NullPenrose.Characteristic.CapProfiles
public import NullPenrose.Characteristic.ChargedAndResolution
public import NullPenrose.Characteristic.ChargedGap
public import NullPenrose.Characteristic.ChargedInvariant
public import NullPenrose.Characteristic.ChargedMatter
public import NullPenrose.Characteristic.ChargedSheet
public import NullPenrose.Characteristic.CollarConnection
public import NullPenrose.Characteristic.CollarCurvature
public import NullPenrose.Characteristic.CollarCut
public import NullPenrose.Characteristic.CollarDominant
public import NullPenrose.Characteristic.CollarEinstein
public import NullPenrose.Characteristic.CollarGraph
public import NullPenrose.Characteristic.CollarInvariant
public import NullPenrose.Characteristic.CollarMetric
public import NullPenrose.Characteristic.CollarSheet
public import NullPenrose.Characteristic.ExactResolution
public import NullPenrose.Characteristic.FiniteRound
public import NullPenrose.Characteristic.InvariantRound
public import NullPenrose.Characteristic.Latitude
public import NullPenrose.Characteristic.LatitudeMoments
public import NullPenrose.Characteristic.LatitudeRational
public import NullPenrose.Characteristic.NullCollar
public import NullPenrose.Characteristic.RestFrame
public import NullPenrose.Characteristic.RoundAspect
public import NullPenrose.Characteristic.RoundDivergence
public import NullPenrose.Characteristic.RoundMomentum
public import NullPenrose.Characteristic.RoundTail
public import NullPenrose.Characteristic.ShearedAlgebra
public import NullPenrose.Characteristic.ShearedArea
public import NullPenrose.Characteristic.SkyDesign
public import NullPenrose.Characteristic.SkyDesignAzimuth
public import NullPenrose.Characteristic.SkyDesignConvolution
public import NullPenrose.Characteristic.SkyDesignDegree
public import NullPenrose.Characteristic.SkyDesignPolynomial
public import NullPenrose.Characteristic.SkyDesignRings
public import NullPenrose.Characteristic.SkyDesignRotation
public import NullPenrose.Characteristic.SkyMomentum
public import NullPenrose.Characteristic.SmoothBalance
public import NullPenrose.Characteristic.WeightedAspect
public import NullPenrose.ChargedPenrose
public import NullPenrose.CoframeTransport
public import NullPenrose.Degree.Essential
public import NullPenrose.DelayAndDegree
public import NullPenrose.Fit.Homotopy
public import NullPenrose.GeneralCoframeReduction
public import NullPenrose.Lemma10Uniformity
public import NullPenrose.NonzeroImpactAndBalance
public import NullPenrose.NonzeroImpactFull
public import NullPenrose.NonzeroImpactRay
public import NullPenrose.NullConstraints
public import NullPenrose.PerRayDerivations
public import NullPenrose.RoundRay
public import NullPenrose.Schwarzschild
public import NullPenrose.ShearedComplete.AngularMomentum
public import NullPenrose.ShearedComplete.DiagRay
public import NullPenrose.ShearedComplete.ExplicitSheared
public import NullPenrose.ShearedComplete.FittedMomentumCone
public import NullPenrose.ShearedComplete.FittedWitness
public import NullPenrose.ShearedComplete.GraphCoframe
public import NullPenrose.ShearedComplete.GraphTransport
public import NullPenrose.ShearedComplete.ImpactRigidity
public import NullPenrose.ShearedComplete.KineticRigidity
public import NullPenrose.ShearedComplete.LawEquivalence
public import NullPenrose.ShearedComplete.MomentumFields
public import NullPenrose.ShearedComplete.MomentumTail
public import NullPenrose.ShearedComplete.MovingBreak
public import NullPenrose.ShearedComplete.OpticalRigidity
public import NullPenrose.ShearedComplete.RotatingMomentum
public import NullPenrose.ShearedComplete.RotatingRigidity
public import NullPenrose.ShearedComplete.ShearedMomentum
public import NullPenrose.ShearedComplete.ShearedWitness
public import NullPenrose.ShearedComplete.WitnessCoframe
public import NullPenrose.ShearedSkyTransport
public import NullPenrose.SkyTransport
public import NullPenrose.SphereCalculus
public import NullPenrose.SphereGreenOperator
public import NullPenrose.Squares
public import NullPenrose.Theorem12Fit
public import NullPenrose.Uniformization.AdSAveragedEquality
public import NullPenrose.Uniformization.BondiAndAdSLimits
public import NullPenrose.Uniformization.CKAverage
public import NullPenrose.Uniformization.CKChart
public import NullPenrose.Uniformization.CKGauge
public import NullPenrose.Uniformization.CKKernel
public import NullPenrose.Uniformization.CKRightInverse
public import NullPenrose.Uniformization.GeometricPullback
public import NullPenrose.Uniformization.HolderAlgebra
public import NullPenrose.Uniformization.MeasuredBoundary
public import NullPenrose.Uniformization.RadialJets
public import NullPenrose.Uniformization.SchauderHalf
public import NullPenrose.Uniformization.SkyAlgebra
public import NullPenrose.Uniformization.SkyFirstJets
public import NullPenrose.Uniformization.SkyLocalInverse
public import NullPenrose.Uniformization.SkyPullback
public import NullPenrose.Uniformization.SkyTensors
public import NullPenrose.Uniformization.SphericalExp
public import NullPenrose.ZeroImpactRigidity

/-!
# Public axiom checks for NullPenrose, shard 4
-/

public section
/--
info: 'NullPenrose.BochnerFit.BochnerMax.boch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.BochnerMax.boch
/--
info: 'NullPenrose.BochnerFit.BochnerMax.hM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.BochnerMax.hM
/--
info: 'NullPenrose.BochnerFit.BochnerMax.hd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.BochnerMax.hd
/--
info: 'NullPenrose.BochnerFit.FitData.bochner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.bochner
/--
info: 'NullPenrose.BochnerFit.FitData.fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.fit
/--
info: 'NullPenrose.BochnerFit.FitData.herr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.herr
/--
info: 'NullPenrose.BochnerFit.FitData.hmax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.hmax
/--
info: 'NullPenrose.BochnerFit.FitData.hmk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.hmk
/--
info: 'NullPenrose.BochnerFit.FitData.homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.homotopy
/--
info: 'NullPenrose.BochnerFit.FitData.hu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.hu
/--
info: 'NullPenrose.BochnerFit.FitData.hκ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.hκ
/--
info: 'NullPenrose.BochnerFit.FitData.int_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.int_T
/--
info: 'NullPenrose.BochnerFit.FitData.int_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.int_c
/--
info: 'NullPenrose.BochnerFit.FitData.int_invL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.int_invL
/--
info: 'NullPenrose.BochnerFit.FitData.kernel_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.kernel_moment
/--
info: 'NullPenrose.BochnerFit.FitData.meas_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.meas_c
/--
info: 'NullPenrose.BochnerFit.FitData.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.mk.sizeOf_spec
/--
info: 'NullPenrose.BochnerFit.FitData.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.sub
/--
info: 'NullPenrose.BochnerFit.FitData.sub_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.sub_max
/--
info: 'NullPenrose.BochnerFit.FitData.trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.trace
/--
info: 'NullPenrose.BondiAdS.AdSEnd.corrD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.AdSEnd.corrD
/--
info: 'NullPenrose.BondiAdS.AdSEnd.corrE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.AdSEnd.corrE
/--
info: 'NullPenrose.BondiAdS.AdSEnd.finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.AdSEnd.finite
/--
info: 'NullPenrose.BondiAdS.AdSEnd.haC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.AdSEnd.haC
/--
info: 'NullPenrose.BondiAdS.AdSEnd.hν' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.AdSEnd.hν
/--
info: 'NullPenrose.BondiAdS.AdSEnd.limD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.AdSEnd.limD
/--
info: 'NullPenrose.BondiAdS.AdSEnd.limE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.AdSEnd.limE
/--
info: 'NullPenrose.BondiAdS.AdSEnd.limaC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.AdSEnd.limaC
/--
info: 'NullPenrose.BondiAdS.AdSEnd.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.AdSEnd.mk.sizeOf_spec
/--
info: 'NullPenrose.BondiAdS.BondiEnd.corrD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.BondiEnd.corrD
/--
info: 'NullPenrose.BondiAdS.BondiEnd.corrE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.BondiEnd.corrE
/--
info: 'NullPenrose.BondiAdS.BondiEnd.finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.BondiEnd.finite
/--
info: 'NullPenrose.BondiAdS.BondiEnd.hR₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.BondiEnd.hR₀
/--
info: 'NullPenrose.BondiAdS.BondiEnd.haC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.BondiEnd.haC
/--
info: 'NullPenrose.BondiAdS.BondiEnd.heL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.BondiEnd.heL
/--
info: 'NullPenrose.BondiAdS.BondiEnd.int_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.BondiEnd.int_e
/--
info: 'NullPenrose.BondiAdS.BondiEnd.limD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.BondiEnd.limD
/--
info: 'NullPenrose.BondiAdS.BondiEnd.limE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.BondiEnd.limE
/--
info: 'NullPenrose.BondiAdS.BondiEnd.limaC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.BondiEnd.limaC
/--
info: 'NullPenrose.BondiAdS.BondiEnd.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.BondiEnd.mk.sizeOf_spec
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.fit_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.fit_mean
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.fit_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.fit_plus
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hH
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hZ
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hZb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hZb
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.ha
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hb
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hcone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hcone
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hflat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hflat
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hflatb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hflatb
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hjV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hjV
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hp0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hp0
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hp0c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hp0c
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hra' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hra
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hrd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hrd
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hre
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hri
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hsub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hsub
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.htan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.htan
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hu
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.hwst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.hwst
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.iC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.iC
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.iR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.iR
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.mk.sizeOf_spec
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.transport
/--
info: 'NullPenrose.Characteristic.CapFamily.Sep.lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.Sep.lt_one
/--
info: 'NullPenrose.Characteristic.CapFamily.Sep.pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.Sep.pos
/--
info: 'NullPenrose.Characteristic.CapFamily.Sep.sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.Sep.sep
/--
info: 'NullPenrose.Characteristic.CapFamily.Sep.unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.Sep.unit
/--
info: 'NullPenrose.Characteristic.ChargedResolution.Good.h8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.Good.h8
/--
info: 'NullPenrose.Characteristic.ChargedResolution.Good.hR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.Good.hR
/--
info: 'NullPenrose.Characteristic.ChargedResolution.Good.sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.Good.sep
/--
info: 'NullPenrose.Characteristic.ChargedSheet.energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.energy
/--
info: 'NullPenrose.Characteristic.ChargedSheet.gaussB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.gaussB
/--
info: 'NullPenrose.Characteristic.ChargedSheet.gaussE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.gaussE
/--
info: 'NullPenrose.Characteristic.ChargedSheet.hB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.hB
/--
info: 'NullPenrose.Characteristic.ChargedSheet.hP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.hP
/--
info: 'NullPenrose.Characteristic.ChargedSheet.hp0nn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.hp0nn
/--
info: 'NullPenrose.Characteristic.ChargedSheet.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.mk.sizeOf_spec
/--
info: 'NullPenrose.Characteristic.ChargedSheet.XN_ge_current' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.XN_ge_current
/--
info: 'NullPenrose.Characteristic.ChargedSheet.energy_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.energy_ge
/--
info: 'NullPenrose.Characteristic.ChargedSheet.flatprice_of_momentum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.flatprice_of_momentum
/--
info: 'NullPenrose.Characteristic.ChargedSheet.matter_ge_coulomb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.matter_ge_coulomb
/--
info: 'NullPenrose.Characteristic.ChargedSheet.remaining_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.remaining_fit
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.Admissible.e_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.Admissible.e_nonneg
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.Admissible.momentum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.Admissible.momentum
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.Admissible.noNull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.Admissible.noNull
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.Admissible.p_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.Admissible.p_nonneg
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_excess
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.RHS_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.RHS_eq
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.aC_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.aC_pos
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.energy_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.energy_eq_iff
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.energy_eq_of_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.energy_eq_of_radial
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.energy_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.energy_ge
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.equality_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.equality_fields
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.excess_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.excess_nonneg
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.excess_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.excess_zero
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.matter_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.matter_nonneg
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.observed_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.observed_eq
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.p_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.p_initial
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.price_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.price_lower
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.radial_of_energy_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.radial_of_energy_eq
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.volDef_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.volDef_zero
/--
info: 'NullPenrose.Characteristic.chargedMoving_remaining_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.chargedMoving_remaining_fit
/--
info: 'NullPenrose.Characteristic.interval_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.interval_zero
/--
info: 'NullPenrose.Characteristic.movingSheet_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.movingSheet_admissible
/--
info: 'NullPenrose.Characteristic.movingSheet_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.movingSheet_strict
/--
info: 'NullPenrose.Characteristic.sky_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.sky_zero
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.Kg_tgrad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.Kg_tgrad
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.Zf_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.Zf_sq
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.aspect_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.aspect_eq
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.aspect_eq_primitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.aspect_eq_primitive
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.cross_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.cross_hasDerivAt
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.cross_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.cross_level
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.graph_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.graph_cancel
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.graph_primitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.graph_primitive
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.initial_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.initial_cancel
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.k2_tgrad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.k2_tgrad
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.lap_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.lap_L
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.lap_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.lap_R
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.primitive_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.primitive_cont
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.tgrad_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.tgrad_R
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.wk_tgrad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.wk_tgrad
/--
info: 'NullPenrose.Characteristic.cross_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.cross_cancel
/--
info: 'NullPenrose.Characteristic.roundPrimitive_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.roundPrimitive_deriv
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.divA_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.divA_graph
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.divA_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.divA_initial
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.divA_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.divA_level
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hTransported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hTransported
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hW_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hW_tan
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hZ_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hZ_tan
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.lapL_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.lapL_eq
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.tangent_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.tangent_level
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.tgrad_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.tgrad_level
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.tgrad_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.tgrad_shift
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.transported_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.transported_initial
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.transported_level' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.transported_level
/--
info: 'NullPenrose.Characteristic.divS_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.divS_cap
/--
info: 'NullPenrose.Characteristic.divS_congr_S2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.divS_congr_S2
/--
info: 'NullPenrose.Characteristic.divS_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.divS_scale
/--
info: 'NullPenrose.Characteristic.divS_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.divS_sq
/--
info: 'NullPenrose.Characteristic.fderiv_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.fderiv_cap
/--
info: 'NullPenrose.Characteristic.jdiv_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.jdiv_slice
/--
info: 'NullPenrose.Characteristic.lapS_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.lapS_add
/--
info: 'NullPenrose.Characteristic.lapS_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.lapS_div
/--
info: 'NullPenrose.Characteristic.lapS_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.lapS_exp
/--
info: 'NullPenrose.Characteristic.tgrad_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.tgrad_add
/--
info: 'NullPenrose.Characteristic.tgrad_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.tgrad_cap
/--
info: 'NullPenrose.Characteristic.tgrad_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.tgrad_const
/--
info: 'NullPenrose.Characteristic.tgrad_dot_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.tgrad_dot_tan
/--
info: 'NullPenrose.Characteristic.tgrad_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.tgrad_exp
/--
info: 'NullPenrose.Characteristic.tgrad_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.tgrad_mul
/--
info: 'NullPenrose.Characteristic.tgrad_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.tgrad_tan
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.conserved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.conserved
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.d_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.d_rate
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.grad_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.grad_rate
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.momentum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.momentum_iff
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.r_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.r_eq_add
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.rate_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.rate_C1
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.rate_eq_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.rate_eq_inv
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.rdot_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.rdot_eq_one
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.ri_eq_ua' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.ri_eq_ua
/--
info: 'NullPenrose.Characteristic.chargedMoving_momentum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.chargedMoving_momentum
/--
info: 'NullPenrose.Characteristic.movingSheet_momentum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.movingSheet_momentum
/--
info: 'NullPenrose.Characteristic.movingSheet_noNull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.movingSheet_noNull
/--
info: 'NullPenrose.Characteristic.rnSheet_momentum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rnSheet_momentum
/--
info: 'NullPenrose.Characteristic.tgrad_congr_S2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.tgrad_congr_S2
/--
info: 'NullPenrose.Characteristic.tgrad_eq_gradS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.tgrad_eq_gradS
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_currentPrice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_currentPrice
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_matter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_matter
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.aCirc_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.aCirc_eq
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.currentPrice_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.currentPrice_closed
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.currentPrice_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.currentPrice_eq
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.currentSq_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.currentSq_frame
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.currentSq_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.currentSq_integrable
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.current_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.current_comparison
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.flatE2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.flatE2_eq
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.flatW_eq_appended' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.flatW_eq_appended
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.flatW_eq_level' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.flatW_eq_level
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.transported_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.transported_cont
/--
info: 'NullPenrose.Characteristic.appended_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.appended_integrable
/--
info: 'NullPenrose.Characteristic.appended_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.appended_price
/--
info: 'NullPenrose.Characteristic.tangential_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.tangential_sq
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.focus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.focus
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hT
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hTpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hTpos
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hW
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hWtan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hWtan
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.he' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.he
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hj
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hp0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hp0
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hℓ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hℓ
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.mk.sizeOf_spec
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.slope
/--
info: 'NullPenrose.Characteristic.wW_momentum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.wW_momentum
/--
info: 'NullPenrose.Characteristic.wW_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.wW_ne
/--
info: 'NullPenrose.ChargedPenrose.ChargedData.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ChargedData.balance
/--
info: 'NullPenrose.ChargedPenrose.ChargedData.flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ChargedData.flat
/--
info: 'NullPenrose.ChargedPenrose.ChargedData.flatprice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ChargedData.flatprice
/--
info: 'NullPenrose.ChargedPenrose.ChargedData.flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ChargedData.flux
/--
info: 'NullPenrose.ChargedPenrose.ChargedData.hB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ChargedData.hB
/--
info: 'NullPenrose.ChargedPenrose.ChargedData.hQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ChargedData.hQ
/--
info: 'NullPenrose.ChargedPenrose.ChargedData.hU₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ChargedData.hU₂
/--
info: 'NullPenrose.ChargedPenrose.ChargedData.haC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ChargedData.haC
/--
info: 'NullPenrose.ChargedPenrose.ChargedData.hp0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ChargedData.hp0
/--
info: 'NullPenrose.ChargedPenrose.ChargedData.hν' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ChargedData.hν
/--
info: 'NullPenrose.ChargedPenrose.ChargedData.int_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ChargedData.int_W
/--
info: 'NullPenrose.ChargedPenrose.ChargedData.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ChargedData.mk.sizeOf_spec
/--
info: 'NullPenrose.ChargedPenrose.ChargedData.restart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ChargedData.restart
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.anti
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.convex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.convex
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.hχ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.hχ
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.hχ'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.hχ'
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.le_one
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.mk.sizeOf_spec
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.nonneg
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.vanish
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.zero
/--
info: 'NullPenrose.CoframeTransport.FittedCone.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.cross
/--
info: 'NullPenrose.CoframeTransport.FittedCone.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.first
/--
info: 'NullPenrose.CoframeTransport.FittedCone.fit_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.fit_mean
/--
info: 'NullPenrose.CoframeTransport.FittedCone.fit_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.fit_plus
/--
info: 'NullPenrose.CoframeTransport.FittedCone.green' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.green
/--
info: 'NullPenrose.CoframeTransport.FittedCone.hLc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.hLc
/--
info: 'NullPenrose.CoframeTransport.FittedCone.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.ha
/--
info: 'NullPenrose.CoframeTransport.FittedCone.hb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.hb
/--
info: 'NullPenrose.CoframeTransport.FittedCone.hsub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.hsub
/--
info: 'NullPenrose.CoframeTransport.FittedCone.htan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.htan
/--
info: 'NullPenrose.CoframeTransport.FittedCone.int_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.int_cross
/--
info: 'NullPenrose.CoframeTransport.FittedCone.int_integrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.int_integrand
/--
info: 'NullPenrose.CoframeTransport.FittedCone.int_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.int_u
/--
info: 'NullPenrose.CoframeTransport.FittedCone.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.mk.sizeOf_spec
/--
info: 'NullPenrose.CoframeTransport.FittedCone.picone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.picone
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.hEin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.hEin
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.hEout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.hEout
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.hS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.hS
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.hT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.hT
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.hcont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.hcont
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.hdet_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.hdet_in
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.hdet_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.hdet_out
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.hjump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.hjump
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.hrin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.hrin
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.hrin_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.hrin_pos
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.hrout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.hrout
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.hrout_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.hrout_pos
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.mk.sizeOf_spec
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.hF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.hF
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.hG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.hG
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.hLdef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.hLdef
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.hLpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.hLpos
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.hW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.hW
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.hv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.hv
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.hv0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.hv0
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.hvinf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.hvinf
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.hvz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.hvz
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.hα' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.hα
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.hη' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.hη
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.int_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.int_J
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.int_Wm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.int_Wm
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.int_Wmz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.int_Wmz
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.int_Wv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.int_Wv
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.int_Wz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.int_Wz
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.int_Wφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.int_Wφ
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.int_Wφv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.int_Wφv
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.int_frj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.int_frj
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.int_jx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.int_jx
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.int_wv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.int_wv
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.mk.sizeOf_spec
/--
info: 'NullPenrose.Degree.IsCompactMapOn.continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.IsCompactMapOn.continuousOn
/--
info: 'NullPenrose.Degree.IsCompactMapOn.exists_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.IsCompactMapOn.exists_isCompact
/--
info: 'NullPenrose.DelayAndDegree.CritFit.crit2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.CritFit.crit2
/--
info: 'NullPenrose.DelayAndDegree.CritFit.fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.CritFit.fit
/--
info: 'NullPenrose.DelayAndDegree.CritFit.hCE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.CritFit.hCE
/--
info: 'NullPenrose.DelayAndDegree.CritFit.hC₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.CritFit.hC₁
/--
info: 'NullPenrose.DelayAndDegree.CritFit.hC₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.CritFit.hC₂
/--
info: 'NullPenrose.DelayAndDegree.CritFit.homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.CritFit.homotopy
/--
info: 'NullPenrose.DelayAndDegree.CritFit.hu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.CritFit.hu
/--
info: 'NullPenrose.DelayAndDegree.CritFit.int_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.CritFit.int_T
/--
info: 'NullPenrose.DelayAndDegree.CritFit.int_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.CritFit.int_c
/--
info: 'NullPenrose.DelayAndDegree.CritFit.int_invL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.CritFit.int_invL
/--
info: 'NullPenrose.DelayAndDegree.CritFit.meas_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.CritFit.meas_c
/--
info: 'NullPenrose.DelayAndDegree.CritFit.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.CritFit.mk.sizeOf_spec
/--
info: 'NullPenrose.DelayAndDegree.CritFit.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.CritFit.sub
/--
info: 'NullPenrose.Fit.FitData.hA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.hA
/--
info: 'NullPenrose.Fit.FitData.havg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.havg
/--
info: 'NullPenrose.Fit.FitData.hub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.hub
/--
info: 'NullPenrose.Fit.FitData.hκ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.hκ
/--
info: 'NullPenrose.Fit.FitData.hκ0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.hκ0
/--
info: 'NullPenrose.Fit.FitData.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.mk.sizeOf_spec
/--
info: 'NullPenrose.Fit.instNonemptyElemE3Sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.instNonemptyElemE3Sph
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.Cm_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.Cm_eq_zero_iff
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.fit_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.fit_mean
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.fit_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.fit_plus
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.ha
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.hcone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.hcone
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.he' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.he
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.int_Cm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.int_Cm
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.int_p0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.int_p0
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.int_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.int_radial
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.int_ri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.int_ri
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.int_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.int_u
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.mk.sizeOf_spec
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.no_uniform_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.no_uniform_current
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hT
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hTu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hTu
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hcof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hcof
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hdet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hdet
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hj0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hj0
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hjc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hjc
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hjtail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hjtail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.htwist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.htwist
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hα' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hα
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hαtail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hαtail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hα₁c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hα₁c
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hα₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hα₂
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hβ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hβ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hβc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hβc
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hβtail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hβtail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hβ₁c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hβ₁c
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hβ₁tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hβ₁tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hβ₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hβ₂
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.mk.sizeOf_spec
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.bochner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.bochner
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.crit2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.crit2
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.fit
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.hCE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.hCE
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.hC₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.hC₁
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.hC₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.hC₂
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.herr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.herr
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.hmax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.hmax
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.hmk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.hmk
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.homotopy
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.hu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.hu
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.int_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.int_T
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.int_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.int_c
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.int_invL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.int_invL
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.meas_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.meas_c
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.mk.sizeOf_spec
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.sub
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.sub_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.sub_max
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.trace
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hKgc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hKgc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hKqc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hKqc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hL
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPw
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPw0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPw0
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPwθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPwθ
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPwθc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPwθc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPwπ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPwπ
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPη' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPη
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPη0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPη0
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPηθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPηθ
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPηθc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPηθc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPηπ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hPηπ
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hR1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hR1
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hT
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hT'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hT'
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hTc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hTc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hTper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hTper
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hTpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hTpos
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hTθc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hTθc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hTφc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hTφc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hWw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hWw
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hWwper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hWwper
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hWwφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hWwφ
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hWwφc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hWwφc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hWη' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hWη
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hWηper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hWηper
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hWηφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hWηφ
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hWηφc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hWηφc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hZ
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hZc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hZc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hbkkc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hbkkc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hcross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hcross
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hdGamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hdGamma
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hdR1c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hdR1c
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hdivZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hdivZ
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hdivZc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hdivZc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hdivw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hdivw
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hdivwc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hdivwc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hduc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hduc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hec
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hg
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hgZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hgZ
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hgb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hgb
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hgbg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hgbg
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hgraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hgraph
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hgu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hgu
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hk2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hk2
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hk2c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hk2c
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hlap
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hlapc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hlapc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hpc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hpc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hpgc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hpgc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hrT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hrT
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hrc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hrc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hu
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hu'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hu'
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.huc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.huc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.huper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.huper
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.huθc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.huθc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.huφc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.huφc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hwg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hwg
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hwk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hwk
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hwkc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hwkc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hwq2c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.hwq2c
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.mk.sizeOf_spec
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.hE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.hE
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.hEc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.hEc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.hE₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.hE₁
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.hE₁c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.hE₁c
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.hE₂c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.hE₂c
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.hT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.hT
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.htail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.htail
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.mk.sizeOf_spec
/--
info: 'NullPenrose.NonzeroImpactAndBalance.SkyFlux.hP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.SkyFlux.hP
/--
info: 'NullPenrose.NonzeroImpactAndBalance.SkyFlux.hP0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.SkyFlux.hP0
/--
info: 'NullPenrose.NonzeroImpactAndBalance.SkyFlux.hPc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.SkyFlux.hPc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.SkyFlux.hPθc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.SkyFlux.hPθc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.SkyFlux.hPπ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.SkyFlux.hPπ
/--
info: 'NullPenrose.NonzeroImpactAndBalance.SkyFlux.hW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.SkyFlux.hW
/--
info: 'NullPenrose.NonzeroImpactAndBalance.SkyFlux.hWc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.SkyFlux.hWc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.SkyFlux.hWper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.SkyFlux.hWper
/--
info: 'NullPenrose.NonzeroImpactAndBalance.SkyFlux.hWφc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.SkyFlux.hWφc
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.capacity
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.cross
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.expand
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.first
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.fit_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.fit_mean
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.fit_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.fit_plus
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.green' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.green
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hC
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hG
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hL
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hLdetH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hLdetH
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.ha
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hb
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hc
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hdivb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hdivb
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hp0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hp0
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hsub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.hsub
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.htan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.htan
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.int_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.int_cross
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.int_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.int_integrand
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.int_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.int_u
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.matter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.matter
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.mk.sizeOf_spec
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.picone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.picone
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.fit_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.fit_mean
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.fit_plus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.fit_plus
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hCm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hCm
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.ha
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hb
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hdet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hdet
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hp0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hp0
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hplus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hplus
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hra' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hra
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hrd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hrd
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hsub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hsub
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.htan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.htan
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.hu
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.int_Cflat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.int_Cflat
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.int_Cmix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.int_Cmix
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.int_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.int_integrand
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.int_p0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.int_p0
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.int_ri' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.int_ri
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.mk.sizeOf_spec
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.transport
/--
info: 'NullPenrose.NonzeroImpactRay.hR0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hR0
/--
info: 'NullPenrose.NonzeroImpactRay.hr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hr
/--
info: 'NullPenrose.NonzeroImpactRay.hα₂c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hα₂c
/--
info: 'NullPenrose.NonzeroImpactRay.hβ₂c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hβ₂c
/--
info: 'NullPenrose.NonzeroImpactRay.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.mk.sizeOf_spec
/--
info: 'NullPenrose.NullConstraints.CoframeJet.hS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.CoframeJet.hS
/--
info: 'NullPenrose.NullConstraints.CoframeJet.hS₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.CoframeJet.hS₀
/--
info: 'NullPenrose.NullConstraints.CoframeJet.hS₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.CoframeJet.hS₁
/--
info: 'NullPenrose.NullConstraints.CoframeJet.hdet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.CoframeJet.hdet
/--
info: 'NullPenrose.NullConstraints.CoframeJet.hΘ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.CoframeJet.hΘ
/--
info: 'NullPenrose.NullConstraints.CoframeJet.hΘ₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.CoframeJet.hΘ₀
/--
info: 'NullPenrose.NullConstraints.CoframeJet.hΘ₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.CoframeJet.hΘ₁
/--
info: 'NullPenrose.NullConstraints.CoframeJet.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.CoframeJet.mk.sizeOf_spec
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.charge
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.cross
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.energy_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.energy_density
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.focus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.focus
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.hQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.hQ
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.hT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.hT
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.haC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.haC
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.hp0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.hp0
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.hr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.hr
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.hr0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.hr0
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.hν' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.hν
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.maxwell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.maxwell
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.mk.sizeOf_spec
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.no_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.no_flux
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.shear_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.shear_free
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.slope
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.fit_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.fit_mean
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.fit_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.fit_plus
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.ha
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.hcone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.hcone
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.he' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.he
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.int_C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.int_C
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.int_Cm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.int_Cm
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.int_p0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.int_p0
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.int_ri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.int_ri
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.int_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.int_u
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.mk.sizeOf_spec
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hT
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hfocus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hfocus
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hj0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hj0
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hjc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hjc
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hjtail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hjtail
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hpos
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hr
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hr₁c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hr₁c
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.htail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.htail
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.mk.sizeOf_spec
/--
info: 'NullPenrose.RoundRay.IsRound.hu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.hu
/--
info: 'NullPenrose.RoundRay.IsRound.hα' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.hα
/--
info: 'NullPenrose.RoundRay.IsRound.hα₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.hα₁
/--
info: 'NullPenrose.RoundRay.IsRound.hβ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.hβ
/--
info: 'NullPenrose.RoundRay.IsRound.hβ₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.hβ₁
/--
info: 'NullPenrose.Schwarzschild.IsRay.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.ha
/--
info: 'NullPenrose.Schwarzschild.IsRay.hd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.hd
/--
info: 'NullPenrose.Schwarzschild.IsRay.hd0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.hd0
/--
info: 'NullPenrose.Schwarzschild.IsRay.hderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.hderiv
/--
info: 'NullPenrose.Schwarzschild.IsRay.hge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.hge
/--
info: 'NullPenrose.Schwarzschild.Subcrit.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.ha
/--
info: 'NullPenrose.Schwarzschild.Subcrit.hd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.hd
/--
info: 'NullPenrose.Schwarzschild.Subcrit.hd0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.hd0
/--
info: 'NullPenrose.Characteristic.Momentum.Aligned.Kray_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Aligned.Kray_eq
/--
info: 'NullPenrose.Characteristic.Momentum.Aligned.dtest_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Aligned.dtest_eq
/--
info: 'NullPenrose.Characteristic.Momentum.Aligned.hH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Aligned.hH
/--
info: 'NullPenrose.Characteristic.Momentum.Aligned.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Aligned.ha
/--
info: 'NullPenrose.Characteristic.Momentum.Aligned.hd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Aligned.hd
/--
info: 'NullPenrose.Characteristic.Momentum.Aligned.hy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Aligned.hy
/--
info: 'NullPenrose.Characteristic.Momentum.Aligned.kap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Aligned.kap_eq
/--
info: 'NullPenrose.Characteristic.Momentum.Aligned.ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Aligned.ray
/--
info: 'NullPenrose.Characteristic.Momentum.Aligned.test_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Aligned.test_eq
/--
info: 'NullPenrose.Characteristic.Momentum.Represents.components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Represents.components
/--
info: 'NullPenrose.Characteristic.Momentum.Represents.entries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Represents.entries
/--
info: 'NullPenrose.Characteristic.Momentum.Represents.matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Represents.matrix
/--
info: 'NullPenrose.Characteristic.Momentum.Represents.normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Represents.normal
/--
info: 'NullPenrose.Characteristic.Momentum.Represents.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Represents.tangent
/--
info: 'NullPenrose.Characteristic.Momentum.adj_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.adj_adj
/--
info: 'NullPenrose.Characteristic.Momentum.dtest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.dtest
/--
info: 'NullPenrose.Characteristic.Momentum.dtest_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.dtest_apply
/--
info: 'NullPenrose.Characteristic.Momentum.dtest_components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.dtest_components
/--
info: 'NullPenrose.Characteristic.Momentum.ehat_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.ehat_dot
/--
info: 'NullPenrose.Characteristic.Momentum.ehat_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.ehat_tan
/--
info: 'NullPenrose.Characteristic.Momentum.hat_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.hat_frame
/--
info: 'NullPenrose.Characteristic.Momentum.leibniz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.leibniz
/--
info: 'NullPenrose.Characteristic.Momentum.leibniz_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.leibniz_entry
/--
info: 'NullPenrose.Characteristic.Momentum.rotated_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.rotated_frame
/--
info: 'NullPenrose.Characteristic.Momentum.test_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.test_eq
/--
info: 'NullPenrose.Characteristic.Momentum.trace_hat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.trace_hat
/--
info: 'NullPenrose.Characteristic.Momentum.trace_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.trace_rot
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.hT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.hT
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.hj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.hj
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.hu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.hu
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.hα' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.hα
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.hα₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.hα₁
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.hβ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.hβ
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.hβ₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.hβ₁
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.hμ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.hμ
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.hμ0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.hμ0
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.fit_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.fit_mean
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.fit_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.fit_plus
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hCv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hCv
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.ha
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hb
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hp0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hp0
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hp0c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hp0c
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hsub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hsub
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.htan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.htan
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hu
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hupos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hupos
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hΛc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hΛc
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hκ0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hκ0
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hκc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hκc
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hκu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hκu
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.mk.sizeOf_spec
/--
info: 'NullPenrose.Characteristic.Momentum.Joint.matching' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Joint.matching
/--
info: 'NullPenrose.Characteristic.Momentum.Joint.ofContinuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Joint.ofContinuous
/--
info: 'NullPenrose.Characteristic.Momentum.L_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.L_mixed
/--
info: 'NullPenrose.Characteristic.Momentum.P_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.P_eq
/--
info: 'NullPenrose.Characteristic.Momentum.P_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.P_norm
/--
info: 'NullPenrose.Characteristic.Momentum.P_rhs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.P_rhs
/--
info: 'NullPenrose.Characteristic.Momentum.Xi_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Xi_integral
/--
info: 'NullPenrose.Characteristic.Momentum.continuousOn_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.continuousOn_difference
/--
info: 'NullPenrose.Characteristic.Momentum.continuousOn_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.continuousOn_frame
/--
info: 'NullPenrose.Characteristic.Momentum.cross_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.cross_bound
/--
info: 'NullPenrose.Characteristic.Momentum.current_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.current_eq
/--
info: 'NullPenrose.Characteristic.Momentum.current_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.current_nonneg
/--
info: 'NullPenrose.Characteristic.Momentum.exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.exchange
/--
info: 'NullPenrose.Characteristic.Momentum.flat_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.flat_tail
/--
info: 'NullPenrose.Characteristic.Momentum.frame_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.frame_deriv
/--
info: 'NullPenrose.Characteristic.Momentum.frame_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.frame_det
/--
info: 'NullPenrose.Characteristic.Momentum.frame_optical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.frame_optical
/--
info: 'NullPenrose.Characteristic.Momentum.frame_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.frame_tail
/--
info: 'NullPenrose.Characteristic.Momentum.hasDerivAt_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.hasDerivAt_difference
/--
info: 'NullPenrose.Characteristic.Momentum.hasDerivAt_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.hasDerivAt_primitive
/--
info: 'NullPenrose.Characteristic.Momentum.integrable_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.integrable_cross
/--
info: 'NullPenrose.Characteristic.Momentum.integrable_current' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.integrable_current
/--
info: 'NullPenrose.Characteristic.Momentum.integrable_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.integrable_rho
/--
info: 'NullPenrose.Characteristic.Momentum.jump_entries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.jump_entries
/--
info: 'NullPenrose.Characteristic.Momentum.matter_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.matter_le
/--
info: 'NullPenrose.Characteristic.Momentum.optical_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.optical_symm
/--
info: 'NullPenrose.Characteristic.Momentum.primitive_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.primitive_deriv
/--
info: 'NullPenrose.Characteristic.Momentum.primitive_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.primitive_tail
/--
info: 'NullPenrose.Characteristic.Momentum.primitive_vanishing_sequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.primitive_vanishing_sequence
/--
info: 'NullPenrose.Characteristic.Momentum.primitive_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.primitive_zero
/--
info: 'NullPenrose.Characteristic.Momentum.radial_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.radial_pairing
/--
info: 'NullPenrose.Characteristic.Momentum.trace_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.trace_match
/--
info: 'NullPenrose.Characteristic.Momentum.vanishing_sequence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.vanishing_sequence
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.axisymmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.axisymmetric
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.coframeSky_eθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.coframeSky_eθ
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.coframeSky_eφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.coframeSky_eφ
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.coframeSky_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.coframeSky_tangent
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.const_on_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.const_on_parallel
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.continuous_coframeSky' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.continuous_coframeSky
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.continuous_skyGradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.continuous_skyGradient
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.continuous_κSky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.continuous_κSky
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.continuous_μSky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.continuous_μSky
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.currentSky_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.currentSky_continuous
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.currentSky_nVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.currentSky_nVec
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.currentSky_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.currentSky_tangent
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.fderiv_uW_angular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.fderiv_uW_angular
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.fittedHeight_differentiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.fittedHeight_differentiable
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.gradS_uW_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.gradS_uW_axis
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.h_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.h_pos
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.phSky_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.phSky_pos
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.ray_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.ray_sq
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.skyGradient_nVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.skyGradient_nVec
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.w_eφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.w_eφ
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witness_global' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witness_global
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witness_momentum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witness_momentum
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witness_poles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witness_poles
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.wθ_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.wθ_flux
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.wθ_flux_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.wθ_flux_deriv
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.wφ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.wφ_zero
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.Λ_eθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.Λ_eθ
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.κSky_nVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.κSky_nVec
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.μSky_nVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.μSky_nVec
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.σ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.σ_pos
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.bW_dot_eθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.bW_dot_eθ
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.bW_dot_eφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.bW_dot_eφ
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.continuous_Ap_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.continuous_Ap_comp
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.gradS_uW_equator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.gradS_uW_equator
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.uW_deriv_θ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.uW_deriv_θ
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witness_Cv_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witness_Cv_tangent
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.exchange
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.fit_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.fit_mean
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.fit_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.fit_plus
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hH
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hZ
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hZb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hZb
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.ha
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hb
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hcone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hcone
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hflat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hflat
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hflatb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hflatb
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hp0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hp0
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hp0c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hp0c
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hra' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hra
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hrd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hrd
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hre
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hri
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hsub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hsub
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.htan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.htan
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hu
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.iC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.iC
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.iR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.iR
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.iX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.iX
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.leibniz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.leibniz
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.lin_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.lin_eq
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.rho' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.rho
/--
info: 'NullPenrose.ShearedSkyTransport.SkyFieldFamily.hcont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.SkyFieldFamily.hcont
/--
info: 'NullPenrose.ShearedSkyTransport.SkyFieldFamily.hd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.SkyFieldFamily.hd
/--
info: 'NullPenrose.ShearedSkyTransport.SkyFieldFamily.htan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.SkyFieldFamily.htan
/--
info: 'NullPenrose.ShearedSkyTransport.SkyFieldFamily.hθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.SkyFieldFamily.hθ
/--
info: 'NullPenrose.ShearedSkyTransport.SkyFieldFamily.hφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.SkyFieldFamily.hφ
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.fit_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.fit_mean
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.fit_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.fit_plus
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.hCv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.hCv
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.ha
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.hb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.hb
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.hp0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.hp0
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.hp0c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.hp0c
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.hsub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.hsub
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.htan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.htan
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.hu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.hu
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.hupos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.hupos
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.mk.sizeOf_spec
/--
info: 'NullPenrose.SphereCalculus.Frame.hu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.hu
/--
info: 'NullPenrose.SphereCalculus.Frame.huv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.huv
/--
info: 'NullPenrose.SphereCalculus.Frame.hv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.hv
/--
info: 'NullPenrose.SphereCalculus.Frame.hx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.hx
/--
info: 'NullPenrose.SphereCalculus.instIsProbabilityMeasureProdRealSkyProb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.instIsProbabilityMeasureProdRealSkyProb
/--
info: 'NullPenrose.SphereGreenOperator.RotFamily.hR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.RotFamily.hR
/--
info: 'NullPenrose.SphereGreenOperator.RotFamily.hR0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.RotFamily.hR0
/--
info: 'NullPenrose.SphereGreenOperator.RotFamily.hcont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.RotFamily.hcont
/--
info: 'NullPenrose.SphereGreenOperator.RotFamily.hdot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.RotFamily.hdot
/--
info: 'NullPenrose.SphereGreenOperator.RotFamily.hinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.RotFamily.hinv
/--
info: 'NullPenrose.SphereGreenOperator.RotFamily.hskew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.RotFamily.hskew
/--
info: 'NullPenrose.SphereGreenOperator.RotFamily.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.RotFamily.mk.sizeOf_spec
/--
info: 'NullPenrose.SphereGreenOperator.SkyRot.hdot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.SkyRot.hdot
/--
info: 'NullPenrose.SphereGreenOperator.SkyRot.hinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.SkyRot.hinv
/--
info: 'NullPenrose.SphereGreenOperator.SkyRot.hmp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.SkyRot.hmp
/--
info: 'NullPenrose.SphereGreenOperator.SkyRot.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.SkyRot.mk.sizeOf_spec
/--
info: 'NullPenrose.SphereGreenOperator.instIsProbabilityMeasureElemE3SphSkyMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.instIsProbabilityMeasureElemE3SphSkyMeasure
/--
info: 'NullPenrose.Squares.RayData.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.RayData.mk.sizeOf_spec
/--
info: 'NullPenrose.Squares.SquaresHyp.capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.capacity
/--
info: 'NullPenrose.Squares.SquaresHyp.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.cross
/--
info: 'NullPenrose.Squares.SquaresHyp.divergence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.divergence
/--
info: 'NullPenrose.Squares.SquaresHyp.expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.expand
/--
info: 'NullPenrose.Squares.SquaresHyp.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.first
/--
info: 'NullPenrose.Squares.SquaresHyp.fit_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.fit_mean
/--
info: 'NullPenrose.Squares.SquaresHyp.fit_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.fit_plus
/--
info: 'NullPenrose.Squares.SquaresHyp.green' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.green
/--
info: 'NullPenrose.Squares.SquaresHyp.hL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.hL
/--
info: 'NullPenrose.Squares.SquaresHyp.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.ha
/--
info: 'NullPenrose.Squares.SquaresHyp.int_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.int_c
/--
info: 'NullPenrose.Squares.SquaresHyp.int_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.int_cross
/--
info: 'NullPenrose.Squares.SquaresHyp.int_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.int_div
/--
info: 'NullPenrose.Squares.SquaresHyp.int_integrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.int_integrand
/--
info: 'NullPenrose.Squares.SquaresHyp.int_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.int_u
/--
info: 'NullPenrose.Squares.SquaresHyp.matter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.matter
/--
info: 'NullPenrose.Squares.SquaresHyp.picone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.picone
/--
info: 'NullPenrose.Theorem12Fit.FitApriori.hκs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.FitApriori.hκs
/--
info: 'NullPenrose.Theorem12Fit.FitApriori.hκs0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.FitApriori.hκs0
/--
info: 'NullPenrose.Theorem12Fit.FitApriori.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.FitApriori.mk.sizeOf_spec
/--
info: 'NullPenrose.Theorem12Fit.FitApriori.uniq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.FitApriori.uniq
/--
info: 'NullPenrose.Theorem12Fit.FitApriori.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.FitApriori.upper
/--
info: 'NullPenrose.Theorem12Fit.RoundDatum.hA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.RoundDatum.hA
/--
info: 'NullPenrose.Theorem12Fit.RoundDatum.hCv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.RoundDatum.hCv
/--
info: 'NullPenrose.Theorem12Fit.RoundDatum.hp0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.RoundDatum.hp0
/--
info: 'NullPenrose.Theorem12Fit.RoundDatum.hp0c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.RoundDatum.hp0c
/--
info: 'NullPenrose.Theorem12Fit.RoundDatum.huA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.RoundDatum.huA
/--
info: 'NullPenrose.Theorem12Fit.RoundDatum.huApos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.RoundDatum.huApos
/--
info: 'NullPenrose.Theorem12Fit.RoundDatum.hκ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.RoundDatum.hκ
/--
info: 'NullPenrose.Theorem12Fit.RoundDatum.hκ0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.RoundDatum.hκ0
/--
info: 'NullPenrose.Theorem12Fit.RoundDatum.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.RoundDatum.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.ads_affine_of_averaged_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ads_affine_of_averaged_equality
/--
info: 'NullPenrose.Uniformization.ads_cross_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ads_cross_trace
/--
info: 'NullPenrose.Uniformization.ads_round_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ads_round_witness
/--
info: 'NullPenrose.Uniformization.ads_zero_of_affine_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ads_zero_of_affine_cost
/--
info: 'NullPenrose.Uniformization.affineCost_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.affineCost_lower
/--
info: 'NullPenrose.Uniformization.affineDelay_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.affineDelay_hasDerivAt
/--
info: 'NullPenrose.Uniformization.affineDelay_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.affineDelay_mono
/--
info: 'NullPenrose.Uniformization.cubic_change_of_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.cubic_change_of_sky
/--
info: 'NullPenrose.Uniformization.cubic_profile_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.cubic_profile_rigidity
/--
info: 'NullPenrose.Uniformization.fixed_cubic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.fixed_cubic_bound
/--
info: 'NullPenrose.Uniformization.focusing_sources_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.focusing_sources_vanish
/--
info: 'NullPenrose.Uniformization.round_sky_full_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.round_sky_full_support
/--
info: 'NullPenrose.Uniformization.shifted_current_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.shifted_current_integral
/--
info: 'NullPenrose.Uniformization.ChargedFGEnd.corrD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedFGEnd.corrD
/--
info: 'NullPenrose.Uniformization.ChargedFGEnd.corrE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedFGEnd.corrE
/--
info: 'NullPenrose.Uniformization.ChargedFGEnd.curvature' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedFGEnd.curvature
/--
info: 'NullPenrose.Uniformization.ChargedFGEnd.finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedFGEnd.finite
/--
info: 'NullPenrose.Uniformization.ChargedFGEnd.hCc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedFGEnd.hCc
/--
info: 'NullPenrose.Uniformization.ChargedFGEnd.haC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedFGEnd.haC
/--
info: 'NullPenrose.Uniformization.ChargedFGEnd.hν' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedFGEnd.hν
/--
info: 'NullPenrose.Uniformization.ChargedFGEnd.limaC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedFGEnd.limaC
/--
info: 'NullPenrose.Uniformization.ChargedFGEnd.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedFGEnd.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.ChargedLuminosityEnd.corrD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedLuminosityEnd.corrD
/--
info: 'NullPenrose.Uniformization.ChargedLuminosityEnd.corrE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedLuminosityEnd.corrE
/--
info: 'NullPenrose.Uniformization.ChargedLuminosityEnd.finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedLuminosityEnd.finite
/--
info: 'NullPenrose.Uniformization.ChargedLuminosityEnd.haC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedLuminosityEnd.haC
/--
info: 'NullPenrose.Uniformization.ChargedLuminosityEnd.heL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedLuminosityEnd.heL
/--
info: 'NullPenrose.Uniformization.ChargedLuminosityEnd.int_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedLuminosityEnd.int_e
/--
info: 'NullPenrose.Uniformization.ChargedLuminosityEnd.limaC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedLuminosityEnd.limaC
/--
info: 'NullPenrose.Uniformization.ChargedLuminosityEnd.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedLuminosityEnd.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.FGEnd.hC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.hC
/--
info: 'NullPenrose.Uniformization.FGEnd.hF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.hF
/--
info: 'NullPenrose.Uniformization.FGEnd.hFi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.hFi
/--
info: 'NullPenrose.Uniformization.FGEnd.hHi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.hHi
/--
info: 'NullPenrose.Uniformization.FGEnd.hL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.hL
/--
info: 'NullPenrose.Uniformization.FGEnd.hM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.hM
/--
info: 'NullPenrose.Uniformization.FGEnd.hn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.hn
/--
info: 'NullPenrose.Uniformization.FGEnd.hnb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.hnb
/--
info: 'NullPenrose.Uniformization.FGEnd.hq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.hq
/--
info: 'NullPenrose.Uniformization.FGEnd.hqm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.hqm
/--
info: 'NullPenrose.Uniformization.FGEnd.hqpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.hqpos
/--
info: 'NullPenrose.Uniformization.FGEnd.hz₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.hz₀
/--
info: 'NullPenrose.Uniformization.FGEnd.hz₀1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.hz₀1
/--
info: 'NullPenrose.Uniformization.FGEnd.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.FGEnd.prob' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.prob
/--
info: 'NullPenrose.Uniformization.LuminosityEnd.errD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.LuminosityEnd.errD
/--
info: 'NullPenrose.Uniformization.LuminosityEnd.errE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.LuminosityEnd.errE
/--
info: 'NullPenrose.Uniformization.LuminosityEnd.err_lim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.LuminosityEnd.err_lim
/--
info: 'NullPenrose.Uniformization.LuminosityEnd.hDz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.LuminosityEnd.hDz
/--
info: 'NullPenrose.Uniformization.LuminosityEnd.hEz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.LuminosityEnd.hEz
/--
info: 'NullPenrose.Uniformization.LuminosityEnd.hR₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.LuminosityEnd.hR₀
/--
info: 'NullPenrose.Uniformization.LuminosityEnd.intD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.LuminosityEnd.intD
/--
info: 'NullPenrose.Uniformization.LuminosityEnd.intE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.LuminosityEnd.intE
/--
info: 'NullPenrose.Uniformization.LuminosityEnd.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.LuminosityEnd.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.FGCuts.boundary_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.boundary_charge
/--
info: 'NullPenrose.Uniformization.FGCuts.boundary_penrose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.boundary_penrose
/--
info: 'NullPenrose.Uniformization.FGCuts.continuous_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.continuous_flux
/--
info: 'NullPenrose.Uniformization.FGCuts.density_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.density_eq
/--
info: 'NullPenrose.Uniformization.FGCuts.flux_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.flux_expansion
/--
info: 'NullPenrose.Uniformization.FGCuts.hC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.hC
/--
info: 'NullPenrose.Uniformization.FGCuts.hD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.hD
/--
info: 'NullPenrose.Uniformization.FGCuts.hK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.hK
/--
info: 'NullPenrose.Uniformization.FGCuts.hL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.hL
/--
info: 'NullPenrose.Uniformization.FGCuts.hT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.hT
/--
info: 'NullPenrose.Uniformization.FGCuts.hU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.hU
/--
info: 'NullPenrose.Uniformization.FGCuts.hZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.hZ
/--
info: 'NullPenrose.Uniformization.FGCuts.hscale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.hscale
/--
info: 'NullPenrose.Uniformization.FGCuts.hz₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.hz₀
/--
info: 'NullPenrose.Uniformization.FGCuts.hz₀1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.hz₀1
/--
info: 'NullPenrose.Uniformization.FGCuts.integrable_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.integrable_density
/--
info: 'NullPenrose.Uniformization.FGCuts.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGCuts.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.angular_trace_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.angular_trace_expansion
/--
info: 'NullPenrose.Uniformization.fgFlux_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.fgFlux_bound
/--
info: 'NullPenrose.Uniformization.roundFGCuts_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.roundFGCuts_density
/--
info: 'NullPenrose.Uniformization.roundT_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.roundT_estimate
/--
info: 'NullPenrose.Uniformization.roundX_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.roundX_estimates
/--
info: 'NullPenrose.Uniformization.scaled_radius_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.scaled_radius_cube
/--
info: 'NullPenrose.Uniformization.SphericalExp.cc_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.cc_sq
/--
info: 'NullPenrose.Uniformization.SphericalExp.cc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.cc_zero
/--
info: 'NullPenrose.Uniformization.SphericalExp.contDiff_cc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.contDiff_cc
/--
info: 'NullPenrose.Uniformization.SphericalExp.contDiff_expOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.contDiff_expOp
/--
info: 'NullPenrose.Uniformization.SphericalExp.contDiff_osc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.contDiff_osc
/--
info: 'NullPenrose.Uniformization.SphericalExp.contDiff_skyExp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.contDiff_skyExp
/--
info: 'NullPenrose.Uniformization.SphericalExp.contDiff_ss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.contDiff_ss
/--
info: 'NullPenrose.Uniformization.SphericalExp.d2_skyExp_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.d2_skyExp_zero
/--
info: 'NullPenrose.Uniformization.SphericalExp.d_skyExp_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.d_skyExp_zero
/--
info: 'NullPenrose.Uniformization.SphericalExp.evalV_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.evalV_apply
/--
info: 'NullPenrose.Uniformization.SphericalExp.eval_cc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.eval_cc
/--
info: 'NullPenrose.Uniformization.SphericalExp.eval_d_skyExp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.eval_d_skyExp
/--
info: 'NullPenrose.Uniformization.SphericalExp.eval_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.eval_dot
/--
info: 'NullPenrose.Uniformization.SphericalExp.eval_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.eval_flow
/--
info: 'NullPenrose.Uniformization.SphericalExp.eval_skyExp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.eval_skyExp
/--
info: 'NullPenrose.Uniformization.SphericalExp.eval_ss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.eval_ss
/--
info: 'NullPenrose.Uniformization.SphericalExp.exp_apply_of_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.exp_apply_of_solution
/--
info: 'NullPenrose.Uniformization.SphericalExp.line_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.line_deriv
/--
info: 'NullPenrose.Uniformization.SphericalExp.osc_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.osc_apply
/--
info: 'NullPenrose.Uniformization.SphericalExp.skyExp_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.skyExp_real
/--
info: 'NullPenrose.Uniformization.SphericalExp.skyExp_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.skyExp_zero
/--
info: 'NullPenrose.Uniformization.SphericalExp.ss_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.ss_sq
/--
info: 'NullPenrose.Uniformization.SphericalExp.ss_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.SphericalExp.ss_zero
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.equality_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.equality_iff
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_bulkNM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_bulkNM
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.qα_zero_of_PicBulk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.qα_zero_of_PicBulk
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.rigid_of_zero_squares' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.rigid_of_zero_squares
/--
info: 'NullPenrose.Characteristic.Boost.act_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.act_C2
/--
info: 'NullPenrose.Characteristic.Boost.act_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.act_inverse
/--
info: 'NullPenrose.Characteristic.Boost.act_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.act_joint
/--
info: 'NullPenrose.Characteristic.Boost.act_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.act_unit
/--
info: 'NullPenrose.Characteristic.Boost.act_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.act_zero
/--
info: 'NullPenrose.Characteristic.Boost.axis_num' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.axis_num
/--
info: 'NullPenrose.Characteristic.Boost.conformal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.conformal
/--
info: 'NullPenrose.Characteristic.Boost.d_act_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.d_act_tan
/--
info: 'NullPenrose.Characteristic.Boost.d_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.d_axis
/--
info: 'NullPenrose.Characteristic.Boost.d_fac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.d_fac
/--
info: 'NullPenrose.Characteristic.Boost.d_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.d_field
/--
info: 'NullPenrose.Characteristic.Boost.d_num' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.d_num
/--
info: 'NullPenrose.Characteristic.Boost.d_num_act' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.d_num_act
/--
info: 'NullPenrose.Characteristic.Boost.d_num_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.d_num_decomp
/--
info: 'NullPenrose.Characteristic.Boost.d_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.d_raw
/--
info: 'NullPenrose.Characteristic.Boost.div_drift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.div_drift
/--
info: 'NullPenrose.Characteristic.Boost.div_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.div_field
/--
info: 'NullPenrose.Characteristic.Boost.dot_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.dot_sq
/--
info: 'NullPenrose.Characteristic.Boost.drift_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.drift_C2
/--
info: 'NullPenrose.Characteristic.Boost.drift_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.drift_tangent
/--
info: 'NullPenrose.Characteristic.Boost.fac_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.fac_C2
/--
info: 'NullPenrose.Characteristic.Boost.fac_act' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.fac_act
/--
info: 'NullPenrose.Characteristic.Boost.fac_drift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.fac_drift
/--
info: 'NullPenrose.Characteristic.Boost.fac_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.fac_eq
/--
info: 'NullPenrose.Characteristic.Boost.fac_eq_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.fac_eq_local
/--
info: 'NullPenrose.Characteristic.Boost.fac_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.fac_inverse
/--
info: 'NullPenrose.Characteristic.Boost.fac_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.fac_joint
/--
info: 'NullPenrose.Characteristic.Boost.fac_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.fac_pos
/--
info: 'NullPenrose.Characteristic.Boost.fac_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.fac_zero
/--
info: 'NullPenrose.Characteristic.Boost.field_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.field_C2
/--
info: 'NullPenrose.Characteristic.Boost.field_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.field_tangent
/--
info: 'NullPenrose.Characteristic.Boost.grad_fac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.grad_fac
/--
info: 'NullPenrose.Characteristic.Boost.grad_fac_drift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.grad_fac_drift
/--
info: 'NullPenrose.Characteristic.Boost.grad_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.grad_sq
/--
info: 'NullPenrose.Characteristic.Boost.grad_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.grad_sq_le
/--
info: 'NullPenrose.Characteristic.Boost.num_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.num_C2
/--
info: 'NullPenrose.Characteristic.Boost.num_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.num_joint
/--
info: 'NullPenrose.Characteristic.Boost.num_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.num_sq
/--
info: 'NullPenrose.Characteristic.Boost.raw_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.raw_C2
/--
info: 'NullPenrose.Characteristic.Boost.raw_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.raw_bound
/--
info: 'NullPenrose.Characteristic.Boost.raw_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.raw_joint
/--
info: 'NullPenrose.Uniformization.GeometricPullback.Jets.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.Jets.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.GeometricPullback.Represents.diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.Represents.diff
/--
info: 'NullPenrose.Uniformization.GeometricPullback.Represents.field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.Represents.field
/--
info: 'NullPenrose.Uniformization.GeometricPullback.Represents.left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.Represents.left
/--
info: 'NullPenrose.Uniformization.GeometricPullback.Represents.right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.Represents.right
/--
info: 'NullPenrose.Uniformization.GeometricPullback.deriv_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.deriv_dot
/--
info: 'NullPenrose.Uniformization.GeometricPullback.eval_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.eval_exp
/--
info: 'NullPenrose.Uniformization.GeometricPullback.eval_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.eval_pull
/--
info: 'NullPenrose.Uniformization.GeometricPullback.eval_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.eval_variation
/--
info: 'NullPenrose.Uniformization.GeometricPullback.fderiv_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.fderiv_move
/--
info: 'NullPenrose.Uniformization.GeometricPullback.line_conformal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.line_conformal
/--
info: 'NullPenrose.Uniformization.GeometricPullback.line_moved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.line_moved
/--
info: 'NullPenrose.Uniformization.GeometricPullback.local_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.local_pull
/--
info: 'NullPenrose.Uniformization.GeometricPullback.move_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.move_unit
/--
info: 'NullPenrose.Uniformization.GeometricPullback.moved_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.moved_zero
/--
info: 'NullPenrose.Uniformization.GeometricPullback.pull_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.pull_fderiv
/--
info: 'NullPenrose.Uniformization.GeometricPullback.pull_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.pull_zero
/--
info: 'NullPenrose.Uniformization.GeometricPullback.smooth_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.smooth_move
/--
info: 'NullPenrose.Uniformization.GeometricPullback.smooth_moved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.smooth_moved
/--
info: 'NullPenrose.Uniformization.GeometricPullback.smooth_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.GeometricPullback.smooth_pull
/--
info: 'NullPenrose.Characteristic.Boost.area_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.area_invariant
/--
info: 'NullPenrose.Characteristic.Boost.beckner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.beckner
/--
info: 'NullPenrose.Characteristic.Boost.beckner_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.beckner_rigid
/--
info: 'NullPenrose.Characteristic.Boost.cost_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.cost_C1
/--
info: 'NullPenrose.Characteristic.Boost.cost_transform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.cost_transform
/--
info: 'NullPenrose.Characteristic.Boost.cube_transform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.cube_transform
/--
info: 'NullPenrose.Characteristic.Boost.minimizing_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.minimizing_price
/--
info: 'NullPenrose.Characteristic.Boost.radius_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.radius_C2
/--
info: 'NullPenrose.Characteristic.Boost.radius_act' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.radius_act
/--
info: 'NullPenrose.Characteristic.Boost.radius_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.radius_pos
/--
info: 'NullPenrose.Characteristic.Boost.scaled_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.scaled_C2
/--
info: 'NullPenrose.Characteristic.Boost.scaled_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.scaled_pos
/--
info: 'NullPenrose.Characteristic.Boost.weightedCost_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.weightedCost_C1
/--
info: 'NullPenrose.Characteristic.Boost.weighted_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.weighted_bound
/--
info: 'NullPenrose.Characteristic.Boost.weighted_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.weighted_cube
/--
info: 'NullPenrose.Characteristic.Boost.weighted_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.weighted_rigid
/--
info: 'NullPenrose.Characteristic.Boost.act_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.act_deriv
/--
info: 'NullPenrose.Characteristic.Boost.density_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.density_C1
/--
info: 'NullPenrose.Characteristic.Boost.density_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.density_line
/--
info: 'NullPenrose.Characteristic.Boost.density_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.density_rate
/--
info: 'NullPenrose.Characteristic.Boost.density_rate_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.density_rate_zero
/--
info: 'NullPenrose.Characteristic.Boost.deriv_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.deriv_sky
/--
info: 'NullPenrose.Characteristic.Boost.fac_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.fac_deriv
/--
info: 'NullPenrose.Characteristic.Boost.height_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.height_deriv
/--
info: 'NullPenrose.Characteristic.Boost.integral_comp_act' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.integral_comp_act
/--
info: 'NullPenrose.Characteristic.Boost.inverse_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.inverse_mean
/--
info: 'NullPenrose.Characteristic.Boost.line_center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.line_center
/--
info: 'NullPenrose.Characteristic.Boost.line_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.line_deriv
/--
info: 'NullPenrose.Characteristic.Boost.num_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.num_deriv
/--
info: 'NullPenrose.Characteristic.ChargedSheet.chargeGap_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.chargeGap_cont
/--
info: 'NullPenrose.Characteristic.ChargedSheet.chargeGap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.chargeGap_eq
/--
info: 'NullPenrose.Characteristic.ChargedSheet.chargeGap_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.chargeGap_mean
/--
info: 'NullPenrose.Characteristic.ChargedSheet.chargeGap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.chargeGap_nonneg
/--
info: 'NullPenrose.Characteristic.ChargedSheet.chargeGap_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.chargeGap_rest
/--
info: 'NullPenrose.Characteristic.ChargedSheet.chargeGap_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.chargeGap_zero_iff
/--
info: 'NullPenrose.Characteristic.ChargedSheet.charge_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.charge_eq_iff
/--
info: 'NullPenrose.Characteristic.ChargedSheet.charge_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.charge_ge
/--
info: 'NullPenrose.Characteristic.ChargedSheet.charge_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.charge_square
/--
info: 'NullPenrose.Characteristic.ChargedSheet.cq_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.cq_rest
/--
info: 'NullPenrose.Characteristic.ChargedSheet.invariant_phi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.invariant_phi
/--
info: 'NullPenrose.Characteristic.ChargedSheet.pair_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.pair_ge
/--
info: 'NullPenrose.Characteristic.ChargedSheet.pair_phi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.pair_phi
/--
info: 'NullPenrose.Characteristic.ChargedSheet.pair_phi_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.pair_phi_iff
/--
info: 'NullPenrose.Characteristic.ChargedSheet.pair_threshold_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.pair_threshold_iff
/--
info: 'NullPenrose.Characteristic.ChargedSheet.restP_coulomb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.restP_coulomb
/--
info: 'NullPenrose.Characteristic.ChargedSheet.rest_of_rn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.rest_of_rn
/--
info: 'NullPenrose.Characteristic.ChargedSheet.rn_of_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.rn_of_rest
/--
info: 'NullPenrose.Characteristic.ChargedSheet.thm_charged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.thm_charged
/--
info: 'NullPenrose.Characteristic.ChargedSheet.thm_charged_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.thm_charged_eq_iff
/--
info: 'NullPenrose.Characteristic.ChargedSheet.thm_charged_rn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.thm_charged_rn
/--
info: 'NullPenrose.Characteristic.ChargedSheet.Ech_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.Ech_eq
/--
info: 'NullPenrose.Characteristic.ChargedSheet.Iinv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.Iinv_eq
/--
info: 'NullPenrose.Characteristic.ChargedSheet.Qc_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.Qc_sq
/--
info: 'NullPenrose.Characteristic.ChargedSheet.aspect_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.aspect_cont
/--
info: 'NullPenrose.Characteristic.ChargedSheet.chargeIntegral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.chargeIntegral
/--
info: 'NullPenrose.Characteristic.ChargedSheet.graph_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.graph_cont
/--
info: 'NullPenrose.Characteristic.ChargedSheet.inverse_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.inverse_square
/--
info: 'NullPenrose.Characteristic.ChargedSheet.pair_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.pair_split
/--
info: 'NullPenrose.Characteristic.ChargedSheet.trace_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.trace_cont
/--
info: 'NullPenrose.Characteristic.ChargedSheet.trace_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.trace_eq_iff
/--
info: 'NullPenrose.Characteristic.ChargedSheet.trace_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.trace_gap
/--
info: 'NullPenrose.Characteristic.ChargedSheet.trace_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.trace_ge
/--
info: 'NullPenrose.Characteristic.Collar.Fields.conn_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.conn_C1
/--
info: 'NullPenrose.Characteristic.Collar.Fields.conn_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.conn_affine
/--
info: 'NullPenrose.Characteristic.Collar.Fields.conn_compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.conn_compatible
/--
info: 'NullPenrose.Characteristic.Collar.Fields.conn_ell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.conn_ell
/--
info: 'NullPenrose.Characteristic.Collar.Fields.conn_ell_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.conn_ell_other
/--
info: 'NullPenrose.Characteristic.Collar.Fields.conn_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.conn_metric
/--
info: 'NullPenrose.Characteristic.Collar.Fields.conn_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.conn_other
/--
info: 'NullPenrose.Characteristic.Collar.Fields.conn_screen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.conn_screen
/--
info: 'NullPenrose.Characteristic.Collar.Fields.conn_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.conn_symmetric
/--
info: 'NullPenrose.Characteristic.Collar.Fields.cov_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.cov_tan
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Γ_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Γ_C1
/--
info: 'NullPenrose.Characteristic.Collar.normal_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.normal_correction
/--
info: 'NullPenrose.Characteristic.Collar.sphere_curve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.sphere_curve
/--
info: 'NullPenrose.Characteristic.Collar.tangent_velocity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.tangent_velocity
/--
info: 'NullPenrose.Characteristic.Collar.Fields.conn_ell_general' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.conn_ell_general
/--
info: 'NullPenrose.Characteristic.Collar.Fields.conn_screen_ell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.conn_screen_ell
/--
info: 'NullPenrose.Characteristic.Collar.Fields.conn_screen_general' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.conn_screen_general
/--
info: 'NullPenrose.Characteristic.Collar.Fields.conn_screen_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.conn_screen_other
/--
info: 'NullPenrose.Characteristic.Collar.Fields.conn_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.conn_zero
/--
info: 'NullPenrose.Characteristic.Collar.Fields.curv_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.curv_1
/--
info: 'NullPenrose.Characteristic.Collar.Fields.curv_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.curv_2
/--
info: 'NullPenrose.Characteristic.Collar.Fields.curv_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.curv_3
/--
info: 'NullPenrose.Characteristic.Collar.Fields.curv_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.curv_self
/--
info: 'NullPenrose.Characteristic.Collar.Fields.curv_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.curv_swap
/--
info: 'NullPenrose.Characteristic.Collar.Fields.curvature_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.curvature_cross
/--
info: 'NullPenrose.Characteristic.Collar.Fields.curvature_focus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.curvature_focus
/--
info: 'NullPenrose.Characteristic.Collar.Fields.curvature_mixed_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.curvature_mixed_normal
/--
info: 'NullPenrose.Characteristic.Collar.Fields.curvature_mixed_screen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.curvature_mixed_screen
/--
info: 'NullPenrose.Characteristic.Collar.Fields.curvature_screen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.curvature_screen
/--
info: 'NullPenrose.Characteristic.Collar.Fields.dL_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.dL_read
/--
info: 'NullPenrose.Characteristic.Collar.Fields.dU_ell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.dU_ell
/--
info: 'NullPenrose.Characteristic.Collar.Fields.d_conn_screen_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.d_conn_screen_read
/--
info: 'NullPenrose.Characteristic.Collar.Fields.d_screen_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.d_screen_normal
/--
info: 'NullPenrose.Characteristic.Collar.Fields.d_screen_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.d_screen_tangent
/--
info: 'NullPenrose.Characteristic.Collar.Fields.dpiq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.dpiq
/--
info: 'NullPenrose.Characteristic.Collar.Fields.dq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.dq
/--
info: 'NullPenrose.Characteristic.Collar.Fields.dr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.dr
/--
info: 'NullPenrose.Characteristic.Collar.Fields.foot_ell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.foot_ell
/--
info: 'NullPenrose.Characteristic.Collar.Fields.foot_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.foot_horizontal
/--
info: 'NullPenrose.Characteristic.Collar.Fields.hL1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.hL1
/--
info: 'NullPenrose.Characteristic.Collar.Fields.hUread' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.hUread
/--
info: 'NullPenrose.Characteristic.Collar.Fields.hW1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.hW1
/--
info: 'NullPenrose.Characteristic.Collar.Fields.hp1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.hp1
/--
info: 'NullPenrose.Characteristic.Collar.Fields.hq1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.hq1
/--
info: 'NullPenrose.Characteristic.Collar.d_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.d_dot
/--
info: 'NullPenrose.Characteristic.Collar.d_read_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.d_read_1
/--
info: 'NullPenrose.Characteristic.Collar.d_read_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.d_read_2
/--
info: 'NullPenrose.Characteristic.Collar.d_read_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.d_read_3
/--
info: 'NullPenrose.Characteristic.Collar.d_read_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.d_read_mul
/--
info: 'NullPenrose.Characteristic.Collar.d_read_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.d_read_vec
/--
info: 'NullPenrose.Characteristic.Collar.d_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.d_snd
/--
info: 'NullPenrose.Characteristic.Collar.read_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.read_deriv
/--
info: 'NullPenrose.Characteristic.Collar.Fields.EinsteinLN_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.EinsteinLN_eq
/--
info: 'NullPenrose.Characteristic.Collar.Fields.RicLA_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.RicLA_eq
/--
info: 'NullPenrose.Characteristic.Collar.Fields.RicLL_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.RicLL_eq
/--
info: 'NullPenrose.Characteristic.Collar.Fields.angularDiv_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.angularDiv_cont
/--
info: 'NullPenrose.Characteristic.Collar.Fields.angularDiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.angularDiv_eq
/--
info: 'NullPenrose.Characteristic.Collar.Fields.connection_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.connection_form
/--
info: 'NullPenrose.Characteristic.Collar.Fields.cross_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.cross_trace
/--
info: 'NullPenrose.Characteristic.Collar.Fields.energy_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.energy_cont
/--
info: 'NullPenrose.Characteristic.Collar.Fields.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.energy_eq
/--
info: 'NullPenrose.Characteristic.Collar.Fields.expansion_ell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.expansion_ell
/--
info: 'NullPenrose.Characteristic.Collar.Fields.expansion_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.expansion_other
/--
info: 'NullPenrose.Characteristic.Collar.Fields.form_ell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.form_ell
/--
info: 'NullPenrose.Characteristic.Collar.Fields.form_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.form_other
/--
info: 'NullPenrose.Characteristic.Collar.Fields.screen_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.screen_trace
/--
info: 'NullPenrose.Characteristic.Collar.Fields.dL_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.dL_tangent
/--
info: 'NullPenrose.Characteristic.Collar.Fields.geodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.geodesic
/--
info: 'NullPenrose.Characteristic.Collar.Fields.koszul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.koszul
/--
info: 'NullPenrose.Characteristic.Collar.Fields.metric_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.metric_deriv
/--
info: 'NullPenrose.Characteristic.Collar.Fields.metric_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.metric_line
/--
info: 'NullPenrose.Characteristic.Collar.Fields.read_shift_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.read_shift_C1
/--
info: 'NullPenrose.Characteristic.Collar.Fields.scale_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.scale_deriv
/--
info: 'NullPenrose.Characteristic.Collar.Fields.transverse_geodesic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.transverse_geodesic
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Γ_ell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Γ_ell
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Γ_ell_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Γ_ell_other
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Γ_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Γ_metric
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Γ_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Γ_other
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Γ_screen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Γ_screen
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Γ_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Γ_symmetric
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Γ_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Γ_tan
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Γ_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Γ_unique
/--
info: 'NullPenrose.Characteristic.Collar.along_foot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.along_foot
/--
info: 'NullPenrose.Characteristic.Collar.foot_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.foot_line
/--
info: 'NullPenrose.Characteristic.Collar.line_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.line_deriv
/--
info: 'NullPenrose.Characteristic.Collar.line_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.line_zero
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.mass_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.mass_pos
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.pair_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.pair_eq_iff
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.pair_excess_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.pair_excess_nonneg
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.pair_excess_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.pair_excess_zero
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.pair_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.pair_ge
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.pair_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.pair_split
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.thm_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.thm_finite
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.thm_finite_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.thm_finite_eq_iff
/--
info: 'NullPenrose.Characteristic.Latitude.divided_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.divided_succ
/--
info: 'NullPenrose.Characteristic.Latitude.even_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.even_succ
/--
info: 'NullPenrose.Characteristic.Latitude.midpoint_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.midpoint_estimate
/--
info: 'NullPenrose.Characteristic.Latitude.node_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.node_add
/--
info: 'NullPenrose.Characteristic.Latitude.node_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.node_injective
/--
info: 'NullPenrose.Characteristic.Latitude.node_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.node_interior
/--
info: 'NullPenrose.Characteristic.Latitude.node_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.node_sub
/--
info: 'NullPenrose.Characteristic.Latitude.residual_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.residual_bound
/--
info: 'NullPenrose.Characteristic.Latitude.sum_divided' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.sum_divided
/--
info: 'NullPenrose.Characteristic.Collar.Fields.U_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.U_C1
/--
info: 'NullPenrose.Characteristic.Collar.Fields.U_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.U_slice
/--
info: 'NullPenrose.Characteristic.Collar.Fields.U_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.U_tan
/--
info: 'NullPenrose.Characteristic.Collar.Fields.frame_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.frame_add
/--
info: 'NullPenrose.Characteristic.Collar.Fields.frame_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.frame_left
/--
info: 'NullPenrose.Characteristic.Collar.Fields.frame_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.frame_right
/--
info: 'NullPenrose.Characteristic.Collar.Fields.frame_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.frame_smul
/--
info: 'NullPenrose.Characteristic.Collar.Fields.frame_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.frame_tan
/--
info: 'NullPenrose.Characteristic.Collar.Fields.hL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.hL
/--
info: 'NullPenrose.Characteristic.Collar.Fields.hW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.hW
/--
info: 'NullPenrose.Characteristic.Collar.Fields.hp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.hp
/--
info: 'NullPenrose.Characteristic.Collar.Fields.lorentz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.lorentz
/--
info: 'NullPenrose.Characteristic.Collar.Fields.metric_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.metric_C2
/--
info: 'NullPenrose.Characteristic.Collar.Fields.metric_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.metric_add
/--
info: 'NullPenrose.Characteristic.Collar.Fields.metric_atH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.metric_atH
/--
info: 'NullPenrose.Characteristic.Collar.Fields.metric_expanded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.metric_expanded
/--
info: 'NullPenrose.Characteristic.Collar.Fields.metric_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.metric_smul
/--
info: 'NullPenrose.Characteristic.Collar.Fields.metric_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.metric_symm
/--
info: 'NullPenrose.Characteristic.Collar.Fields.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.mk.sizeOf_spec
/--
info: 'NullPenrose.Characteristic.Collar.Fields.nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.nondegenerate
/--
info: 'NullPenrose.Characteristic.Collar.Fields.null_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.null_pair
/--
info: 'NullPenrose.Characteristic.Collar.Fields.piN_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.piN_C1
/--
info: 'NullPenrose.Characteristic.Collar.Fields.q_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.q_C2
/--
info: 'NullPenrose.Characteristic.Collar.Fields.q_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.q_pos
/--
info: 'NullPenrose.Characteristic.Collar.Fields.r_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.r_C2
/--
info: 'NullPenrose.Characteristic.Collar.Fields.r_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.r_pos
/--
info: 'NullPenrose.Characteristic.Collar.Fields.rho_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.rho_C1
/--
info: 'NullPenrose.Characteristic.Collar.Fields.scale_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.scale_C2
/--
info: 'NullPenrose.Characteristic.Collar.Fields.scale_atH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.scale_atH
/--
info: 'NullPenrose.Characteristic.Collar.Fields.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.scale_pos
/--
info: 'NullPenrose.Characteristic.Collar.Fields.screen_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.screen_metric
/--
info: 'NullPenrose.Characteristic.Collar.Fields.shift_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.shift_C2
/--
info: 'NullPenrose.Characteristic.Collar.Fields.shift_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.shift_tan
/--
info: 'NullPenrose.Characteristic.Collar.Fields.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.tangent
/--
info: 'NullPenrose.Characteristic.Collar.proj_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.proj_eq
/--
info: 'NullPenrose.Characteristic.Collar.proj_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.proj_tan
/--
info: 'NullPenrose.Characteristic.Collar.tan_ell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.tan_ell
/--
info: 'NullPenrose.Characteristic.Collar.tan_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.tan_other
/--
info: 'NullPenrose.Characteristic.Boost.cut_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.cut_C2
/--
info: 'NullPenrose.Characteristic.Boost.cut_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.cut_recover
/--
info: 'NullPenrose.Characteristic.Boost.grad_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.grad_cut
/--
info: 'NullPenrose.Characteristic.Boost.lap_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Boost.lap_cut
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.W_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.W_rest
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.div_transported_rest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.div_transported_rest
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.grad_ua_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.grad_ua_rest
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.pressure_change' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.pressure_change
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.primitive_rest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.primitive_rest
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.restP_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.restP_eq
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.restP_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.restP_vacuum
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.restR_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.restR_eq
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.restR_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.restR_pos
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.restW_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.restW_initial
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.restW_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.restW_zero
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.schwarzschild_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.schwarzschild_iff
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.thm_finite_schwarzschild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.thm_finite_schwarzschild
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.transported_rest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.transported_rest
/--
info: 'NullPenrose.Characteristic.movingSheet_strict_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.movingSheet_strict_invariant
/--
info: 'NullPenrose.Characteristic.SkyDesign.cmean_mode_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.cmean_mode_zero
/--
info: 'NullPenrose.Characteristic.SkyDesign.cmean_rotZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.cmean_rotZ
/--
info: 'NullPenrose.Characteristic.SkyDesign.continuous_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.continuous_mode
/--
info: 'NullPenrose.Characteristic.SkyDesign.east_rotZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.east_rotZ
/--
info: 'NullPenrose.Characteristic.SkyDesign.integrable_angular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.integrable_angular
/--
info: 'NullPenrose.Characteristic.SkyDesign.mode_rotZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.mode_rotZ
/--
info: 'NullPenrose.Characteristic.SkyDesign.phase_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.phase_ne_zero
/--
info: 'NullPenrose.Characteristic.SkyDesign.phase_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.phase_step
/--
info: 'NullPenrose.Characteristic.SkyDesign.phase_step_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.phase_step_mul
/--
info: 'NullPenrose.Characteristic.SkyDesign.point_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.point_height
/--
info: 'NullPenrose.Characteristic.SkyDesign.point_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.point_inj
/--
info: 'NullPenrose.Characteristic.SkyDesign.point_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.point_unit
/--
info: 'NullPenrose.Characteristic.SkyDesign.ratio_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.ratio_ne_one
/--
info: 'NullPenrose.Characteristic.SkyDesign.sum_mode_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.sum_mode_zero
/--
info: 'NullPenrose.Characteristic.SkyDesign.west_rotZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.west_rotZ
/--
info: 'NullPenrose.Characteristic.SkyMomentum.dipole_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyMomentum.dipole_projection
/--
info: 'NullPenrose.Characteristic.SkyMomentum.int_dipole' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyMomentum.int_dipole
/--
info: 'NullPenrose.Characteristic.SkyMomentum.int_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyMomentum.int_pair
/--
info: 'NullPenrose.Characteristic.SkyMomentum.invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyMomentum.invariant
/--
info: 'NullPenrose.Characteristic.SkyMomentum.invariant_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyMomentum.invariant_eq_iff
/--
info: 'NullPenrose.Characteristic.SkyMomentum.opposite_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyMomentum.opposite_axis
/--
info: 'NullPenrose.Characteristic.SkyMomentum.optimizing_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyMomentum.optimizing_pair
/--
info: 'NullPenrose.Characteristic.SkyMomentum.pair_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyMomentum.pair_add
/--
info: 'NullPenrose.Characteristic.SkyMomentum.pair_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyMomentum.pair_eq
/--
info: 'NullPenrose.Characteristic.SkyMomentum.pair_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyMomentum.pair_mass
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.boostFlux_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.boostFlux_C1
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.boostFlux_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.boostFlux_tan
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.cost_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.cost_int
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.cube_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.cube_int
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.defect_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.defect_C1
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.defect_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.defect_int
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.defect_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.defect_nonneg
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.deviation_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.deviation_C1
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.geometricAspect_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.geometricAspect_cont
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.geometric_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.geometric_eq_iff
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.geometric_eq_of_rest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.geometric_eq_of_rest
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.geometric_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.geometric_ge
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.geometric_rigid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.geometric_rigid
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.grad_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.grad_initial
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.grad_zero_of_scaled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.grad_zero_of_scaled
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.initial_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.initial_C2
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.initial_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.initial_eq
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.initial_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.initial_pos
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.shifted_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.shifted_C1
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.shifted_covariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.shifted_covariance
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.shifted_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.shifted_div
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.shifted_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.shifted_tan
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.weighted_aspect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.weighted_aspect
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.weighted_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.weighted_balance
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.weighted_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.weighted_scalar
/--
info: 'NullPenrose.Characteristic.boost_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.boost_square
/--
info: 'NullPenrose.Characteristic.divS_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.divS_sub
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.data
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.energy_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.energy_ge
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.fit_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.fit_mean
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.fit_plus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.fit_plus
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.hdet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.hdet
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.hp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.hp
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.hp0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.hp0
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.hpc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.hpc
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.hplus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.hplus
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.int_Cflat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.int_Cflat
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.int_Cmix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.int_Cmix
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.int_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.int_density
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.int_p0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.int_p0
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.int_ri' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.int_ri
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.mk.sizeOf_spec
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.rigidity
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.squares' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.squares
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.strict_of_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.strict_of_shift
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.P_components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.P_components
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.admissible
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.connection_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.connection_continuous
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.connection_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.connection_ne
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.current_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.current_eq
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.exists_fitted_sheared_impact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.exists_fitted_sheared_impact
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.flux_components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.flux_components
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.flux_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.flux_deriv
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.grad_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.grad_component
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.j_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.j_zero
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.optical_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.optical_eq
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.scalar_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.scalar_law
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.w_components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.w_components
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.w_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.w_diff
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witnessLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witnessLaw
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witnessVectorLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witnessVectorLaw
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.aligned
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.area_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.area_eq
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.determinant_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.determinant_continuous
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.din' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.din
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.dout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.dout
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.expansion
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.graph
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.hD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.hD
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.hT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.hT
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.hU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.hU
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.ha
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.hb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.hb
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.hb1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.hb1
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.hd_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.hd_tail
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.hpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.hpos
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.hsub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.hsub
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.htan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.htan
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.hu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.hu
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.innerJet_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.innerJet_T
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.innerJet_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.innerJet_cont
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.joint
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.jump_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.jump_eq
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.map_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.map_continuous
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.mk.sizeOf_spec
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.outerJet_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.outerJet_eq
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.radius
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.realize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.realize
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.ri_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.ri_continuous
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.rotate_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.rotate_block
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.u_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.u_continuous
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.upos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.upos
/--
info: 'NullPenrose.Characteristic.Momentum.adj_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.adj_affine
/--
info: 'NullPenrose.Characteristic.Momentum.block_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.block_add
/--
info: 'NullPenrose.Characteristic.Momentum.block_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.block_id
/--
info: 'NullPenrose.Characteristic.Momentum.block_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.block_smul
/--
info: 'NullPenrose.Characteristic.Momentum.frame_deriv_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.frame_deriv_left
/--
info: 'NullPenrose.Characteristic.Momentum.jump_of_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.jump_of_expansion
/--
info: 'NullPenrose.Characteristic.Momentum.monotone_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.monotone_excess
/--
info: 'NullPenrose.Characteristic.Momentum.radius_le_intercept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.radius_le_intercept
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.admissible
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.angular_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.angular_integral
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.change_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.change_integrable
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.change_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.change_integral
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.correction_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.correction_tan
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.inside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.inside
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.outside
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.pairing_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.pairing_zero
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.realizes_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.realizes_outer
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.regular
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.split
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.stokes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.stokes
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.xLie_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.xLie_integrable
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.b_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.b_zero
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.density_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.density_ge
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.density_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.density_nonneg
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.impact_and_pressure_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.impact_and_pressure_ae
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.mean_u' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.mean_u
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.p_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.p_zero
/--
info: 'NullPenrose.Characteristic.Momentum.impact_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.impact_zero
/--
info: 'NullPenrose.Characteristic.Momentum.integrable_QzMu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.integrable_QzMu
/--
info: 'NullPenrose.Characteristic.Momentum.minusC_zero_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.minusC_zero_tail
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.Cflat_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.Cflat_nonneg
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.Cflat_zero_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.Cflat_zero_ae
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.delay_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.delay_eq
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.energy_zero_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.energy_zero_ae
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.kinetic_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.kinetic_zero
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.meridian_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.meridian_deriv
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.ri_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.ri_eq
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.slope_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.slope_zero
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.split_Cflat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.split_Cflat
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.u_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.u_const
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.w_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.w_zero
/--
info: 'NullPenrose.Characteristic.Momentum.kinetic_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.kinetic_nonneg
/--
info: 'NullPenrose.Characteristic.Momentum.vanishes_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.vanishes_Icc
/--
info: 'NullPenrose.Characteristic.Momentum.vanishes_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.vanishes_Ioi
/--
info: 'NullPenrose.Characteristic.Momentum.zero_of_P_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.zero_of_P_sq
/--
info: 'NullPenrose.Characteristic.Momentum.zero_of_kinetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.zero_of_kinetic
/--
info: 'NullPenrose.Characteristic.Momentum.P_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.P_injective
/--
info: 'NullPenrose.Characteristic.Momentum.derivative_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.derivative_P
/--
info: 'NullPenrose.Characteristic.Momentum.law_iff_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.law_iff_vector
/--
info: 'NullPenrose.Characteristic.Momentum.mixed_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.mixed_inverse
/--
info: 'NullPenrose.Characteristic.Momentum.recover_rhs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.recover_rhs
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.compact_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.compact_cont
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.compact_integral_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.compact_integral_cont
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.cone
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.connection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.connection
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.currentRay_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.currentRay_nonneg
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.current_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.current_integrable
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.end_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.end_bound
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.energy_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.energy_integrable
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.energy_integral_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.energy_integral_integrable
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.energy_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.energy_measurable
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.energy_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.energy_nonneg
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.flat_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.flat_integrable
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.flat_integral_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.flat_integral_integrable
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.hW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.hW
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.hWout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.hWout
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.he' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.he
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.kinetic_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.kinetic_continuous
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.kinetic_inner_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.kinetic_inner_integrable
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.kinetic_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.kinetic_integrable
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.kinetic_tail_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.kinetic_tail_eval
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.law
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.mixed_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.mixed_integrable
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.outer_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.outer_cont
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.pairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.pairing
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.trace
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.trace_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.trace_cont
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.trace_square_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.trace_square_cont
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.Admissible.transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.Admissible.transport
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.kinetic_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.kinetic_eq
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.mk.sizeOf_spec
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.w_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.w_out
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.Dt_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.Dt_continuous
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.L_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.L_tail
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.T_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.T_continuous
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.clamp_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.clamp_continuous
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.clamp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.clamp_eq
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.clamp_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.clamp_mem
/--
info: 'NullPenrose.Characteristic.Momentum.P_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.P_tail
/--
info: 'NullPenrose.Characteristic.Momentum.P_zero_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.P_zero_tail
/--
info: 'NullPenrose.Characteristic.Momentum.Represents.P_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Represents.P_apply
/--
info: 'NullPenrose.Characteristic.Momentum.Represents.kinetic_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Represents.kinetic_eq
/--
info: 'NullPenrose.Characteristic.Momentum.kinetic_integral_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.kinetic_integral_tail
/--
info: 'NullPenrose.Characteristic.Momentum.kinetic_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.kinetic_tail
/--
info: 'NullPenrose.Characteristic.Momentum.optical_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.optical_tail
/--
info: 'NullPenrose.Characteristic.Momentum.projection_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.projection_rot
/--
info: 'NullPenrose.Characteristic.Momentum.square_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.square_rot
/--
info: 'NullPenrose.Characteristic.Momentum.tailPrimitive_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.tailPrimitive_deriv
/--
info: 'NullPenrose.Characteristic.Momentum.tailPrimitive_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.tailPrimitive_limit
/--
info: 'NullPenrose.Characteristic.Momentum.tail_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.tail_deriv
/--
info: 'NullPenrose.Characteristic.Momentum.tail_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.tail_integral
/--
info: 'NullPenrose.Characteristic.Momentum.tail_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.tail_value
/--
info: 'NullPenrose.Characteristic.Momentum.Regular.apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Regular.apply
/--
info: 'NullPenrose.Characteristic.Momentum.Regular.continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Regular.continuous
/--
info: 'NullPenrose.Characteristic.Momentum.Regular.derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Regular.derivative
/--
info: 'NullPenrose.Characteristic.Momentum.Regular.diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Regular.diff
/--
info: 'NullPenrose.Characteristic.Momentum.Regular.dslice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Regular.dslice
/--
info: 'NullPenrose.Characteristic.Momentum.Regular.fixed_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Regular.fixed_deriv
/--
info: 'NullPenrose.Characteristic.Momentum.Regular.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Regular.mono
/--
info: 'NullPenrose.Characteristic.Momentum.Regular.moving_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Regular.moving_deriv
/--
info: 'NullPenrose.Characteristic.Momentum.Regular.slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Regular.slice
/--
info: 'NullPenrose.Characteristic.Momentum.Regular.weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Regular.weight
/--
info: 'NullPenrose.Characteristic.Momentum.continuousOn_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.continuousOn_primitive
/--
info: 'NullPenrose.Characteristic.Momentum.continuous_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.continuous_slice
/--
info: 'NullPenrose.Characteristic.Momentum.endpoint_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.endpoint_deriv
/--
info: 'NullPenrose.Characteristic.Momentum.integral_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.integral_div
/--
info: 'NullPenrose.Characteristic.Momentum.integral_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.integral_dot
/--
info: 'NullPenrose.Characteristic.Momentum.moving_stokes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.moving_stokes
/--
info: 'NullPenrose.Characteristic.Momentum.regular_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.regular_test
/--
info: 'NullPenrose.Characteristic.Momentum.subcritical_nhds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.subcritical_nhds
/--
info: 'NullPenrose.Characteristic.Momentum.Optical.anticonformal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Optical.anticonformal
/--
info: 'NullPenrose.Characteristic.Momentum.Optical.anticonformal_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Optical.anticonformal_first
/--
info: 'NullPenrose.Characteristic.Momentum.Optical.conformal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Optical.conformal
/--
info: 'NullPenrose.Characteristic.Momentum.Optical.conformal_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Optical.conformal_first
/--
info: 'NullPenrose.Characteristic.Momentum.Optical.conformal_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Optical.conformal_second
/--
info: 'NullPenrose.Characteristic.Momentum.Optical.constant_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Optical.constant_inner
/--
info: 'NullPenrose.Characteristic.Momentum.Optical.density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Optical.density
/--
info: 'NullPenrose.Characteristic.Momentum.Optical.expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Optical.expansion
/--
info: 'NullPenrose.Characteristic.Momentum.Optical.radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Optical.radius
/--
info: 'NullPenrose.Characteristic.Momentum.Optical.shear_and_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Optical.shear_and_density
/--
info: 'NullPenrose.Characteristic.Momentum.frame_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.frame_round
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.ContinuousEnergy.inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.ContinuousEnergy.inner
/--
info: 'NullPenrose.Characteristic.Momentum.Fields.ContinuousEnergy.outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Fields.ContinuousEnergy.outer
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.coframe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.coframe
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.connection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.connection
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.current
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.delay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.delay
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.density
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.energy
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.impact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.impact
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.pressure
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.scale
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.Radial.shift
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.current_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.current_zero
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.energy_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.energy_zero
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.energy_zero_rays' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.energy_zero_rays
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.eq_of_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.eq_of_radial
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.equality_iff_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.equality_iff_radial
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.initial_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.initial_eq
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.radial_of_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.radial_of_eq
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.ri_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.ri_all
/--
info: 'NullPenrose.Characteristic.Momentum.FittedMomentumCone.w_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.FittedMomentumCone.w_all
/--
info: 'NullPenrose.Characteristic.Momentum.Represents.scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Represents.scaled
/--
info: 'NullPenrose.Characteristic.Momentum.projection_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.projection_zero
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.hasDerivAt_hx_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.hasDerivAt_hx_tangent
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.Ap_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.Ap_compact
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.bW_hat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.bW_hat
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.bW_hat_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.bW_hat_one
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.contDiffOn_Ap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.contDiffOn_Ap
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.contDiff_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.contDiff_shape
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.contDiff_κSky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.contDiff_κSky
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.dbW_hat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.dbW_hat
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.deviation_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.deviation_regular
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.dshape_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.dshape_dot
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.dκSky_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.dκSky_orth
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.graph_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.graph_L
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.graph_d' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.graph_d
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.graph_differentiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.graph_differentiable
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.inner_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.inner_shape
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.shape_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.shape_L
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.shape_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.shape_apply
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.shape_hat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.shape_hat
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.shape_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.shape_normal
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.slope_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.slope_orth
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witness_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witness_frame
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witness_realize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witness_realize
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.κSky_pos_den' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.κSky_pos_den
/--
info: 'NullPenrose.Uniformization.CK.Avg.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Avg.add
/--
info: 'NullPenrose.Uniformization.CK.Avg.clm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Avg.clm
/--
info: 'NullPenrose.Uniformization.CK.Avg.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Avg.congr
/--
info: 'NullPenrose.Uniformization.CK.Avg.eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Avg.eq
/--
info: 'NullPenrose.Uniformization.CK.Avg.eq_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Avg.eq_const
/--
info: 'NullPenrose.Uniformization.CK.Avg.int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Avg.int
/--
info: 'NullPenrose.Uniformization.CK.Avg.left_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Avg.left_mul
/--
info: 'NullPenrose.Uniformization.CK.Avg.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Avg.mul
/--
info: 'NullPenrose.Uniformization.CK.Avg.of_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Avg.of_int
/--
info: 'NullPenrose.Uniformization.CK.Avg.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Avg.sub
/--
info: 'NullPenrose.Uniformization.CK.Avg.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Avg.sum
/--
info: 'NullPenrose.Uniformization.CK.IsTensor.moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.IsTensor.moment
/--
info: 'NullPenrose.Uniformization.CK.Represents.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Represents.add
/--
info: 'NullPenrose.Uniformization.CK.Represents.avg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Represents.avg
/--
info: 'NullPenrose.Uniformization.CK.Represents.c1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Represents.c1
/--
info: 'NullPenrose.Uniformization.CK.Represents.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Represents.congr
/--
info: 'NullPenrose.Uniformization.CK.Represents.davg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Represents.davg
/--
info: 'NullPenrose.Uniformization.CK.Represents.der' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Represents.der
/--
info: 'NullPenrose.Uniformization.CK.Represents.mul_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Represents.mul_coord
/--
info: 'NullPenrose.Uniformization.CK.Represents.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Represents.sub
/--
info: 'NullPenrose.Uniformization.CK.Represents.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Represents.sum
/--
info: 'NullPenrose.Uniformization.CK.Represents.val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Represents.val
/--
info: 'NullPenrose.Uniformization.CK.W_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.W_moment
/--
info: 'NullPenrose.Uniformization.CK.basis_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.basis_decomp
/--
info: 'NullPenrose.Uniformization.CK.component_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.component_sum
/--
info: 'NullPenrose.Uniformization.CK.coord_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.coord_apply
/--
info: 'NullPenrose.Uniformization.CK.dW_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.dW_moment
/--
info: 'NullPenrose.Uniformization.CK.fderiv_nrmE_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.fderiv_nrmE_lift
/--
info: 'NullPenrose.Uniformization.CK.holder_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.holder_const
/--
info: 'NullPenrose.Uniformization.CK.holder_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.holder_coord
/--
info: 'NullPenrose.Uniformization.CK.holder_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.holder_mul
/--
info: 'NullPenrose.Uniformization.CK.holder_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.holder_pt
/--
info: 'NullPenrose.Uniformization.CK.holder_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.holder_sub
/--
info: 'NullPenrose.Uniformization.CK.holder_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.holder_sum
/--
info: 'NullPenrose.Uniformization.CK.lift_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.lift_pt
/--
info: 'NullPenrose.Uniformization.CK.ofLpL_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.ofLpL_lift
/--
info: 'NullPenrose.Uniformization.CK.realizes_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.realizes_W
/--
info: 'NullPenrose.Uniformization.CK.realizes_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.realizes_transport
/--
info: 'NullPenrose.Uniformization.CK.represents_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.represents_coord
/--
info: 'NullPenrose.Uniformization.CK.represents_green' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.represents_green
/--
info: 'NullPenrose.Uniformization.CK.Chart.BC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.BC
/--
info: 'NullPenrose.Uniformization.CK.Chart.B_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.B_sq
/--
info: 'NullPenrose.Uniformization.CK.Chart.B_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.B_tan
/--
info: 'NullPenrose.Uniformization.CK.Chart.C_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.C_sq
/--
info: 'NullPenrose.Uniformization.CK.Chart.C_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.C_tan
/--
info: 'NullPenrose.Uniformization.CK.Chart.axis_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.axis_zero
/--
info: 'NullPenrose.Uniformization.CK.Chart.chart_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.chart_covers
/--
info: 'NullPenrose.Uniformization.CK.Chart.coeff_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.coeff_bound
/--
info: 'NullPenrose.Uniformization.CK.Chart.coeff_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.coeff_ext
/--
info: 'NullPenrose.Uniformization.CK.Chart.coeff_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.coeff_growth
/--
info: 'NullPenrose.Uniformization.CK.Chart.coeff_im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.coeff_im
/--
info: 'NullPenrose.Uniformization.CK.Chart.coeff_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.coeff_re
/--
info: 'NullPenrose.Uniformization.CK.Chart.coeff_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.coeff_six
/--
info: 'NullPenrose.Uniformization.CK.Chart.cross_B' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.cross_B
/--
info: 'NullPenrose.Uniformization.CK.Chart.cross_C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.cross_C
/--
info: 'NullPenrose.Uniformization.CK.Chart.den_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.den_pos
/--
info: 'NullPenrose.Uniformization.CK.Chart.deriv_B' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.deriv_B
/--
info: 'NullPenrose.Uniformization.CK.Chart.deriv_C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.deriv_C
/--
info: 'NullPenrose.Uniformization.CK.Chart.deriv_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.deriv_axis
/--
info: 'NullPenrose.Uniformization.CK.Chart.deriv_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.deriv_coeff
/--
info: 'NullPenrose.Uniformization.CK.Chart.deriv_im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.deriv_im
/--
info: 'NullPenrose.Uniformization.CK.Chart.deriv_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.deriv_point
/--
info: 'NullPenrose.Uniformization.CK.Chart.deriv_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.deriv_re
/--
info: 'NullPenrose.Uniformization.CK.Chart.diff_B' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.diff_B
/--
info: 'NullPenrose.Uniformization.CK.Chart.diff_C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.diff_C
/--
info: 'NullPenrose.Uniformization.CK.Chart.diff_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.diff_coeff
/--
info: 'NullPenrose.Uniformization.CK.Chart.diff_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.diff_point
/--
info: 'NullPenrose.Uniformization.CK.Chart.field_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.field_classification
/--
info: 'NullPenrose.Uniformization.CK.Chart.holomorphic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.holomorphic
/--
info: 'NullPenrose.Uniformization.CK.Chart.point_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.point_unit
/--
info: 'NullPenrose.Uniformization.CK.Chart.pt_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.pt_sky
/--
info: 'NullPenrose.Uniformization.CK.Chart.six_of_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.six_of_poly
/--
info: 'NullPenrose.Uniformization.CK.Chart.six_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Chart.six_tan
/--
info: 'NullPenrose.Uniformization.CK.Field.continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Field.continuous
/--
info: 'NullPenrose.Uniformization.CK.Field.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Field.sub
/--
info: 'NullPenrose.Uniformization.CK.Gauge.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Gauge.sub
/--
info: 'NullPenrose.Uniformization.CK.confKilling_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.confKilling_sub
/--
info: 'NullPenrose.Uniformization.CK.cont_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.cont_cross
/--
info: 'NullPenrose.Uniformization.CK.cont_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.cont_dot
/--
info: 'NullPenrose.Uniformization.CK.cont_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.cont_six
/--
info: 'NullPenrose.Uniformization.CK.continuous_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.continuous_six
/--
info: 'NullPenrose.Uniformization.CK.field_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.field_six
/--
info: 'NullPenrose.Uniformization.CK.gauge_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.gauge_of_moments
/--
info: 'NullPenrose.Uniformization.CK.gram_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.gram_bijective
/--
info: 'NullPenrose.Uniformization.CK.moments_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.moments_sub
/--
info: 'NullPenrose.Uniformization.CK.normalized_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.normalized_inverse
/--
info: 'NullPenrose.Uniformization.CK.normalized_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.normalized_kernel
/--
info: 'NullPenrose.Uniformization.CK.six_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.six_add
/--
info: 'NullPenrose.Uniformization.CK.six_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.six_independent
/--
info: 'NullPenrose.Uniformization.CK.six_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.six_smul
/--
info: 'NullPenrose.Uniformization.CK.zero_of_self_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.zero_of_self_pair
/--
info: 'NullPenrose.Uniformization.CK.TF.components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.TF.components
/--
info: 'NullPenrose.Uniformization.CK.TF.normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.TF.normal
/--
info: 'NullPenrose.Uniformization.CK.TF.polarize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.TF.polarize
/--
info: 'NullPenrose.Uniformization.CK.TF.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.TF.symm
/--
info: 'NullPenrose.Uniformization.CK.TF.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.TF.tangent
/--
info: 'NullPenrose.Uniformization.CK.TF.trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.TF.trace
/--
info: 'NullPenrose.Uniformization.CK.classical_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.classical_cross
/--
info: 'NullPenrose.Uniformization.CK.classical_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.classical_dot
/--
info: 'NullPenrose.Uniformization.CK.frame_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.frame_at
/--
info: 'NullPenrose.Uniformization.CK.offdiag_to_confKilling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.offdiag_to_confKilling
/--
info: 'NullPenrose.Uniformization.CK.offdiag_to_conformal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.offdiag_to_conformal
/--
info: 'NullPenrose.Uniformization.CK.regular_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.regular_cross
/--
info: 'NullPenrose.Uniformization.CK.residual_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.residual_cross
/--
info: 'NullPenrose.Uniformization.CK.residual_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.residual_dot
/--
info: 'NullPenrose.Uniformization.CK.transport_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.transport_self
/--
info: 'NullPenrose.Uniformization.CK.transport_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.transport_tangent
/--
info: 'NullPenrose.Uniformization.CK.Avg.dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Avg.dot
/--
info: 'NullPenrose.Uniformization.CK.Field.c1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Field.c1
/--
info: 'NullPenrose.Uniformization.CK.Field.der' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Field.der
/--
info: 'NullPenrose.Uniformization.CK.Field.tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Field.tan
/--
info: 'NullPenrose.Uniformization.CK.Field.val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.Field.val
/--
info: 'NullPenrose.Uniformization.CK.ae_ne_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.ae_ne_sky
/--
info: 'NullPenrose.Uniformization.CK.coord_der' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.coord_der
/--
info: 'NullPenrose.Uniformization.CK.dk_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.dk_eq
/--
info: 'NullPenrose.Uniformization.CK.invGap_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.invGap_mul
/--
info: 'NullPenrose.Uniformization.CK.k_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.k_eq
/--
info: 'NullPenrose.Uniformization.CK.right_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.right_inverse
/--
info: 'NullPenrose.Uniformization.CK.fderiv_radial_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.fderiv_radial_pt
/--
info: 'NullPenrose.Uniformization.CK.pole_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.pole_cont
/--
info: 'NullPenrose.Uniformization.CK.pole_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.pole_pt
/--
info: 'NullPenrose.Uniformization.CK.project_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.project_apply
/--
info: 'NullPenrose.Uniformization.CK.project_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.project_eq
/--
info: 'NullPenrose.Uniformization.CK.project_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.project_self
/--
info: 'NullPenrose.Uniformization.CK.project_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.project_symm
/--
info: 'NullPenrose.Uniformization.CK.project_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.project_tan
/--
info: 'NullPenrose.Uniformization.CK.radial_der_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.radial_der_tan
/--
info: 'NullPenrose.Uniformization.CK.radial_near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.radial_near
/--
info: 'NullPenrose.Uniformization.CK.radial_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.radial_pt
/--
info: 'NullPenrose.Uniformization.CK.radial_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.radial_smooth
/--
info: 'NullPenrose.Uniformization.CK.radial_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.radial_unit
/--
info: 'NullPenrose.Uniformization.CK.shell_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.shell_bound
/--
info: 'NullPenrose.Uniformization.CK.shell_cont_der' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.shell_cont_der
/--
info: 'NullPenrose.Uniformization.CK.shell_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.shell_ne
/--
info: 'NullPenrose.Uniformization.CK.shell_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.shell_open
/--
info: 'NullPenrose.Uniformization.CK.shell_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.CK.shell_pt
/--
info: 'NullPenrose.Potential.Schauder.DK_diff_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.DK_diff_far
/--
info: 'NullPenrose.Potential.Schauder.DK_diff_inverted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.DK_diff_inverted
/--
info: 'NullPenrose.Potential.Schauder.DK_inverted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.DK_inverted
/--
info: 'NullPenrose.Potential.Schauder.DKc_centered_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.DKc_centered_bound
/--
info: 'NullPenrose.Potential.Schauder.DKc_near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.DKc_near
/--
info: 'NullPenrose.Potential.Schauder.DKc_pair_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.DKc_pair_integral
/--
info: 'NullPenrose.Potential.Schauder.DKc_pair_majorant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.DKc_pair_majorant
/--
info: 'NullPenrose.Potential.Schauder.DphiC_centered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.DphiC_centered
/--
info: 'NullPenrose.Potential.Schauder.DphiC_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.DphiC_pair
/--
info: 'NullPenrose.Potential.Schauder.DphiC_to_green' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.DphiC_to_green
/--
info: 'NullPenrose.Potential.Schauder.diff_fderiv_nrmE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.diff_fderiv_nrmE
/--
info: 'NullPenrose.Potential.Schauder.fderiv_nrmE_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.fderiv_nrmE_sph
/--
info: 'NullPenrose.Potential.Schauder.integral_far_five_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.integral_far_five_halves
/--
info: 'NullPenrose.Potential.Schauder.isHolder_greenE'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.isHolder_greenE'
/--
info: 'NullPenrose.Potential.Schauder.nearC_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.nearC_pos
/--
info: 'NullPenrose.Potential.Schauder.norm_fderiv_nrmE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_fderiv_nrmE
/--
info: 'NullPenrose.Potential.Schauder.norm_inverted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_inverted
/--
info: 'NullPenrose.Potential.Schauder.norm_rk1_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_rk1_sub
/--
info: 'NullPenrose.Uniformization.Sky.M_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.M_ext
/--
info: 'NullPenrose.Uniformization.Sky.V_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.V_ext
/--
info: 'NullPenrose.Uniformization.Sky.gauge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.gauge_iff
/--
info: 'NullPenrose.Uniformization.Sky.matL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.matL_apply
/--
info: 'NullPenrose.Uniformization.Sky.mat_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.mat_add
/--
info: 'NullPenrose.Uniformization.Sky.mat_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.mat_apply
/--
info: 'NullPenrose.Uniformization.Sky.mat_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.mat_basis
/--
info: 'NullPenrose.Uniformization.Sky.mat_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.mat_cont
/--
info: 'NullPenrose.Uniformization.Sky.mat_entries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.mat_entries
/--
info: 'NullPenrose.Uniformization.Sky.mat_holder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.mat_holder
/--
info: 'NullPenrose.Uniformization.Sky.mat_holder_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.mat_holder_apply
/--
info: 'NullPenrose.Uniformization.Sky.mat_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.mat_joint
/--
info: 'NullPenrose.Uniformization.Sky.mat_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.mat_norm
/--
info: 'NullPenrose.Uniformization.Sky.mat_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.mat_smul
/--
info: 'NullPenrose.Uniformization.Sky.mat_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.mat_sub
/--
info: 'NullPenrose.Uniformization.Sky.mat_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.mat_zero
/--
info: 'NullPenrose.Uniformization.Sky.test_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.test_eq
/--
info: 'NullPenrose.Uniformization.Sky.value_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.value_apply
/--
info: 'NullPenrose.Uniformization.Sky.value_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.value_cont
/--
info: 'NullPenrose.Uniformization.Sky.value_holder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.value_holder
/--
info: 'NullPenrose.Uniformization.Sky.value_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.value_joint
/--
info: 'NullPenrose.Uniformization.Sky.value_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.value_norm
/--
info: 'NullPenrose.Uniformization.Sky.IsJet.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.IsJet.add
/--
info: 'NullPenrose.Uniformization.Sky.IsJet.diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.IsJet.diff
/--
info: 'NullPenrose.Uniformization.Sky.IsJet.fderiv_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.IsJet.fderiv_pt
/--
info: 'NullPenrose.Uniformization.Sky.IsJet.gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.IsJet.gauge
/--
info: 'NullPenrose.Uniformization.Sky.IsJet.normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.IsJet.normal
/--
info: 'NullPenrose.Uniformization.Sky.IsJet.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.IsJet.regular
/--
info: 'NullPenrose.Uniformization.Sky.IsJet.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.IsJet.smul
/--
info: 'NullPenrose.Uniformization.Sky.IsJet.tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.IsJet.tan
/--
info: 'NullPenrose.Uniformization.Sky.IsJet.toField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.IsJet.toField
/--
info: 'NullPenrose.Uniformization.Sky.IsJet.toGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.IsJet.toGauge
/--
info: 'NullPenrose.Uniformization.Sky.IsJet.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.IsJet.zero
/--
info: 'NullPenrose.Uniformization.Sky.W_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.W_closed
/--
info: 'NullPenrose.Uniformization.Sky.W_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.W_ext
/--
info: 'NullPenrose.Uniformization.Sky.angular_holder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.angular_holder
/--
info: 'NullPenrose.Uniformization.Sky.angular_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.angular_tan
/--
info: 'NullPenrose.Uniformization.Sky.bundle_mat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.bundle_mat
/--
info: 'NullPenrose.Uniformization.Sky.bundle_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.bundle_value
/--
info: 'NullPenrose.Uniformization.Sky.extensionD_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.extensionD_cont
/--
info: 'NullPenrose.Uniformization.Sky.extensionD_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.extensionD_limit
/--
info: 'NullPenrose.Uniformization.Sky.extension_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.extension_pt
/--
info: 'NullPenrose.Uniformization.Sky.instCompleteSpaceSubtypeRawMemSubmoduleRealW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.instCompleteSpaceSubtypeRawMemSubmoduleRealW
/--
info: 'NullPenrose.Uniformization.Sky.pack_isJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.pack_isJet
/--
info: 'NullPenrose.Uniformization.Sky.pack_mat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.pack_mat
/--
info: 'NullPenrose.Uniformization.Sky.pack_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.pack_value
/--
info: 'NullPenrose.Uniformization.Sky.vanishes_at_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.vanishes_at_limit
/--
info: 'NullPenrose.Uniformization.Sky.bundle_confKilling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.bundle_confKilling
/--
info: 'NullPenrose.Uniformization.Sky.deformation_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.deformation_zero
/--
info: 'NullPenrose.Uniformization.Sky.displacement_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.displacement_zero
/--
info: 'NullPenrose.Uniformization.Sky.inverse_near_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.inverse_near_round
/--
info: 'NullPenrose.Uniformization.Sky.linear_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.linear_injective
/--
info: 'NullPenrose.Uniformization.Sky.linear_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.linear_kernel
/--
info: 'NullPenrose.Uniformization.Sky.linear_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.linear_range
/--
info: 'NullPenrose.Uniformization.Sky.linear_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.linear_surjective
/--
info: 'NullPenrose.Uniformization.Sky.uniformizes_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.uniformizes_iff
/--
info: 'NullPenrose.Uniformization.Sky.bilinear_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.bilinear_component
/--
info: 'NullPenrose.Uniformization.Sky.changeSky_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.changeSky_unit
/--
info: 'NullPenrose.Uniformization.Sky.field_der' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.field_der
/--
info: 'NullPenrose.Uniformization.Sky.field_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.field_gauge
/--
info: 'NullPenrose.Uniformization.Sky.field_project' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.field_project
/--
info: 'NullPenrose.Uniformization.Sky.field_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.field_regular
/--
info: 'NullPenrose.Uniformization.Sky.pull_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.pull_all
/--
info: 'NullPenrose.Uniformization.Sky.pull_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.pull_component
/--
info: 'NullPenrose.Uniformization.Sky.pull_covariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.pull_covariant
/--
info: 'NullPenrose.Uniformization.Sky.pull_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.pull_tangent
/--
info: 'NullPenrose.Uniformization.Sky.round_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.round_eq
/--
info: 'NullPenrose.Uniformization.Sky.sample_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.sample_jet
/--
info: 'NullPenrose.Uniformization.Sky.sample_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.sample_u
/--
info: 'NullPenrose.Uniformization.Sky.sample_v' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.sample_v
/--
info: 'NullPenrose.Uniformization.Sky.sample_x' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.sample_x
/--
info: 'NullPenrose.Uniformization.Sky.variation_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.variation_all
/--
info: 'NullPenrose.Uniformization.Sky.variation_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.variation_component
/--
info: 'NullPenrose.Uniformization.Sky.variation_covariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.variation_covariant
/--
info: 'NullPenrose.Uniformization.Sky.variation_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.variation_tangent
/--
info: 'NullPenrose.Uniformization.Sky.Covariant.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.Covariant.ext
/--
info: 'NullPenrose.Uniformization.Sky.Covariant.normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.Covariant.normal
/--
info: 'NullPenrose.Uniformization.Sky.Covariant.project' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.Covariant.project
/--
info: 'NullPenrose.Uniformization.Sky.Covariant.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.Covariant.symm
/--
info: 'NullPenrose.Uniformization.Sky.H_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.H_closed
/--
info: 'NullPenrose.Uniformization.Sky.datum_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.datum_apply
/--
info: 'NullPenrose.Uniformization.Sky.datum_tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.datum_tensor
/--
info: 'NullPenrose.Uniformization.Sky.datum_tf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.datum_tf
/--
info: 'NullPenrose.Uniformization.Sky.field_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.field_div
/--
info: 'NullPenrose.Uniformization.Sky.form_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.form_ext
/--
info: 'NullPenrose.Uniformization.Sky.instCompleteSpaceSubtypeMMemSubmoduleRealH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.instCompleteSpaceSubtypeMMemSubmoduleRealH
/--
info: 'NullPenrose.Uniformization.Sky.mat_eval_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.mat_eval_cont
/--
info: 'NullPenrose.Uniformization.Sky.mat_pair_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.mat_pair_cont
/--
info: 'NullPenrose.Uniformization.Sky.mat_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.mat_round
/--
info: 'NullPenrose.Uniformization.Sky.pair_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.pair_apply
/--
info: 'NullPenrose.Uniformization.Sky.project_holder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.project_holder
/--
info: 'NullPenrose.Uniformization.Sky.round_covariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.round_covariant
/--
info: 'NullPenrose.Uniformization.Sky.tr_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.tr_apply
/--
info: 'NullPenrose.Uniformization.Sky.tr_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Sky.tr_frame
/--
info: 'NullPenrose.Characteristic.ChargedResolution.beta_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.beta_far
/--
info: 'NullPenrose.Characteristic.ChargedResolution.capk_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.capk_local
/--
info: 'NullPenrose.Characteristic.ChargedResolution.charge_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.charge_sum
/--
info: 'NullPenrose.Characteristic.ChargedResolution.continuous_capCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.continuous_capCharge
/--
info: 'NullPenrose.Characteristic.ChargedResolution.continuous_capEnergy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.continuous_capEnergy
/--
info: 'NullPenrose.Characteristic.ChargedResolution.energy_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.energy_far
/--
info: 'NullPenrose.Characteristic.ChargedResolution.energy_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.energy_sum
/--
info: 'NullPenrose.Characteristic.ChargedResolution.grad_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.grad_height
/--
info: 'NullPenrose.Characteristic.ChargedResolution.grad_zonal_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.grad_zonal_near
/--
info: 'NullPenrose.Characteristic.ChargedResolution.lapS_zonal_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.lapS_zonal_near
/--
info: 'NullPenrose.Characteristic.ChargedResolution.single_center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.single_center
/--
info: 'NullPenrose.Characteristic.ChargedResolution.smooth_capU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.smooth_capU
/--
info: 'NullPenrose.Characteristic.ChargedResolution.tgrad_zonal_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.tgrad_zonal_near
/--
info: 'NullPenrose.Characteristic.ChargedResolution.zLap_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.zLap_continuous
/--
info: 'NullPenrose.Characteristic.ChargedResolution.calibrate_quadrature' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.calibrate_quadrature
/--
info: 'NullPenrose.Characteristic.Collar.Fields.cutGauss_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.cutGauss_eq
/--
info: 'NullPenrose.Characteristic.Collar.Fields.cutLog_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.cutLog_C2
/--
info: 'NullPenrose.Characteristic.Collar.Fields.cutRadius_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.cutRadius_C2
/--
info: 'NullPenrose.Characteristic.Collar.Fields.cutZ_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.cutZ_C1
/--
info: 'NullPenrose.Characteristic.Collar.Fields.cutZ_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.cutZ_tangent
/--
info: 'NullPenrose.Characteristic.Collar.Fields.onCut_geodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.onCut_geodesic
/--
info: 'NullPenrose.Characteristic.Collar.Fields.onCut_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.onCut_metric
/--
info: 'NullPenrose.Characteristic.Collar.Fields.onCut_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.onCut_rho
/--
info: 'NullPenrose.Characteristic.Collar.Fields.scaledConnection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.scaledConnection
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Dominant.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Dominant.cross
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Dominant.mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Dominant.mixed
/--
info: 'NullPenrose.Characteristic.Collar.Fields.RicLA_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.RicLA_smul
/--
info: 'NullPenrose.Characteristic.Collar.Fields.RicLA_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.RicLA_zero
/--
info: 'NullPenrose.Characteristic.Collar.Fields.acceleration' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.acceleration
/--
info: 'NullPenrose.Characteristic.Collar.Fields.along_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.along_q
/--
info: 'NullPenrose.Characteristic.Collar.Fields.along_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.along_r
/--
info: 'NullPenrose.Characteristic.Collar.Fields.dominant_of_components' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.dominant_of_components
/--
info: 'NullPenrose.Characteristic.Collar.Fields.flux_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.flux_deriv
/--
info: 'NullPenrose.Characteristic.Collar.Fields.future_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.future_other
/--
info: 'NullPenrose.Characteristic.Collar.Fields.future_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.future_test
/--
info: 'NullPenrose.Characteristic.Collar.Fields.mixedVector_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.mixedVector_eq
/--
info: 'NullPenrose.Characteristic.Collar.Fields.mixedVector_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.mixedVector_tangent
/--
info: 'NullPenrose.Characteristic.Collar.Fields.mixedVector_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.mixedVector_zero
/--
info: 'NullPenrose.Characteristic.Collar.Fields.cutExpansion_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.cutExpansion_eq
/--
info: 'NullPenrose.Characteristic.Collar.Fields.cutForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.cutForm_eq
/--
info: 'NullPenrose.Characteristic.Collar.Fields.cutNormal_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.cutNormal_null
/--
info: 'NullPenrose.Characteristic.Collar.Fields.cutNormal_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.cutNormal_tan
/--
info: 'NullPenrose.Characteristic.Collar.Fields.cutW_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.cutW_eq
/--
info: 'NullPenrose.Characteristic.Collar.Fields.induced_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.induced_metric
/--
info: 'NullPenrose.Characteristic.Collar.cutCurve_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.cutCurve_deriv
/--
info: 'NullPenrose.Characteristic.Collar.cutVelocity_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.cutVelocity_deriv
/--
info: 'NullPenrose.Characteristic.Collar.cutVelocity_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.cutVelocity_zero
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.penrose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.penrose
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.rate
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.restP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.restP
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.restW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.restW
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.rigidity
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.schwarzschild_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.schwarzschild_iff
/--
info: 'NullPenrose.Characteristic.Collar.Fields.boostCut_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.boostCut_eq
/--
info: 'NullPenrose.Characteristic.Collar.Fields.boostRadius_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.boostRadius_eq
/--
info: 'NullPenrose.Characteristic.Collar.Fields.boostW_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.boostW_metric
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.admissible
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.dec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.dec
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.density_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.density_deriv
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.end_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.end_rate
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.focus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.focus
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.graph_flux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.graph_flux
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.graph_pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.graph_pressure
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.marginal
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.momentum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.momentum
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.normalized
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.null
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.observation
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.positive
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.pressure
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.slope
/--
info: 'NullPenrose.Characteristic.Collar.Fields.Physical.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Collar.Fields.Physical.smooth
/--
info: 'NullPenrose.Characteristic.ChargedResolution.prop_chresolution_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.prop_chresolution_exact
/--
info: 'NullPenrose.Characteristic.ChargedResolution.separated_eventually' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.separated_eventually
/--
info: 'NullPenrose.Characteristic.Latitude.integer_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.integer_rule
/--
info: 'NullPenrose.Characteristic.Latitude.integer_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.integer_scale
/--
info: 'NullPenrose.Characteristic.Latitude.moment_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.moment_integral
/--
info: 'NullPenrose.Characteristic.latitude_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.latitude_quadrature
/--
info: 'NullPenrose.Characteristic.Latitude.adjust_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.adjust_bound
/--
info: 'NullPenrose.Characteristic.Latitude.adjust_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.adjust_moment
/--
info: 'NullPenrose.Characteristic.Latitude.adjust_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.adjust_small
/--
info: 'NullPenrose.Characteristic.Latitude.det_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.det_unit
/--
info: 'NullPenrose.Characteristic.Latitude.node_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.node_slot
/--
info: 'NullPenrose.Characteristic.Latitude.rational_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.rational_rule
/--
info: 'NullPenrose.Characteristic.Latitude.refinement_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.refinement_pos
/--
info: 'NullPenrose.Characteristic.Latitude.slot_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.slot_mem
/--
info: 'NullPenrose.Characteristic.Latitude.weight_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.weight_pos
/--
info: 'NullPenrose.Characteristic.Latitude.weighted_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Latitude.weighted_sum
/--
info: 'NullPenrose.Characteristic.SkyDesign.exists_design' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.exists_design
/--
info: 'NullPenrose.Characteristic.SkyDesign.convolution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.convolution
/--
info: 'NullPenrose.Characteristic.SkyDesign.image_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.image_all
/--
info: 'NullPenrose.Characteristic.SkyDesign.image_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.image_step
/--
info: 'NullPenrose.Characteristic.SkyDesign.integrable_centers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.integrable_centers
/--
info: 'NullPenrose.Characteristic.SkyDesign.mean_centers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.mean_centers
/--
info: 'NullPenrose.Characteristic.SkyDesign.profile_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.profile_mean
/--
info: 'NullPenrose.Characteristic.SkyDesign.profile_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.profile_moment
/--
info: 'NullPenrose.Characteristic.SkyDesign.sum_convolution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.sum_convolution
/--
info: 'NullPenrose.Characteristic.SkyDesign.Degree.angular_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.Degree.angular_coord
/--
info: 'NullPenrose.Characteristic.SkyDesign.Degree.brecOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.Degree.brecOn
/--
info: 'NullPenrose.Characteristic.SkyDesign.Degree.of_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.Degree.of_polynomial
/--
info: 'NullPenrose.Characteristic.SkyDesign.Degree.polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.Degree.polynomial
/--
info: 'NullPenrose.Characteristic.SkyDesign.Degree.pow_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.Degree.pow_coord
/--
info: 'NullPenrose.Characteristic.SkyDesign.Degree.rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.Degree.rotate
/--
info: 'NullPenrose.Characteristic.SkyDesign.Degree.scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.Degree.scale
/--
info: 'NullPenrose.Characteristic.SkyDesign.Degree.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.Degree.smooth
/--
info: 'NullPenrose.Characteristic.SkyDesign.Degree.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.Degree.sub
/--
info: 'NullPenrose.Characteristic.SkyDesign.Degree.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.Degree.sum
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.continuous_mixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.continuous_mixed
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.design' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.design
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.exact_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.exact_mixed
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.exact_monomial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.exact_monomial
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.exact_polynomial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.exact_polynomial
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.card_vertices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.card_vertices
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.combine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.combine
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.diagonal
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.disjoint
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.east_mul_west' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.east_mul_west
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.exact_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.exact_mode
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.height_moment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.height_moment
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.mk.sizeOf_spec
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.moment
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.nonempty_vertices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.nonempty_vertices
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.positive
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.sum_vertices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.sum_vertices
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.unit_vertices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.unit_vertices
/--
info: 'NullPenrose.Characteristic.SkyDesign.HeightRule.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.HeightRule.valid
/--
info: 'NullPenrose.Characteristic.SkyDesign.continuous_angular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.continuous_angular
/--
info: 'NullPenrose.Characteristic.SkyDesign.integrable_zonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SkyDesign.integrable_zonal
/--
info: 'NullPenrose.Characteristic.Momentum.Screen.columns_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Screen.columns_eq
/--
info: 'NullPenrose.Characteristic.Momentum.Screen.columns_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Screen.columns_jet
/--
info: 'NullPenrose.Characteristic.Momentum.Screen.columns_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Screen.columns_smooth
/--
info: 'NullPenrose.Characteristic.Momentum.Screen.det_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Screen.det_eq
/--
info: 'NullPenrose.Characteristic.Momentum.Screen.det_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Screen.det_smooth
/--
info: 'NullPenrose.Characteristic.Momentum.Screen.flux_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Screen.flux_smooth
/--
info: 'NullPenrose.Characteristic.Momentum.Screen.flux_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Screen.flux_tan
/--
info: 'NullPenrose.Characteristic.Momentum.Screen.star_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Screen.star_smooth
/--
info: 'NullPenrose.Characteristic.Momentum.Screen.star_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Screen.star_tan
/--
info: 'NullPenrose.Characteristic.Momentum.Screen.tr_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Screen.tr_eq
/--
info: 'NullPenrose.Characteristic.Momentum.Screen.tr_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Screen.tr_smooth
/--
info: 'NullPenrose.Characteristic.Momentum.Screen.trans_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Screen.trans_dot
/--
info: 'NullPenrose.Characteristic.Momentum.Screen.trans_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Screen.trans_smooth
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.C_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.C_graph
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.R_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.R_eq
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.R_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.R_pos
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.lower_area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.lower_area
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.lower_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.lower_pos
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.q_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.q_eq
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.q_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.q_pos
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.r_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.r_eq
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.r_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.r_pos
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.r_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.r_sq
/--
info: 'NullPenrose.Characteristic.Momentum.GraphCoframe.rawArea_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.GraphCoframe.rawArea_eq
/--
info: 'NullPenrose.Characteristic.Momentum.Smooth.C_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Smooth.C_C2
/--
info: 'NullPenrose.Characteristic.Momentum.Smooth.R_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Smooth.R_C2
/--
info: 'NullPenrose.Characteristic.Momentum.Smooth.coframe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Smooth.coframe
/--
info: 'NullPenrose.Characteristic.Momentum.Smooth.delay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Smooth.delay
/--
info: 'NullPenrose.Characteristic.Momentum.Smooth.matter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Momentum.Smooth.matter
