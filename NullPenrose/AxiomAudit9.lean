module

public import NullPenrose.Characteristic.CoordinateExpansion
public import NullPenrose.ShearedComplete.RNBochner
public import NullPenrose.ShearedComplete.RNBoundary
public import NullPenrose.ShearedComplete.RNBounds
public import NullPenrose.ShearedComplete.RNBracket
public import NullPenrose.ShearedComplete.RNBundle
public import NullPenrose.ShearedComplete.RNCharge
public import NullPenrose.ShearedComplete.RNClock
public import NullPenrose.ShearedComplete.RNCoercive
public import NullPenrose.ShearedComplete.RNConnection
public import NullPenrose.ShearedComplete.RNConvergent
public import NullPenrose.ShearedComplete.RNCritical
public import NullPenrose.ShearedComplete.RNDisplacement
public import NullPenrose.ShearedComplete.RNFitData
public import NullPenrose.ShearedComplete.RNFlatprice
public import NullPenrose.ShearedComplete.RNImpact
public import NullPenrose.ShearedComplete.RNJacobi
public import NullPenrose.ShearedComplete.RNKernel
public import NullPenrose.ShearedComplete.RNLimits
public import NullPenrose.ShearedComplete.RNLower
public import NullPenrose.ShearedComplete.RNMean
public import NullPenrose.ShearedComplete.RNModels
public import NullPenrose.ShearedComplete.RNMotion
public import NullPenrose.ShearedComplete.RNOneSided
public import NullPenrose.ShearedComplete.RNOpticalField
public import NullPenrose.ShearedComplete.RNOptics
public import NullPenrose.ShearedComplete.RNPath
public import NullPenrose.ShearedComplete.RNPicone
public import NullPenrose.ShearedComplete.RNPrimitive
public import NullPenrose.ShearedComplete.RNProfiles
public import NullPenrose.ShearedComplete.RNRayEquality
public import NullPenrose.ShearedComplete.RNRigidity
public import NullPenrose.ShearedComplete.RNScale
public import NullPenrose.ShearedComplete.RNSkyTerm
public import NullPenrose.ShearedComplete.RNTerm
public import NullPenrose.ShearedComplete.RNTermBound
public import NullPenrose.ShearedComplete.RNTerminal
public import NullPenrose.ShearedComplete.RNTravel
public import NullPenrose.ShearedComplete.RNWedge
public import NullPenrose.ShearedComplete.RNWeights
public import NullPenrose.ShearedComplete.RNWork
public import NullPenrose.ShearedComplete.RNWronskian
public import NullPenrose.Uniformization.BondiAffineBalance
public import NullPenrose.Uniformization.BondiAffineConnection
public import NullPenrose.Uniformization.BondiAffineCoordinate
public import NullPenrose.Uniformization.BondiAffineCost
public import NullPenrose.Uniformization.BondiAffineCross
public import NullPenrose.Uniformization.BondiAffineFlat
public import NullPenrose.Uniformization.BondiAffineGraph
public import NullPenrose.Uniformization.BondiAffineIntegral
public import NullPenrose.Uniformization.BondiAffineJets
public import NullPenrose.Uniformization.BondiAffineLapse
public import NullPenrose.Uniformization.BondiAffineMetric
public import NullPenrose.Uniformization.BondiAffineNormal
public import NullPenrose.Uniformization.BondiAffinePressure
public import NullPenrose.Uniformization.BondiAffineScreen
public import NullPenrose.Uniformization.BondiAffineTail
public import NullPenrose.Uniformization.BondiBoostedGauge
public import NullPenrose.Uniformization.BondiFiniteOrder
public import NullPenrose.Uniformization.BondiGaussBonnet
public import NullPenrose.Uniformization.BondiJointCoordinates
public import NullPenrose.Uniformization.BondiJointDecay
public import NullPenrose.Uniformization.BondiJointJets
public import NullPenrose.Uniformization.BondiJointPressure
public import NullPenrose.Uniformization.BondiJointProfiles
public import NullPenrose.Uniformization.BondiJointTail
public import NullPenrose.Uniformization.BondiLocalFields
public import NullPenrose.Uniformization.BondiLocalFocus
public import NullPenrose.Uniformization.BondiLocalGauss
public import NullPenrose.Uniformization.BondiLocalSection
public import NullPenrose.Uniformization.BondiOpticalDecay
public import NullPenrose.Uniformization.BondiRest
public import NullPenrose.Uniformization.BondiRestEnergy
public import NullPenrose.Uniformization.BondiScaledAlgebra
public import NullPenrose.Uniformization.BondiScaledOrder
public import NullPenrose.Uniformization.BondiSmoothOrder
public import NullPenrose.Uniformization.BondiTiltedFlux
public import NullPenrose.Uniformization.BondiTiltedInverse
public import NullPenrose.Uniformization.BondiTiltedMatter
public import NullPenrose.Uniformization.BondiTiltedPressure
public import NullPenrose.Uniformization.BondiTiltedRadius
public import NullPenrose.Uniformization.FGAffineRigidity
public import NullPenrose.Uniformization.FGAngularCharts
public import NullPenrose.Uniformization.FGAngularFrame
public import NullPenrose.Uniformization.FGAngularLimit
public import NullPenrose.Uniformization.FGCommonGeometry
public import NullPenrose.Uniformization.FGFlow
public import NullPenrose.Uniformization.FGGauge
public import NullPenrose.Uniformization.FGGaugeMatching
public import NullPenrose.Uniformization.FGGeneratorFlow
public import NullPenrose.Uniformization.FGGeneratorLabels
public import NullPenrose.Uniformization.FGInitialNormalization
public import NullPenrose.Uniformization.FGIntrinsicRigidity
public import NullPenrose.Uniformization.FGLabelMeasure
public import NullPenrose.Uniformization.FGLabelMetric
public import NullPenrose.Uniformization.FGLabelOrientation
public import NullPenrose.Uniformization.FGNormalBundle
public import NullPenrose.Uniformization.FGNullGauge
public import NullPenrose.Uniformization.FGObserverMetric
public import NullPenrose.Uniformization.FGObserverStress
public import NullPenrose.Uniformization.FGRadialCost
public import NullPenrose.Uniformization.FGRadialLimit

/-!
# Public axiom checks for NullPenrose, shard 9
-/

public section
/--
info: 'NullPenrose.ShearedFit.RN.Test.bochner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.bochner
/--
info: 'NullPenrose.ShearedFit.RN.Test.chi'_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.chi'_continuous
/--
info: 'NullPenrose.ShearedFit.RN.Test.correction.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.correction.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.correction_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.correction_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.adjusted.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.adjusted.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.adjustment_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.adjustment_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.bracket_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.bracket_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.first_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.first_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.loss_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.loss_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Beam.moment_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.moment_identity
/--
info: 'NullPenrose.ShearedFit.RN.Beam.operator_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.operator_tends
/--
info: 'NullPenrose.ShearedFit.RN.Sub.g_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.g_le
/--
info: 'NullPenrose.ShearedFit.RN.Sub.normalized_h' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.normalized_h
/--
info: 'NullPenrose.ShearedFit.RN.Sub.normalized_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.normalized_k
/--
info: 'NullPenrose.ShearedFit.RN.Sub.normalized_w' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.normalized_w
/--
info: 'NullPenrose.ShearedFit.RN.Sub.sqrt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.sqrt_le
/--
info: 'NullPenrose.ShearedFit.RN.charge_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.charge_bounds
/--
info: 'NullPenrose.ShearedFit.RN.hY.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.hY.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.k_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.k_bound
/--
info: 'NullPenrose.ShearedFit.RN.mass_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.mass_bounds
/--
info: 'NullPenrose.ShearedFit.RN.tidal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.tidal_bound
/--
info: 'NullPenrose.ShearedFit.RN.wY.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.wY.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.adjustment.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.adjustment.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.adjustment_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.adjustment_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.adjustment_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.adjustment_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.bracket.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.bracket.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.bracket_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.bracket_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.drift.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.drift.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.electromagnetic.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.electromagnetic.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.first.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.first.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.first_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.first_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.first_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.first_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.impact.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.impact.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.operator.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.operator.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.operator_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.operator_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.operator_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.operator_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.operator_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.operator_zero
/--
info: 'NullPenrose.ShearedFit.RN.Beam.poly.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.poly.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.ratio_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.ratio_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.row_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.row_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.row_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.row_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.srcY_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.srcY_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.κ_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.κ_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.L.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.L.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.M.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.M.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.c.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.c.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.mk.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.Beam.t.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.t.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Current.rotated.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.rotated.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Fitted.fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Fitted.fit
/--
info: 'NullPenrose.ShearedFit.RN.Fitted.plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Fitted.plus
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam_L
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam_M' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam_M
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam_c
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam_t' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam_t
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam_u
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam_y
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam_ρ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam_ρ
/--
info: 'NullPenrose.ShearedFit.RN.Test.d_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.d_sq
/--
info: 'NullPenrose.ShearedFit.RN.motion.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.motion.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.Current.Laws.angular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Laws.angular
/--
info: 'NullPenrose.ShearedFit.RN.Current.Laws.charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Laws.charge
/--
info: 'NullPenrose.ShearedFit.RN.Current.Laws.cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Laws.cone
/--
info: 'NullPenrose.ShearedFit.RN.Current.Laws.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Laws.cost
/--
info: 'NullPenrose.ShearedFit.RN.Current.Laws.skyWork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Laws.skyWork
/--
info: 'NullPenrose.ShearedFit.RN.Current.Laws.smoothWork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.Laws.smoothWork
/--
info: 'NullPenrose.ShearedFit.RN.Current.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.Current.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.Current.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.Current.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.smooth
/--
info: 'NullPenrose.ShearedFit.RN.Sub.compact_l' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.compact_l
/--
info: 'NullPenrose.ShearedFit.RN.Sub.compact_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.compact_limit
/--
info: 'NullPenrose.ShearedFit.RN.Sub.compact_travel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.compact_travel
/--
info: 'NullPenrose.ShearedFit.RN.Sub.l_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.l_bounds
/--
info: 'NullPenrose.ShearedFit.RN.Sub.l_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.l_deriv
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tendsto_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tendsto_c
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tendsto_l' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tendsto_l
/--
info: 'NullPenrose.ShearedFit.RN.dist.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.dist.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.f.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.f.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.reciprocal_area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.reciprocal_area
/--
info: 'NullPenrose.ShearedFit.RN.Beam.U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.U
/--
info: 'NullPenrose.ShearedFit.RN.Beam.inverseWeight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.inverseWeight.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.inverseWeight_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.inverseWeight_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.inverseWeight_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.inverseWeight_mul
/--
info: 'NullPenrose.ShearedFit.RN.Beam.inverseWeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.inverseWeight_pos
/--
info: 'NullPenrose.ShearedFit.RN.Beam.shift.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.shift.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.shift_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.shift_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Θ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Θ.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Θ_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Θ_formula
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Θ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Θ_pos
/--
info: 'NullPenrose.ShearedFit.RN.potential_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.potential_id
/--
info: 'NullPenrose.ShearedFit.RN.Beam.source.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.source.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.angular.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.angular.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.continuous
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.decay
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.hγ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.hγ
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.momentum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.momentum
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.momentumPair.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.momentumPair.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.pair_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.pair_cont
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.pair_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.pair_diff
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.pair_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.pair_tends
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.square.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.square.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.square_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.square_eq
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.square_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.square_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.terms.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.terms.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.terms_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.terms_eq
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.totalFlux.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.totalFlux.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.total_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.total_cont
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.total_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.total_diff
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.total_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.total_tends
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.total_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.total_zero
/--
info: 'NullPenrose.ShearedFit.RN.chargeTerms.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.chargeTerms.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.dot.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.dot.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.dot_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.dot_deriv
/--
info: 'NullPenrose.ShearedFit.RN.dot_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.dot_swap
/--
info: 'NullPenrose.ShearedFit.RN.Sub.drift_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.drift_cont
/--
info: 'NullPenrose.ShearedFit.RN.Sub.integrableK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.integrableK
/--
info: 'NullPenrose.ShearedFit.RN.Sub.integrableY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.integrableY
/--
info: 'NullPenrose.ShearedFit.RN.Sub.integrable_dk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.integrable_dk
/--
info: 'NullPenrose.ShearedFit.RN.Sub.integrable_driftY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.integrable_driftY
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tidal_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tidal_eventually
/--
info: 'NullPenrose.ShearedFit.RN.eventually_positive_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.eventually_positive_int
/--
info: 'NullPenrose.ShearedFit.RN.delay_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.delay_log
/--
info: 'NullPenrose.ShearedFit.RN.delay_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.delay_unbounded
/--
info: 'NullPenrose.ShearedFit.RN.drag.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.drag.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.drag_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.drag_ratio
/--
info: 'NullPenrose.ShearedFit.RN.peak_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.peak_remainder
/--
info: 'NullPenrose.ShearedFit.RN.speed_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.speed_cost
/--
info: 'NullPenrose.ShearedFit.RN.speed_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.speed_upper
/--
info: 'NullPenrose.ShearedFit.RN.stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.stationary
/--
info: 'NullPenrose.ShearedFit.RN.Beam.A.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.A.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.A_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.A_det
/--
info: 'NullPenrose.ShearedFit.RN.Beam.A_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.A_symm
/--
info: 'NullPenrose.ShearedFit.RN.Beam.A_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.A_trace
/--
info: 'NullPenrose.ShearedFit.RN.Beam.A_velocity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.A_velocity
/--
info: 'NullPenrose.ShearedFit.RN.Beam.P_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.P_input
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Uvec.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Uvec.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Uvec_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Uvec_P
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Uvec_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Uvec_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Uvec_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Uvec_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Uvec_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Uvec_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Uvec_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Uvec_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Uvec_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Uvec_zero
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Vvec.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Vvec.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Vvec_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Vvec_norm
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Xvec.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Xvec.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Y.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Y.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Y_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Y_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Y_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Y_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.areaCurrent.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.areaCurrent.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.area_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.area_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.area_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.area_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.area_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.area_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.area_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.area_zero
/--
info: 'NullPenrose.ShearedFit.RN.Beam.moment_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.moment_first
/--
info: 'NullPenrose.ShearedFit.RN.Beam.target.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.target.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.y.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.y.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.P_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.P_deriv
/--
info: 'NullPenrose.ShearedFit.RN.displacement.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.displacement.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Kernel.angular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Kernel.angular
/--
info: 'NullPenrose.ShearedFit.RN.Kernel.continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Kernel.continuous
/--
info: 'NullPenrose.ShearedFit.RN.Kernel.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Kernel.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.Kernel.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Kernel.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.Kernel.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Kernel.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.Kernel.size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Kernel.size
/--
info: 'NullPenrose.ShearedFit.RN.Kernel.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Kernel.smooth
/--
info: 'NullPenrose.ShearedFit.RN.Solution.curl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Solution.curl
/--
info: 'NullPenrose.ShearedFit.RN.Solution.divergence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Solution.divergence
/--
info: 'NullPenrose.ShearedFit.RN.Solution.fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Solution.fit
/--
info: 'NullPenrose.ShearedFit.RN.Solution.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Solution.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.Solution.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Solution.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.Solution.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Solution.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.Fitted.gap_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Fitted.gap_zero
/--
info: 'NullPenrose.ShearedFit.RN.Test.gap.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.gap.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.flatprice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.flatprice
/--
info: 'NullPenrose.ShearedFit.RN.mass_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.mass_pos
/--
info: 'NullPenrose.ShearedFit.RN.shift_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.shift_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.squares
/--
info: 'NullPenrose.ShearedFit.RN.squares_for' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.squares_for
/--
info: 'NullPenrose.ShearedFit.RN.voltage_loss_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.voltage_loss_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.voltage_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.voltage_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Range.travel_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Range.travel_y
/--
info: 'NullPenrose.ShearedFit.RN.Sub.D_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.D_pos
/--
info: 'NullPenrose.ShearedFit.RN.Sub.D_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.D_sq
/--
info: 'NullPenrose.ShearedFit.RN.Sub.diff_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.diff_R
/--
info: 'NullPenrose.ShearedFit.RN.Sub.diff_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.diff_y
/--
info: 'NullPenrose.ShearedFit.RN.integral_partial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.integral_partial
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Jacobi.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Jacobi.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Jacobi_slots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Jacobi_slots
/--
info: 'NullPenrose.ShearedFit.RN.Beam.j.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.j.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.slots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.slots
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Φ_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Φ_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.ε.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.ε.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.forcing.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.forcing.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.forcing_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.forcing_linear
/--
info: 'NullPenrose.ShearedFit.RN.Sub.g_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.g_pos
/--
info: 'NullPenrose.ShearedFit.RN.Sub.k_diff_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.k_diff_s
/--
info: 'NullPenrose.ShearedFit.RN.Sub.k_diff_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.k_diff_y
/--
info: 'NullPenrose.ShearedFit.RN.Sub.l_bounds_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.l_bounds_s
/--
info: 'NullPenrose.ShearedFit.RN.Sub.l_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.l_diff
/--
info: 'NullPenrose.ShearedFit.RN.Sub.l_diff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.l_diff_zero
/--
info: 'NullPenrose.ShearedFit.RN.Sub.l_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.l_zero
/--
info: 'NullPenrose.ShearedFit.RN.Sub.smooth_gY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.smooth_gY
/--
info: 'NullPenrose.ShearedFit.RN.Sub.smooth_hY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.smooth_hY
/--
info: 'NullPenrose.ShearedFit.RN.Sub.smooth_kY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.smooth_kY
/--
info: 'NullPenrose.ShearedFit.RN.Sub.smooth_lY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.smooth_lY
/--
info: 'NullPenrose.ShearedFit.RN.Sub.smooth_wY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.smooth_wY
/--
info: 'NullPenrose.ShearedFit.RN.fY.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.fY.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.k_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.k_diff
/--
info: 'NullPenrose.ShearedFit.RN.lY.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.lY.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.lker.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.lker.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.tidal.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.tidal.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_D
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_f
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_f'_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_f'_g
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_f'_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_f'_quad
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_f_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_f_lin
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_g
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_g'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_g'
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_g'_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_g'_lin
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_g_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_g_R
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_g_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_g_c
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_g_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_g_diff
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_inv
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_k
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_kR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_kR
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_kl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_kl
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_kq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_kq
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_ratio
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tends_ratio_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tends_ratio_g
/--
info: 'NullPenrose.ShearedFit.RN.Beam.F_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.F_mono
/--
info: 'NullPenrose.ShearedFit.RN.Beam.F_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.F_zero
/--
info: 'NullPenrose.ShearedFit.RN.Beam.concomitant.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.concomitant.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.concomitant_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.concomitant_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.concomitant_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.concomitant_zero
/--
info: 'NullPenrose.ShearedFit.RN.Beam.cross.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.cross.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.cross_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.cross_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.dh_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.dh_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.h₀_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.h₀_bound
/--
info: 'NullPenrose.ShearedFit.RN.Beam.h₀_div_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.h₀_div_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.h₀_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.h₀_integral
/--
info: 'NullPenrose.ShearedFit.RN.Beam.l_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.l_zero
/--
info: 'NullPenrose.ShearedFit.RN.Beam.pflux.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.pflux.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.pflux_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.pflux_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.tune.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.tune.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.tune_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.tune_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.v.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.v.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.v_div_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.v_div_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.weight_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.weight_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.ρ_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.ρ_cont
/--
info: 'NullPenrose.ShearedFit.RN.pair_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.pair_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.operatorFar.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.operatorFar.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Fitted.meanDifference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Fitted.meanDifference
/--
info: 'NullPenrose.ShearedFit.RN.Fitted.meanFar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Fitted.meanFar
/--
info: 'NullPenrose.ShearedFit.RN.Fitted.meanGap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Fitted.meanGap
/--
info: 'NullPenrose.ShearedFit.RN.Fitted.meanPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Fitted.meanPair
/--
info: 'NullPenrose.ShearedFit.RN.HasMean.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.HasMean.add
/--
info: 'NullPenrose.ShearedFit.RN.HasMean.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.HasMean.congr
/--
info: 'NullPenrose.ShearedFit.RN.HasMean.const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.HasMean.const
/--
info: 'NullPenrose.ShearedFit.RN.HasMean.scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.HasMean.scale
/--
info: 'NullPenrose.ShearedFit.RN.HasMean.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.HasMean.sub
/--
info: 'NullPenrose.ShearedFit.RN.Test.c_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.c_cont
/--
info: 'NullPenrose.ShearedFit.RN.Test.gap.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.gap.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.meanBeam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.meanBeam
/--
info: 'NullPenrose.ShearedFit.RN.Test.meanCurl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.meanCurl
/--
info: 'NullPenrose.ShearedFit.RN.Test.meanDiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.meanDiv
/--
info: 'NullPenrose.ShearedFit.RN.Test.meanLower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.meanLower
/--
info: 'NullPenrose.ShearedFit.RN.Test.plus_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.plus_H
/--
info: 'NullPenrose.ShearedFit.RN.meanArea' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.meanArea
/--
info: 'NullPenrose.ShearedFit.RN.meanShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.meanShift
/--
info: 'NullPenrose.ShearedFit.RN.meanU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.meanU
/--
info: 'NullPenrose.ShearedFit.RN.Sub.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.ha
/--
info: 'NullPenrose.ShearedFit.RN.Sub.hy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.hy
/--
info: 'NullPenrose.ShearedFit.RN.Sub.lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.lt
/--
info: 'NullPenrose.ShearedFit.RN.Test.domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.domain
/--
info: 'NullPenrose.ShearedFit.RN.Test.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.ha
/--
info: 'NullPenrose.ShearedFit.RN.Test.hb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.hb
/--
info: 'NullPenrose.ShearedFit.RN.Test.htan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.htan
/--
info: 'NullPenrose.ShearedFit.RN.Test.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.Test.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.Test.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.Test.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.sub
/--
info: 'NullPenrose.ShearedFit.RN.Motion.coframe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Motion.coframe
/--
info: 'NullPenrose.ShearedFit.RN.Motion.continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Motion.continuous
/--
info: 'NullPenrose.ShearedFit.RN.Motion.decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Motion.decay
/--
info: 'NullPenrose.ShearedFit.RN.Motion.focus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Motion.focus
/--
info: 'NullPenrose.ShearedFit.RN.Motion.graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Motion.graph
/--
info: 'NullPenrose.ShearedFit.RN.Motion.hα₂c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Motion.hα₂c
/--
info: 'NullPenrose.ShearedFit.RN.Motion.hβ₂c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Motion.hβ₂c
/--
info: 'NullPenrose.ShearedFit.RN.Motion.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Motion.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.Motion.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Motion.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.Motion.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Motion.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.Motion.momentum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Motion.momentum
/--
info: 'NullPenrose.ShearedFit.RN.Motion.trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Motion.trace
/--
info: 'NullPenrose.ShearedFit.RN.Motion.u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Motion.u
/--
info: 'NullPenrose.ShearedFit.RN.integral_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.integral_remainder
/--
info: 'NullPenrose.ShearedFit.RN.jump_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.jump_le
/--
info: 'NullPenrose.ShearedFit.RN.Beam.QA.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.QA.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.QA_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.QA_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.QM.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.QM.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.dh.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.dh.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.frame
/--
info: 'NullPenrose.ShearedFit.RN.Beam.m_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.m_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.m_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.m_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.m₁.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.m₁.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.v_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.v_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.v_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.v_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.v_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.v_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.v₁.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.v₁.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.v₁_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.v₁_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.π₀_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.π₀_cont
/--
info: 'NullPenrose.ShearedFit.RN.normSq_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.normSq_frame
/--
info: 'NullPenrose.ShearedFit.RN.normSq_minus_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.normSq_minus_real
/--
info: 'NullPenrose.ShearedFit.RN.normSq_plus_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.normSq_plus_real
/--
info: 'NullPenrose.ShearedFit.RN.normSq_real_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.normSq_real_mul
/--
info: 'NullPenrose.ShearedFit.RN.pair.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.pair.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.pair_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.pair_diff
/--
info: 'NullPenrose.ShearedFit.RN.pair_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.pair_flip
/--
info: 'NullPenrose.ShearedFit.RN.pair_real_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.pair_real_left
/--
info: 'NullPenrose.ShearedFit.RN.pair_real_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.pair_real_right
/--
info: 'NullPenrose.ShearedFit.RN.pair_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.pair_self
/--
info: 'NullPenrose.ShearedFit.RN.Q.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Q.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Sub.U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.U
/--
info: 'NullPenrose.ShearedFit.RN.Sub.f'_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.f'_diff
/--
info: 'NullPenrose.ShearedFit.RN.Sub.f'_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.f'_initial
/--
info: 'NullPenrose.ShearedFit.RN.Sub.f_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.f_diff
/--
info: 'NullPenrose.ShearedFit.RN.Sub.g'_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.g'_diff
/--
info: 'NullPenrose.ShearedFit.RN.Sub.g_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.g_diff
/--
info: 'NullPenrose.ShearedFit.RN.Sub.g_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.g_initial
/--
info: 'NullPenrose.ShearedFit.RN.Sub.g_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.g_sq
/--
info: 'NullPenrose.ShearedFit.RN.Sub.horizon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.horizon
/--
info: 'NullPenrose.ShearedFit.RN.f''Y.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.f''Y.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.f'Y.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.f'Y.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.f_diff_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.f_diff_R
/--
info: 'NullPenrose.ShearedFit.RN.f_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.f_expand
/--
info: 'NullPenrose.ShearedFit.RN.g'Y.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.g'Y.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.gY.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.gY.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.k.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.k.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.kY.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.kY.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.k_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.k_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.lamY.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.lamY.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.mass2.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.mass2.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.qY.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.qY.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.C.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.C.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.F.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.F.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.q.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.q.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.r.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.r.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.row.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.row.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.mk.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.Current.excess.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.excess.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Current.payment.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.payment.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam_frame
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam_generator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam_generator
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam_j' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam_j
/--
info: 'NullPenrose.ShearedFit.RN.Test.beam_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.beam_ne
/--
info: 'NullPenrose.ShearedFit.RN.Test.carrier.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.carrier.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.carrier_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.carrier_excess
/--
info: 'NullPenrose.ShearedFit.RN.Test.carrier_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.carrier_price
/--
info: 'NullPenrose.ShearedFit.RN.Test.charged_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.charged_diff
/--
info: 'NullPenrose.ShearedFit.RN.Test.excess.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.excess.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.remainder.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.remainder.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.remainder_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.remainder_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.vec_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.vec_continuous
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Z.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Z.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.cross_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.cross_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.dir.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.dir.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.dir_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.dir_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.dir_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.dir_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Beam.focused.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.focused.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.focused_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.focused_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.m.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.m.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.optical.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.optical.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.optical_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.optical_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.optical_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.optical_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.optical_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.optical_lower
/--
info: 'NullPenrose.ShearedFit.RN.Beam.optical_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.optical_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.Beam.picone_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.picone_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.source_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.source_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.tune_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.tune_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.π₀.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.π₀.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Cy.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Cy.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Cy_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Cy_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Cy_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Cy_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Cy_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Cy_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.IX_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.IX_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.IX_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.IX_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.IX_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.IX_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.IY_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.IY_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.IY_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.IY_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.IY_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.IY_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Ξ_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Ξ_cont
/--
info: 'NullPenrose.ShearedFit.RN.primitive_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.primitive_cont
/--
info: 'NullPenrose.ShearedFit.RN.primitive_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.primitive_deriv
/--
info: 'NullPenrose.ShearedFit.RN.Kernel.add.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Kernel.add.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Kernel.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Kernel.mk.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.Term.sum.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.sum.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Term.sum_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.sum_kernel
/--
info: 'NullPenrose.ShearedFit.RN.shift_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.shift_pos
/--
info: 'NullPenrose.ShearedFit.RN.shift_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.shift_smooth
/--
info: 'NullPenrose.ShearedFit.RN.terms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.terms
/--
info: 'NullPenrose.ShearedFit.RN.Beam.G_zero_impact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.G_zero_impact
/--
info: 'NullPenrose.ShearedFit.RN.Beam.G₁.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.G₁.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.G₁_zero_impact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.G₁_zero_impact
/--
info: 'NullPenrose.ShearedFit.RN.Beam.IB.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.IB.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.PC_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.PC_vanish
/--
info: 'NullPenrose.ShearedFit.RN.Beam.TB.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.TB.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Z_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Z_vanish
/--
info: 'NullPenrose.ShearedFit.RN.Beam.affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.affine
/--
info: 'NullPenrose.ShearedFit.RN.Beam.affine_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.affine_radius
/--
info: 'NullPenrose.ShearedFit.RN.Beam.c_zero_impact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.c_zero_impact
/--
info: 'NullPenrose.ShearedFit.RN.Beam.constant_C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.constant_C
/--
info: 'NullPenrose.ShearedFit.RN.Beam.domain_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.domain_ae
/--
info: 'NullPenrose.ShearedFit.RN.Beam.domain_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.domain_open
/--
info: 'NullPenrose.ShearedFit.RN.Beam.domain_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.domain_zero
/--
info: 'NullPenrose.ShearedFit.RN.Beam.intercept_of_flat_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.intercept_of_flat_H
/--
info: 'NullPenrose.ShearedFit.RN.Beam.linear_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.linear_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.segment_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.segment_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.target_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.target_zero
/--
info: 'NullPenrose.ShearedFit.RN.Beam.v_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.v_vanish
/--
info: 'NullPenrose.ShearedFit.RN.Beam.zeroFlux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.zeroFlux
/--
info: 'NullPenrose.ShearedFit.RN.Beam.zero_at_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.zero_at_far
/--
info: 'NullPenrose.ShearedFit.RN.Beam.zero_impact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.zero_impact
/--
info: 'NullPenrose.ShearedFit.RN.Beam.zero_tide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.zero_tide
/--
info: 'NullPenrose.ShearedFit.RN.Carrier.W_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Carrier.W_zero
/--
info: 'NullPenrose.ShearedFit.RN.Test.excess.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.excess.congr_simp
/--
info: 'NullPenrose.ShearedFit.RN.Test.gap_slots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.gap_slots
/--
info: 'NullPenrose.ShearedFit.RN.Test.gap_zero_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.gap_zero_flux
/--
info: 'NullPenrose.ShearedFit.RN.AtEquality.H_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.AtEquality.H_eq_zero
/--
info: 'NullPenrose.ShearedFit.RN.AtEquality.area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.AtEquality.area
/--
info: 'NullPenrose.ShearedFit.RN.AtEquality.b_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.AtEquality.b_eq_zero
/--
info: 'NullPenrose.ShearedFit.RN.AtEquality.coframe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.AtEquality.coframe
/--
info: 'NullPenrose.ShearedFit.RN.AtEquality.focusing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.AtEquality.focusing
/--
info: 'NullPenrose.ShearedFit.RN.AtEquality.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.AtEquality.initial
/--
info: 'NullPenrose.ShearedFit.RN.AtEquality.initial_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.AtEquality.initial_ae
/--
info: 'NullPenrose.ShearedFit.RN.AtEquality.intercept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.AtEquality.intercept
/--
info: 'NullPenrose.ShearedFit.RN.AtEquality.saturation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.AtEquality.saturation
/--
info: 'NullPenrose.ShearedFit.RN.Fitted.atEquality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Fitted.atEquality
/--
info: 'NullPenrose.ShearedFit.RN.flatprice_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.flatprice_eq
/--
info: 'NullPenrose.ShearedFit.RN.flatprice_eq_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.flatprice_eq_data
/--
info: 'NullPenrose.ShearedFit.RN.sky_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.sky_zero
/--
info: 'NullPenrose.ShearedFit.RN.Sub.L_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.L_pos
/--
info: 'NullPenrose.ShearedFit.RN.Sub.c_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.c_le
/--
info: 'NullPenrose.ShearedFit.RN.Sub.diff_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.diff_c
/--
info: 'NullPenrose.ShearedFit.RN.Sub.smooth_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.smooth_L
/--
info: 'NullPenrose.ShearedFit.RN.Sub.smooth_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.smooth_c
/--
info: 'NullPenrose.ShearedFit.RN.delay.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.delay.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.delay_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.delay_diff
/--
info: 'NullPenrose.ShearedFit.RN.delay_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.delay_mono
/--
info: 'NullPenrose.ShearedFit.RN.delay_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.delay_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.delay_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.delay_zero
/--
info: 'NullPenrose.ShearedFit.RN.dist_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.dist_cont
/--
info: 'NullPenrose.ShearedFit.RN.dist_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.dist_int
/--
info: 'NullPenrose.ShearedFit.RN.drag_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.drag_cont
/--
info: 'NullPenrose.ShearedFit.RN.drag_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.drag_diff
/--
info: 'NullPenrose.ShearedFit.RN.drag_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.drag_int
/--
info: 'NullPenrose.ShearedFit.RN.length_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.length_mono
/--
info: 'NullPenrose.ShearedFit.RN.length_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.length_pos
/--
info: 'NullPenrose.ShearedFit.RN.smooth_delay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.smooth_delay
/--
info: 'NullPenrose.ShearedFit.RN.smooth_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.smooth_dist
/--
info: 'NullPenrose.ShearedFit.RN.smooth_drag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.smooth_drag
/--
info: 'NullPenrose.ShearedFit.RN.smooth_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.smooth_length
/--
info: 'NullPenrose.ShearedFit.RN.smooth_speed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.smooth_speed
/--
info: 'NullPenrose.ShearedFit.RN.speed_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.speed_anti
/--
info: 'NullPenrose.ShearedFit.RN.speed_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.speed_le
/--
info: 'NullPenrose.ShearedFit.RN.speed_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.speed_sq
/--
info: 'NullPenrose.ShearedFit.RN.Sub.baseX_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.baseX_diff
/--
info: 'NullPenrose.ShearedFit.RN.Sub.baseX_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.baseX_jacobian
/--
info: 'NullPenrose.ShearedFit.RN.Sub.chi_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.chi_diff
/--
info: 'NullPenrose.ShearedFit.RN.Sub.chi_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.chi_jacobian
/--
info: 'NullPenrose.ShearedFit.RN.Sub.smooth_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.smooth_chi
/--
info: 'NullPenrose.ShearedFit.RN.c.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.c.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.chi.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.chi.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.chi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.chi_eq
/--
info: 'NullPenrose.ShearedFit.RN.Term.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.bounded
/--
info: 'NullPenrose.ShearedFit.RN.Term.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.cross
/--
info: 'NullPenrose.ShearedFit.RN.Term.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.degree
/--
info: 'NullPenrose.ShearedFit.RN.Term.dens.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.dens.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Term.derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.derivative
/--
info: 'NullPenrose.ShearedFit.RN.Term.diff_dens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.diff_dens
/--
info: 'NullPenrose.ShearedFit.RN.Term.edge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.edge
/--
info: 'NullPenrose.ShearedFit.RN.Term.flat_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.flat_at_zero
/--
info: 'NullPenrose.ShearedFit.RN.Term.hA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.hA
/--
info: 'NullPenrose.ShearedFit.RN.Term.hT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.hT
/--
info: 'NullPenrose.ShearedFit.RN.Term.hW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.hW
/--
info: 'NullPenrose.ShearedFit.RN.Term.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.mk.inj
/--
info: 'NullPenrose.ShearedFit.RN.Term.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.mk.injEq
/--
info: 'NullPenrose.ShearedFit.RN.Term.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.mk.sizeOf_spec
/--
info: 'NullPenrose.ShearedFit.RN.Term.smooth_corr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.smooth_corr
/--
info: 'NullPenrose.ShearedFit.RN.Term.smooth_dens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.smooth_dens
/--
info: 'NullPenrose.ShearedFit.RN.Term.smooth_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.smooth_slice
/--
info: 'NullPenrose.ShearedFit.RN.Term.subnear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.subnear
/--
info: 'NullPenrose.ShearedFit.RN.Term.subnear_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.subnear_fixed
/--
info: 'NullPenrose.ShearedFit.RN.Term.kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.kernel
/--
info: 'NullPenrose.ShearedFit.RN.Term.point_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.point_bound
/--
info: 'NullPenrose.ShearedFit.RN.Term.segment_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.segment_bound
/--
info: 'NullPenrose.ShearedFit.RN.Term.time_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Term.time_bound
/--
info: 'NullPenrose.ShearedFit.RN.Beam.B_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.B_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Cfar.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Cfar.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Cm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Cm.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Cm_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Cm_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Cx.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Cx.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Cylim.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Cylim.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Im_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Im_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.PC_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.PC_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.PCfar.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.PCfar.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Tm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Tm.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.V_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.V_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.concomitant_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.concomitant_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.cross_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.cross_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.h₀_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.h₀_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.moment.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.moment.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.pflux_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.pflux_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.tune_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.tune_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Φ_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Φ_tends
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Φfar.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Φfar.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.δ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.δ.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.ζ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.ζ.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.ρ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.ρ.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.pair_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.pair_tends
/--
info: 'NullPenrose.ShearedFit.RN.plus_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.plus_tends
/--
info: 'NullPenrose.ShearedFit.RN.Range.continuous_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Range.continuous_inv
/--
info: 'NullPenrose.ShearedFit.RN.Range.inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Range.inverse
/--
info: 'NullPenrose.ShearedFit.RN.Range.left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Range.left
/--
info: 'NullPenrose.ShearedFit.RN.Range.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Range.mono
/--
info: 'NullPenrose.ShearedFit.RN.Range.smooth_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Range.smooth_D
/--
info: 'NullPenrose.ShearedFit.RN.Range.smooth_l' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Range.smooth_l
/--
info: 'NullPenrose.ShearedFit.RN.Range.smooth_travel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Range.smooth_travel
/--
info: 'NullPenrose.ShearedFit.RN.Range.travel_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Range.travel_diff
/--
info: 'NullPenrose.ShearedFit.RN.Sub.D_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.D_le
/--
info: 'NullPenrose.ShearedFit.RN.Sub.R_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.R_zero
/--
info: 'NullPenrose.ShearedFit.RN.Sub.above' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.above
/--
info: 'NullPenrose.ShearedFit.RN.Sub.ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.ge
/--
info: 'NullPenrose.ShearedFit.RN.Sub.gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.gt
/--
info: 'NullPenrose.ShearedFit.RN.Sub.pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.pos
/--
info: 'NullPenrose.ShearedFit.RN.Sub.smooth_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.smooth_R
/--
info: 'NullPenrose.ShearedFit.RN.Sub.spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.spec
/--
info: 'NullPenrose.ShearedFit.RN.travel.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.travel.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.wadd_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.wadd_left
/--
info: 'NullPenrose.ShearedFit.RN.wadd_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.wadd_right
/--
info: 'NullPenrose.ShearedFit.RN.wedge_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.wedge_cont
/--
info: 'NullPenrose.ShearedFit.RN.wedge_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.wedge_det
/--
info: 'NullPenrose.ShearedFit.RN.wedge_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.wedge_diff
/--
info: 'NullPenrose.ShearedFit.RN.wedge_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.wedge_identity
/--
info: 'NullPenrose.ShearedFit.RN.wedge_tends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.wedge_tends
/--
info: 'NullPenrose.ShearedFit.RN.wscale_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.wscale_left
/--
info: 'NullPenrose.ShearedFit.RN.wscale_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.wscale_right
/--
info: 'NullPenrose.ShearedFit.RN.wsub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.wsub_left
/--
info: 'NullPenrose.ShearedFit.RN.wsub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.wsub_right
/--
info: 'NullPenrose.ShearedFit.RN.wzero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.wzero_left
/--
info: 'NullPenrose.ShearedFit.RN.wzero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.wzero_right
/--
info: 'NullPenrose.ShearedFit.RN.Current.pairing.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Current.pairing.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Sub.k_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.k_initial
/--
info: 'NullPenrose.ShearedFit.RN.Sub.normalize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.normalize
/--
info: 'NullPenrose.ShearedFit.RN.Sub.w_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.w_flat
/--
info: 'NullPenrose.ShearedFit.RN.Sub.w_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.w_initial
/--
info: 'NullPenrose.ShearedFit.RN.anisotropic.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.anisotropic.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.chargeWeight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.chargeWeight.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.isotropic.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.isotropic.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.C₀.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.C₀.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Sub.tendsto_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Sub.tendsto_R
/--
info: 'NullPenrose.ShearedFit.RN.Test.D_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.D_sq
/--
info: 'NullPenrose.ShearedFit.RN.Test.H.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.H.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.basis.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.basis.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.f_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.f_pos
/--
info: 'NullPenrose.ShearedFit.RN.Test.horizon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.horizon
/--
info: 'NullPenrose.ShearedFit.RN.Test.radius.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.radius.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.radius_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.radius_pos
/--
info: 'NullPenrose.ShearedFit.RN.Test.smooth_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.smooth_radius
/--
info: 'NullPenrose.ShearedFit.RN.Test.smooth_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.smooth_y
/--
info: 'NullPenrose.ShearedFit.RN.Test.sub_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.sub_at
/--
info: 'NullPenrose.ShearedFit.RN.Test.y_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.y_deriv
/--
info: 'NullPenrose.ShearedFit.RN.Test.φ_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.φ_deriv
/--
info: 'NullPenrose.ShearedFit.RN.Test.φ_grad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.φ_grad
/--
info: 'NullPenrose.ShearedFit.RN.Test.φ_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.φ_smooth
/--
info: 'NullPenrose.ShearedFit.RN.Test.φ_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.φ_tendsto
/--
info: 'NullPenrose.ShearedFit.RN.Test.φ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.φ_zero
/--
info: 'NullPenrose.ShearedFit.RN.Test.φ₁.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.φ₁.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Test.φ₁_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Test.φ₁_nonneg
/--
info: 'NullPenrose.ShearedFit.RN.electricGradient.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.electricGradient.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.g.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.g.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.q₀.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.q₀.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.sky.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.sky.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.B.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.B.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.B_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.B_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.B_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.B_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.B_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.B_zero
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Cm_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Cm_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Cm_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Cm_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Dm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Dm.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.F_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.F_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.F_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.F_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.F_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.F_pos
/--
info: 'NullPenrose.ShearedFit.RN.Beam.F₁_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.F₁_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.F₁_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.F₁_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.F₁_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.F₁_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.G.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.G.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.G_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.G_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.G_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.G_pos
/--
info: 'NullPenrose.ShearedFit.RN.Beam.G₁_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.G₁_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.G₁_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.G₁_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.IX.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.IX.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.IY.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.IY.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Im.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Im.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Im_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Im_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Im_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Im_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.K_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.K_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.L_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.L_pos
/--
info: 'NullPenrose.ShearedFit.RN.Beam.M_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.M_det
/--
info: 'NullPenrose.ShearedFit.RN.Beam.M_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.M_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.PC.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.PC.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.PC_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.PC_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.PC_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.PC_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.P_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.P_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.h₀.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.h₀.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.h₀_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.h₀_cont
/--
info: 'NullPenrose.ShearedFit.RN.Beam.h₀_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.h₀_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.h₀_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.h₀_zero
/--
info: 'NullPenrose.ShearedFit.RN.Beam.l.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.l.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.l_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.l_diff
/--
info: 'NullPenrose.ShearedFit.RN.Beam.srcC.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.srcC.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.srcM.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.srcM.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.srcM_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.srcM_eq
/--
info: 'NullPenrose.ShearedFit.RN.Beam.weight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.weight.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.weight_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.weight_pos
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Λ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Λ.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.Φ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.Φ.eq_1
/--
info: 'NullPenrose.ShearedFit.RN.Beam.ρ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.Beam.ρ_pos
/--
info: 'NullPenrose.ShearedFit.RN.minus_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.minus_diff
/--
info: 'NullPenrose.ShearedFit.RN.plus_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.RN.plus_diff
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.Regular.finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.Regular.finite
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.Regular.integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.Regular.integrable
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.Regular.line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.Regular.line
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.Regular.measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.Regular.measurable
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.Regular.slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.Regular.slice
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.complete
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.increment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.increment
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.integrated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.integrated
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.charge_limit_along' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.charge_limit_along
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cometric_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cometric_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.connection_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.connection_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.connection_vector_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.connection_vector_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.logLapse.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.logLapse.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.logLapse_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.logLapse_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.logLapse_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.logLapse_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.radius_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.radius_ratio
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.tends_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.tends_radius
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.one_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.one_order
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.acceleration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.acceleration
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.affine_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.affine_ratio
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.compose_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.compose_order
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.continuous
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coord_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coord_radius
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coordinate_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coordinate_bot
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coordinate_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coordinate_continuous
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coordinate_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coordinate_deriv
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coordinate_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coordinate_left
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coordinate_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coordinate_right
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coordinate_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coordinate_strict
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coordinate_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coordinate_tendsto
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coordinate_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.coordinate_zero
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.deficit.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.deficit.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.deficit_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.deficit_continuous
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.deficit_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.deficit_order
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.deficit_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.deficit_tail
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.intercept.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.intercept.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.lapse.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.lapse.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.lapse_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.lapse_continuous
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.lapse_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.lapse_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.lapse_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.lapse_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.lapse_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.lapse_positive
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.lapse_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.lapse_tendsto
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.mk.inj
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.mk.injEq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.order
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.positive
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radial_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radial_ratio
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radius_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radius_coord
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radius_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radius_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radius_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radius_error
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radius_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radius_ge
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radius_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radius_gt
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radius_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radius_shift
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radius_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radius_tendsto
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radius_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.radius_zero
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.shift_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.shift_order
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.speed.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.speed.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.speed_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.speed_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.speed_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.speed_order
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.speed_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.speed_pos
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.κ_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Ray.κ_tail
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.balance_of_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.balance_of_decay
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.cost_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.cost_decay
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.cost_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.cost_integrable
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.flux_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.flux_integrable
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.flux_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.flux_nonneg
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.incoming_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.incoming_decay
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cone_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cone_bound
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.decay_rays' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.decay_rays
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.slope_charge_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.slope_charge_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.mean.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.mean.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.average
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.balance
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.continuous
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.equation
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.integrated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.integrated
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.matter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.matter
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.measured_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.measured_regular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.metric
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.screen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.screen
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.source
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.tangential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.tangential
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.variation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.variation
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.vector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.vector
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.energyDensity.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.energyDensity.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.meanIntercept.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.meanIntercept.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.measured.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.measured.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.measured_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.measured_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.pressureDensity.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.pressureDensity.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.rate.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.rate.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.accumulated.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Balance.accumulated.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.flat_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.flat_energy
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.flux_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.Cross.flux_ae
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.connectionSq.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.connectionSq.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.flat.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.flat.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.flat_scaled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.flat_scaled
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.flux.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.flux.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.flux_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.flux_integrable
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.flux_scaled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.flux_scaled
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.matter.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.matter.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.offset.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.offset.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.pressure.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.pressure.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.radius.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.radius.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.weighted_average_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.weighted_average_iff
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.weighted_integrable_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.weighted_integrable_iff
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.add
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.congr
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.radial_graph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.radial_graph
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.raised' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.raised
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.raised_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.raised_zero
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.change.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.change.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.change_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.change_radial
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.change_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.change_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.divergence_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.divergence_add
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.divergence_force' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.divergence_force
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.divergence_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.divergence_neg
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.firstOrder_change' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.firstOrder_change
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.flux.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.flux.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.flux_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.flux_exact
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.flux_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.flux_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.follows.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.follows.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.laplace_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.laplace_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.logSlope.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.logSlope.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.logSlope_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.logSlope_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.logSlope_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.logSlope_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.source.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.source.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.source_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.source_jet
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.divergence.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.divergence.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Bundle.terminal.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Bundle.terminal.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.charge_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.charge_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.continuous_of_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.continuous_of_joint
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.integral_of_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.integral_of_joint
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.intercept_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.intercept_integrable
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.measured_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.measured_joint
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.measured_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.measured_uniform
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.terminal_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.terminal_mean
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.uniform_of_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.uniform_of_joint
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.divergence_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.divergence_continuous
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.mean_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.mean_divergence
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.mean_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.mean_laplacian
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.mean_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.mean_weight
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.measured_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.measured_mass
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.observed.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.observed.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.weight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.weight.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.weight_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.weight_continuous
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.weight_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.weight_pos
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.weighted_change' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.weighted_change
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.angular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.angular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.apply
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.chain
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.div_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.div_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.fixed
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.gradient
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.limit_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.limit_regular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.prod
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.raise_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.raise_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.regular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.smul
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Jet.value
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.derivative_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.derivative_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.inverse
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.inverse_scaled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.inverse_scaled
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.moving' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.moving
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.moving_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.moving_zero
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.offset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.offset
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.positive
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.regular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.scaled_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.scaled_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.unbounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Levels.unbounded
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.inverse_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.inverse_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.scaled_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.scaled_div
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.Orders.derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.Orders.derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.Orders.inverse_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.Orders.inverse_order
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.Orders.kappa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.Orders.kappa
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.Orders.matter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.Orders.matter
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.Orders.metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.Orders.metric
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.Orders.shear_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.Orders.shear_order
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.Orders.square_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.Orders.square_order
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Radiation.decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Radiation.decay
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.Covers.above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.Covers.above
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.dominant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.dominant
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.geometry
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.matter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.matter
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.metric.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.metric.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.metric_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.metric_continuous
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.metric_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.metric_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.normalized
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.positive
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.nondegenerate
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.zero_of_polarized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.zero_of_polarized
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.affine_speed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.affine_speed
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cometric.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cometric.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cone
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.connection.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.connection.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.connection_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.connection_pair
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.connection_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.connection_tan
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cost.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cost.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cost_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cost_nonneg
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cost_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cost_zero
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.geodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.geodesic
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.scale.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.scale.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.scale_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.scale_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.scale_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.scale_pos
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.vector.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.vector.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.vector_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.vector_lower
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.vector_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.vector_tan
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Radiation.mk.inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Radiation.mk.inj
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Radiation.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Radiation.mk.injEq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Radiation.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Radiation.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Bundle.affine_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Bundle.affine_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Bundle.mass.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Bundle.mass.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Bundle.pressure.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Bundle.pressure.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Bundle.sectionRadius.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Bundle.sectionRadius.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.graphPressure.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.graphPressure.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.graph_pressure_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.graph_pressure_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.observed_graph_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.observed_graph_limit
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Surface.density.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Surface.density.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.density_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.density_sq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.density_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.density_weight
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.screen.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.screen.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.screen_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.screen_positive
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.adj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.adj
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.area' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.area
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.block_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.block_det
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.block_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.block_symm
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.block_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.block_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.dual_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.dual_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.inverse
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.normal
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.positive
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.strict
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.symm
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.symmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.symmetric
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Riemannian.tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.angular.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.angular.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Power.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Power.bound
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Power.primitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Power.primitive
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Power.tail_estimate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Power.tail_estimate
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.extend.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.extend.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.extend_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.extend_continuous
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.tail.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.tail.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.tail_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.tail_continuous
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.tail_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.tail_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.tail_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.tail_difference
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.tail_extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.tail_extend
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.tail_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.tail_zero
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.calibrated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.calibrated
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.chart
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.covers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.covers
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.gauge.congr_simp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.gauge.congr_simp
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.initial
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.levels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.levels
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.mk.inj
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.mk.injEq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.positive
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.remaining
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Cut.smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.add
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.bilinear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.bilinear
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.continuous
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.delta
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.diff
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.fixed
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.integrate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.integrate
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.linear
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.lower
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.neg
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.of_le
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.second
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.smul
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.sub
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.value
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Order.weaken' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Order.weaken
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.bilinear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.bilinear
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.linear
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.lower
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauss.K.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauss.K.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauss.K_brioschi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauss.K_brioschi
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauss.K_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauss.K_frame
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauss.area_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauss.area_pos
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauss.brioschi_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauss.brioschi_mean
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauss.density_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauss.density_mean
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauss.exists_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauss.exists_chart
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauss.exists_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauss.exists_extension
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.angle.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.angle.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.chart_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.chart_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.chart_derivative_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.chart_derivative_injective
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.chart_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.chart_injective
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.chart_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.chart_radius
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.chart_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.chart_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.coord.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.coord.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.coord_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.coord_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.coord_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.coord_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.coord_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.coord_radial
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.coord_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.coord_radius
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.coord_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.coord_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.coord_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.coord_strict
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.d.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.d.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.d_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.d_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.decay
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.graph_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.graph_deriv
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.graph_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.graph_escape
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.graph_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.graph_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.intercept.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.intercept.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.intercept_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.intercept_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.intercept_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.intercept_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.local_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.local_inverse
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.mk.inj
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.mk.injEq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.order
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.positive
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.radial_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.radial_escape
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.radius_differential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.radius_differential
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.radius_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.radius_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.remaining_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.remaining_decay
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.remaining_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.remaining_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.remaining_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.remaining_radial
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.shift_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.shift_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.add
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.bound_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.bound_product
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.smul
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.zero
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform2.delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform2.delta
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.delta.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.delta.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.radius_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.radius_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.sky_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.sky_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.uniform_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.uniform_iff
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.derivative_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.derivative_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.graph_differential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.graph_differential
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.levels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.levels
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.pressure_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.pressure_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.primitive_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.primitive_joint
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.remaining_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.remaining_joint
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.second_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.second_order
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.vanish
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.add
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.apply
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.chain
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.congr
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.differential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.differential
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.fixed
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.limit_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.limit_regular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.ordinary
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.prod
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.regular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.smul
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.sub
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Joint.value
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.R.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.R.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.flux_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.flux_joint
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.graph_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.graph_joint
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.joint_deficit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.joint_deficit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.logSlope_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.logSlope_joint
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.observed_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.observed_joint
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.pressure_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.pressure_joint
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.radialGraph.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.radialGraph.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.scaled_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.scaled_source
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.skyEnd_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.skyEnd_pt
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.source_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.source_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.divergence_scaled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.divergence_scaled
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.trace_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.trace_continuous
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.FirstJet.angular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.FirstJet.angular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.FirstJet.limit_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.FirstJet.limit_regular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.FirstJet.radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.FirstJet.radial
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.FirstJet.regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.FirstJet.regular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.FirstJet.value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.FirstJet.value
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.follows_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.follows_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.follows_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.follows_joint
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.follows_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.follows_zero
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.gradient_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.gradient_joint
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.inverse_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.inverse_joint
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.logDerivative.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.logDerivative.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.logDerivative_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.logDerivative_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.logDerivative_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.logDerivative_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.radius_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.radius_positive
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.source_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.source_joint
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.tilted.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.tilted.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.tilted_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.tilted_escape
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.tilted_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.tilted_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.tilted_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.tilted_positive
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.tilted_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.tilted_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.UniformExpansion.connection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.UniformExpansion.connection
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.UniformExpansion.lapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.UniformExpansion.lapse
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.UniformExpansion.pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.UniformExpansion.pressure
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.UniformExpansion.tensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.UniformExpansion.tensor
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.along' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.along
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.integrable
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.majorant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.majorant
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.primitive_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.primitive_order
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform2.derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform2.derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform2.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform2.first
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform2.integrate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform2.integrate
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform2.second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform2.second
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform2.second_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform2.second_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform2.smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform2.smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform2.value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform2.value
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.primitive_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.primitive_continuous
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.primitive_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.primitive_deriv
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.primitive_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.primitive_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.primitive_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.primitive_radial
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.shift.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.shift.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.shift_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.shift_continuous
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.shift_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.shift_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.connection_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.connection_data
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.connection_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.connection_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cost_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cost_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.density_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.density_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.dual_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.dual_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.graphFlux_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.graphFlux_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.graph_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.graph_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.incoming_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.incoming_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.lapse_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.lapse_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.metric_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.metric_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.polar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.polar
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.pressure_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.pressure_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.screen_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.screen_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.shear_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.shear_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.slope
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.vector_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.vector_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.vector_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.vector_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.RegularFields.connection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.RegularFields.connection
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.RegularFields.incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.RegularFields.incoming
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.RegularFields.metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.RegularFields.metric
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.RegularFields.mixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.RegularFields.mixed
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.RegularFields.nonaffine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.RegularFields.nonaffine
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.RegularFields.outgoing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.RegularFields.outgoing
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.RegularFields.pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.RegularFields.pressure
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.drift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.drift
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.projection
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.reciprocal_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.reciprocal_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.cross
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.rate_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.rate_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.screen_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.screen_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.cross
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.regular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.smooth_kappa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SkyFamily.smooth_kappa
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.boost_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.boost_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.adjoint
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.cofactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.cofactor
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.cols_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.cols_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.density
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.determinant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.determinant
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.flux
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.gauss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.gauss
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.screen_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.screen_trace
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.tangent_part' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.tangent_part
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.logLapse_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.logLapse_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.radius_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.radius_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.scale_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.scale_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.tilted_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Gauge.tilted_section
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.add
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.clm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.clm
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.comp
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.congr
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.const
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.div
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.divergence
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.dot
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.gradient
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.inv
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.mul
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.neg
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.of_le
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.of_uncurry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.of_uncurry
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.point
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.prod
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.regular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.slice
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.smul
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.spatial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.spatial
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.spatial_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.spatial_deriv
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.sq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.sqrt
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.SectionAt.sub
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Decays.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Decays.lower
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.connection_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.connection_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.expansion_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.expansion_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.level_grad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.level_grad
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.metric_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.metric_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.optical_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.optical_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.shape.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.shape.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.transformedConnection.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.transformedConnection.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.transformedMetric.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.transformedMetric.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.derivative_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.derivative_tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.derivative_tracefree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.derivative_tracefree
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.lapse_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.lapse_decay
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.optical.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.optical.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.optical_mat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.optical_mat
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.quadratic.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.quadratic.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.quadratic_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.quadratic_cont
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.quadratic_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.quadratic_smul
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.reciprocal.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.reciprocal.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.shear_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.shear_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.trace3_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.trace3_comp
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.trace3_mat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.trace3_mat
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.unscale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.unscale
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.vanishing_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.vanishing_trace
/--
info: 'NullPenrose.ShearedFit.Observer.f.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Observer.f.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.action_direction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.action_direction
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.action_space' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.action_space
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.action_time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.action_time
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.axis_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.axis_norm
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.components
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.covariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.covariance
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.current.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.current.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.current_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.current_integrable
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.direction.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.direction.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.equality_iff_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.equality_iff_rest
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.factor_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.factor_cont
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.factor_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.factor_positive
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.invariant.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.invariant.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.lorentz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.lorentz
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.momentum.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.momentum.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.pulled_current' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.pulled_current
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.rest_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.rest_exists
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.rest_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.rest_iff
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.rest_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.rest_mass
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.sky_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.sky_apply
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.sky_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.sky_measure
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.transformed.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.transformed.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.transformed_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.transformed_apply
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.charge_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.charge_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.charges_of_evolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.charges_of_evolution
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.momentumL_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.momentumL_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.normalized_momentum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.normalized_momentum
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.rest_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.rest_criterion
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.solved_charges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.solved_charges
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.add
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.bilinear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.bilinear
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.const
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.continuous
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.divide_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.divide_radius
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.fixed
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.linear
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.lower
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.mul
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.neg
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.radial_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.radial_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.radius
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.smul
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.sub
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.sum
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.uniform_unscale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.uniform_unscale
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.weaken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.weaken
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.zero
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.Uniform.radius
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.ambient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.ambient
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.chain_rule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.chain_rule
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.derivative_change' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.derivative_change
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.diag.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.diag.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.diag_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.diag_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.diff
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.dilation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.dilation
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.divided' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.divided
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.factor_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.factor_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.slope.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.slope.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.slope_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.slope_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.tends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.tends
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.transformed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.transformed
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.uniform
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.ScaledOrder.value
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Affine.radial.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Affine.radial.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.angular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.angular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.connection_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.connection_order
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.firstOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.firstOrder
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.matter_in' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.matter_in
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.matter_out' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.matter_out
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.metric
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.mixed
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.mk.inj
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.mk.injEq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.nonaffinity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.nonaffinity
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.pressure
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.pressure_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.pressure_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.radial
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.tracefree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.Orders.tracefree
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.deviation_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.deviation_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.deviation_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.deviation_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Smooth.deviation_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Smooth.deviation_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.FirstOrder.div_force_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.FirstOrder.div_force_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.FirstOrder.force_derivative_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.FirstOrder.force_derivative_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.amplitude.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.amplitude.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.contracted.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.contracted.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.div_force' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.div_force
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.div_force_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.div_force_correction
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.div_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.div_linear
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.div_radialFlux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.div_radialFlux
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.driving_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.driving_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.driving_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.driving_diff
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.driving_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.driving_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.force.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.force.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.force_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.force_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.graph.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.graph.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.level.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.level.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.radialFlux_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.radialFlux_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.radialFlux_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.radialFlux_tendsto
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.tangent_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.tangent_congr
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.tendsto_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.tendsto_dot
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.tendsto_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.tendsto_eval
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.correction_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.correction_apply
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.correction_tracefree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.correction_tracefree
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.div_gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.div_gradient
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.flux_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.flux_metric
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.level_gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.level_gradient
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.radialFlux.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.radialFlux.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.reciprocal_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.reciprocal_apply
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.reciprocal_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.reciprocal_inverse
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.reciprocal_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.reciprocal_metric
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.trace3.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.trace3.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.trace3_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.trace3_apply
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.trace3_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.trace3_frame
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.Cone.cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.Cone.cone
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.Cone.incoming_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.Cone.incoming_nonneg
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.Cone.pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.Cone.pos
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.Cone.transform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.Cone.transform
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.Cone.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.Cone.upper
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.Positive.nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.Positive.nonneg
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.Positive.strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.Positive.strict
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.Positive.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.Positive.symm
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.boosted_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.boosted_cone
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.boosted_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.boosted_decay
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.charge.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.charge.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.decay_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.decay_bound
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.decay_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.decay_mono
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.decay_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.decay_scale
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.flux_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.flux_decay
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.incoming.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.incoming.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.mixed.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.mixed.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.mixed_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.mixed_decay
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.original' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.original
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.positive_of_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.positive_of_near
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Matter.rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Matter.rotate
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.boostedP.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.boostedP.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.boosted_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.boosted_eq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.boosted_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.boosted_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.connection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.connection
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.div_b' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.div_b
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.graphP.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.graphP.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.graphP_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.graphP_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.integrable
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.laplace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.laplace
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.lapse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.lapse
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.mass_equality_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.mass_equality_iff
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.mixed
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.mk.inj
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.mk.injEq
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.momentum_covariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.momentum_covariant
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.pressure
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.tangent
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.tensor
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.Expansion.tf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.Expansion.tf
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.divergence_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.divergence_frame
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.factor.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.factor.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.tangentialTrace.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.tangentialTrace.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.tangentialTrace_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.tangentialTrace_frame
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.tensorDiv_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.tensorDiv_frame
/--
info: 'NullPenrose.ShearedFit.Observer.b.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Observer.b.eq_1
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.FirstOrder.angular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.FirstOrder.angular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.FirstOrder.graph_angular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.FirstOrder.graph_angular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.FirstOrder.graph_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.FirstOrder.graph_limit
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.FirstOrder.graph_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.FirstOrder.graph_regular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.FirstOrder.limit_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.FirstOrder.limit_regular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.FirstOrder.map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.FirstOrder.map
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.FirstOrder.radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.FirstOrder.radial
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.FirstOrder.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.FirstOrder.regular
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.FirstOrder.value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.FirstOrder.value
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.amplitude_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.amplitude_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.amplitude_firstOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.amplitude_firstOrder
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.drift_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.drift_pair
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.graph_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.graph_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.level_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.level_derivative
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.level_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.level_positive
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.level_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.level_smooth
/--
info: 'NullPenrose.Uniformization.Bondi.Rest.level_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.Bondi.Rest.level_tendsto
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.OnSheet.affine_of_equality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.OnSheet.affine_of_equality
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.OnSheet.affine_of_schwarzschild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.OnSheet.affine_of_schwarzschild
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.OnSheet.boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.OnSheet.boundary
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.OnSheet.equality_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.OnSheet.equality_iff
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.OnSheet.limit_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.OnSheet.limit_iff
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.OnSheet.schwarzschild_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.OnSheet.schwarzschild_iff
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.at_time' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.at_time
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.speed_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.speed_pos
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.weight_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.weight_eq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Schwarzschild.energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Schwarzschild.energy
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Schwarzschild.expanding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Schwarzschild.expanding
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Schwarzschild.metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Schwarzschild.metric
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Schwarzschild.pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Schwarzschild.pressure
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Schwarzschild.torsion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Schwarzschild.torsion
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Along.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Along.mul
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.along_classic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.along_classic
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.angular_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.angular_derivative
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.asEnd_components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.asEnd_components
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.displacement.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.displacement.eq_1
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.extend.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.extend.eq_1
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.extend_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.extend_point
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.frame_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.frame_entry
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.from_classic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.from_classic
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.from_classic_eventually' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.from_classic_eventually
/--
info: 'NullPenrose.Uniformization.FG.Data.Atlas.converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.Atlas.converges
/--
info: 'NullPenrose.Uniformization.FG.Data.atlas_controlled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.atlas_controlled
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.det_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.det_smooth
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.diff
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.fC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.fC
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.f_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.f_eq
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_apply
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_cancel
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_comp
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_congr
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_identity
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_inverse
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_invertible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_invertible
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_normal
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_regular
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame_tangent
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.gC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.gC
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.g_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.g_eq
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.jacobian.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.jacobian.eq_1
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.jacobian_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.jacobian_apply
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.jacobian_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.jacobian_identity
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.jacobian_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.jacobian_regular
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.mk.congr_simp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.mk.congr_simp
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.mk.inj
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.mk.injEq
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.smooth_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.smooth_project
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.symm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.symm.eq_1
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.tangent
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.derivative_on_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.derivative_on_sphere
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Along.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Along.add
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Along.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Along.congr
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Along.const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Along.const
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Along.diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Along.diff
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Along.diff₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Along.diff₀
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Along.joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Along.joint
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Along.map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Along.map
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Along.param' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Along.param
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Along.pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Along.pi
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Along.precomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Along.precomp
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Along.prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Along.prod
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Along.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Along.smooth
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Along.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Along.tangent
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Along.value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Along.value
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Converges.comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Converges.comp
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Converges.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Converges.congr
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Converges.const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Converges.const
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Converges.frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Converges.frame
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Converges.frames' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Converges.frames
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Converges.inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Converges.inverse
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Converges.jacobian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Converges.jacobian
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Converges.point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Converges.point
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Converges.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Converges.symm
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Frames.derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Frames.derivative
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Frames.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Frames.symm
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Points.inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Points.inverse
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.app_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.app_limit
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.points_of_frames' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.points_of_frames
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.uniform_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.uniform_sky
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.e_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.e_cont
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.matter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.matter
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.metric
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.mk.inj
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.mk.injEq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.normalized
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.p_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.p_cont
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.positive
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.pressure
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.regular
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.schwarzschild_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.schwarzschild_iff
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.smooth
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.tangent
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.torsion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.torsion
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.w_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.w_cont
/--
info: 'NullPenrose.Uniformization.FG.Flow.FullFlow.cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.FullFlow.cancel
/--
info: 'NullPenrose.Uniformization.FG.Flow.FullFlow.compose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.FullFlow.compose
/--
info: 'NullPenrose.Uniformization.FG.Flow.FullFlow.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.FullFlow.mk.inj
/--
info: 'NullPenrose.Uniformization.FG.Flow.FullFlow.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.FullFlow.mk.injEq
/--
info: 'NullPenrose.Uniformization.FG.Flow.FullFlow.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.FullFlow.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.FG.Flow.FullFlow.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.FullFlow.regular
/--
info: 'NullPenrose.Uniformization.FG.Flow.FullFlow.solve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.FullFlow.solve
/--
info: 'NullPenrose.Uniformization.FG.Flow.FullFlow.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.FullFlow.zero
/--
info: 'NullPenrose.Uniformization.FG.Flow.autonomous_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.autonomous_continuous
/--
info: 'NullPenrose.Uniformization.FG.Flow.clipped.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.clipped.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Flow.continuous_clipped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.continuous_clipped
/--
info: 'NullPenrose.Uniformization.FG.Flow.exists_resolvent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.exists_resolvent
/--
info: 'NullPenrose.Uniformization.FG.Flow.extend.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.extend.congr_simp
/--
info: 'NullPenrose.Uniformization.FG.Flow.extend.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.extend.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Flow.family' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.family
/--
info: 'NullPenrose.Uniformization.FG.Flow.family_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.family_of_bound
/--
info: 'NullPenrose.Uniformization.FG.Flow.family_of_local_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.family_of_local_bounds
/--
info: 'NullPenrose.Uniformization.FG.Flow.flow_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.flow_of_bound
/--
info: 'NullPenrose.Uniformization.FG.Flow.flow_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.flow_of_compact
/--
info: 'NullPenrose.Uniformization.FG.Flow.flow_of_local_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.flow_of_local_bounds
/--
info: 'NullPenrose.Uniformization.FG.Flow.global_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.global_unique
/--
info: 'NullPenrose.Uniformization.FG.Flow.order_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.order_ne
/--
info: 'NullPenrose.Uniformization.FG.Flow.order_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.order_pos
/--
info: 'NullPenrose.Uniformization.FG.Flow.postcomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.postcomp
/--
info: 'NullPenrose.Uniformization.FG.Flow.primitive_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.primitive_apply
/--
info: 'NullPenrose.Uniformization.FG.Flow.regular_iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.regular_iterate
/--
info: 'NullPenrose.Uniformization.FG.Flow.resolvent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.resolvent
/--
info: 'NullPenrose.Uniformization.FG.Flow.solution_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.solution_unique
/--
info: 'NullPenrose.Uniformization.FG.Flow.timeField.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.timeField.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Flow.timeField_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.timeField_bound
/--
info: 'NullPenrose.Uniformization.FG.Flow.timeField_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.timeField_const
/--
info: 'NullPenrose.Uniformization.FG.Flow.timeField_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.timeField_regular
/--
info: 'NullPenrose.Uniformization.FG.Flow.truncation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.truncation
/--
info: 'NullPenrose.Uniformization.FG.Flow.update.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.update.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Flow.weight_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.weight_apply
/--
info: 'NullPenrose.Uniformization.FG.Flow.weight_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Flow.weight_neg
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.affine_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.affine_C1
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.affine_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.affine_eq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.bounded
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.connection_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.connection_limit
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.cost_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.cost_cont
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.delay_gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.delay_gradient
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.derivative
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.derivative_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.derivative_eq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.e_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.e_cont
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.grad_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.grad_limit
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.initial_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.initial_limit
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.jacobian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.jacobian
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.labels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.labels
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.matter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.matter
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.matter_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.matter_eq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.matter_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.matter_limit
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.measure_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.measure_C1
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.measure_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.measure_eq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.mk.inj
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.mk.injEq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.p_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.p_cont
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.pressure
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.pressure_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.pressure_limit
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.rate_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.rate_limit
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.shift_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.shift_eq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.tangent
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.torsion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.torsion
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.w_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.w_cont
/--
info: 'NullPenrose.Uniformization.FG.Rest.backShift.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.backShift.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Rest.dot_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.dot_limit
/--
info: 'NullPenrose.Uniformization.FG.Rest.tangent_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.tangent_limit
/--
info: 'NullPenrose.Uniformization.FG.LastCut.Matching.angular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.Matching.angular
/--
info: 'NullPenrose.Uniformization.FG.LastCut.Matching.boost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.Matching.boost
/--
info: 'NullPenrose.Uniformization.FG.LastCut.Matching.connection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.Matching.connection
/--
info: 'NullPenrose.Uniformization.FG.LastCut.Matching.incoming' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.Matching.incoming
/--
info: 'NullPenrose.Uniformization.FG.LastCut.Matching.log_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.Matching.log_derivative
/--
info: 'NullPenrose.Uniformization.FG.LastCut.Matching.outgoing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.Matching.outgoing
/--
info: 'NullPenrose.Uniformization.FG.LastCut.Matching.radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.Matching.radius
/--
info: 'NullPenrose.Uniformization.FG.LastCut.Matching.transformed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.Matching.transformed
/--
info: 'NullPenrose.Uniformization.FG.LastCut.StripMatch.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.StripMatch.boundary
/--
info: 'NullPenrose.Uniformization.FG.LastCut.StripMatch.compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.StripMatch.compatible
/--
info: 'NullPenrose.Uniformization.FG.LastCut.StripMatch.dominant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.StripMatch.dominant
/--
info: 'NullPenrose.Uniformization.FG.LastCut.StripMatch.horizon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.StripMatch.horizon
/--
info: 'NullPenrose.Uniformization.FG.LastCut.StripMatch.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.StripMatch.initial
/--
info: 'NullPenrose.Uniformization.FG.LastCut.StripMatch.match_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.StripMatch.match_cut
/--
info: 'NullPenrose.Uniformization.FG.LastCut.StripMatch.matter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.StripMatch.matter
/--
info: 'NullPenrose.Uniformization.FG.LastCut.StripMatch.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.StripMatch.regular
/--
info: 'NullPenrose.Uniformization.FG.LastCut.StripMatch.trapped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.StripMatch.trapped
/--
info: 'NullPenrose.Uniformization.FG.LastCut.Z_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.Z_pair
/--
info: 'NullPenrose.Uniformization.FG.LastCut.chart_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.chart_diff
/--
info: 'NullPenrose.Uniformization.FG.LastCut.chart_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.chart_regular
/--
info: 'NullPenrose.Uniformization.FG.LastCut.chart_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.chart_tangent
/--
info: 'NullPenrose.Uniformization.FG.LastCut.radius_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.radius_pos
/--
info: 'NullPenrose.Uniformization.FG.LastCut.rawZ_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.rawZ_pair
/--
info: 'NullPenrose.Uniformization.FG.LastCut.terminal_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.LastCut.terminal_pair
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.angular_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.angular_deriv
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.conserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.conserve
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.derivative
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.drift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.drift
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.field_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.field_regular
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.first
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.flow_fromWall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.flow_fromWall
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.flow_toWall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.flow_toWall
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.fromWall.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.fromWall.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.from_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.from_regular
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.from_to' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.from_to
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.from_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.from_unit
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.from_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.from_zero
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.mk.inj
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.mk.injEq
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.mk.sizeOf_spec
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.near
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.on_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.on_sky
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.regular
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.remap_inv_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.remap_inv_pt
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.remap_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.remap_pt
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.solve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.solve
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.tangent
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.toWall.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.toWall.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.to_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.to_from
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.to_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.to_regular
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.to_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.to_unit
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.to_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.to_zero
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.transported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.transported
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.wall_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.wall_eq
/--
info: 'NullPenrose.Uniformization.FG.Data.generatorFlow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.generatorFlow
/--
info: 'NullPenrose.Uniformization.FG.Data.projectedVelocity.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.projectedVelocity.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Data.projected_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.projected_regular
/--
info: 'NullPenrose.Uniformization.FG.Data.projected_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.projected_tangent
/--
info: 'NullPenrose.Uniformization.FG.wall_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.wall_cutoff
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.frame.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.backward_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.backward_frame
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.backward_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.backward_zero
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.converges
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.transportFrame_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.transportFrame_regular
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.along_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.along_ray
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.label_convergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.label_convergence
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.labels_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.labels_apply
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.initial
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.normalized.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.normalized.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.normalized_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.normalized_cont
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.radius_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.radius_cont
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.radius_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.radius_normalized
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.rescale.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.rescale.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.weight.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.weight.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.weight_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.weight_cont
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.weight_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.InitialGauge.weight_tangent
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.back_change' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.back_change
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.change_area' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.change_area
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.change_matter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.change_matter
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.change_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.change_metric
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.change_pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.change_pressure
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.change_time' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.change_time
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.change_torsion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.change_torsion
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.regular
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.rescaled_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.rescaled_eq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.rescaled_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.rescaled_pos
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.rescaling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.rescaling
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.saturated_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.Restriction.saturated_shift
/--
info: 'NullPenrose.Uniformization.FG.Rest.Sheet.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Sheet.mk.congr_simp
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.Schwarzschild.energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.Schwarzschild.energy
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.Schwarzschild.metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.Schwarzschild.metric
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.Schwarzschild.pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.Schwarzschild.pressure
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.Schwarzschild.radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.Schwarzschild.radial
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.Schwarzschild.torsion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.Schwarzschild.torsion
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.block_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.block_limit
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.boundary
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.equality_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.equality_iff
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.pulled_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.pulled_limit
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.round_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.round_metric
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.schwarzschild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.Common.schwarzschild
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.round_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.round_iff
/--
info: 'NullPenrose.Uniformization.FG.Rest.Geometry.radius.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Geometry.radius.eq_1
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Along.gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Along.gradient
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Converges.measure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Converges.measure
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Converges.measure_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Converges.measure_bounded
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Converges.measure_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Converges.measure_gradient
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.jacobian_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.jacobian_eq
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.measure.congr_simp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.measure.congr_simp
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.measure_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.measure_eq
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.measure_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.measure_pos
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.measure_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.measure_regular
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.measure_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.measure_sq
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.sqrt_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.sqrt_regular
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.smooth_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.smooth_extension
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.tgrad_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.tgrad_component
/--
info: 'NullPenrose.Uniformization.FG.Rest.Geometry.block_components' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Geometry.block_components
/--
info: 'NullPenrose.Uniformization.FG.Rest.Geometry.components.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Geometry.components.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Rest.Geometry.det_components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Geometry.det_components
/--
info: 'NullPenrose.Uniformization.FG.Rest.Geometry.det_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Geometry.det_tangent
/--
info: 'NullPenrose.Uniformization.FG.Rest.Geometry.gramDet.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Geometry.gramDet.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Rest.Geometry.gramDet_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Geometry.gramDet_aux
/--
info: 'NullPenrose.Uniformization.FG.Rest.Geometry.gramDet_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Geometry.gramDet_cont
/--
info: 'NullPenrose.Uniformization.FG.Rest.Geometry.pulledAxes_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Geometry.pulledAxes_tangent
/--
info: 'NullPenrose.Uniformization.FG.Rest.Geometry.pulled_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Geometry.pulled_det
/--
info: 'NullPenrose.Uniformization.FG.Rest.Geometry.radius_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Geometry.radius_cont
/--
info: 'NullPenrose.Uniformization.FG.Rest.Geometry.ray_of_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Geometry.ray_of_pullback
/--
info: 'NullPenrose.Uniformization.FG.Rest.Geometry.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Geometry.split
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.comp
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.Oriented.symm
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.jacobian_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.jacobian_cancel
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.jacobian_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.jacobian_comp
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.Diffeo.jacobian_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.Diffeo.jacobian_ne
/--
info: 'NullPenrose.Uniformization.FG.AngularFlow.oriented_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.AngularFlow.oriented_triple
/--
info: 'NullPenrose.Uniformization.FG.Data.Atlas.Coordinates.oriented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.Atlas.Coordinates.oriented
/--
info: 'NullPenrose.Uniformization.FG.Data.GeneratorFlow.oriented' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.GeneratorFlow.oriented
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.labels_oriented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.labels_oriented
/--
info: 'NullPenrose.Uniformization.FG.Rest.celestial_oriented' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.celestial_oriented
/--
info: 'NullPenrose.Uniformization.FG.Data.diff_ell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.diff_ell
/--
info: 'NullPenrose.Uniformization.FG.Data.diff_inward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.diff_inward
/--
info: 'NullPenrose.Uniformization.FG.Data.evaluation_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.evaluation_deriv
/--
info: 'NullPenrose.Uniformization.FG.Data.evaluation_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.evaluation_diff
/--
info: 'NullPenrose.Uniformization.FG.Data.graph_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.graph_diff
/--
info: 'NullPenrose.Uniformization.FG.Data.graph_velocity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.graph_velocity
/--
info: 'NullPenrose.Uniformization.FG.Data.null_parallel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.null_parallel
/--
info: 'NullPenrose.Uniformization.FG.Data.pairing.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.pairing.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Data.physical_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.physical_symmetric
/--
info: 'NullPenrose.Uniformization.FG.Data.tangent_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.tangent_derivative
/--
info: 'NullPenrose.Uniformization.FG.Data.N_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.N_radial
/--
info: 'NullPenrose.Uniformization.FG.Data.christoffel_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.christoffel_scale
/--
info: 'NullPenrose.Uniformization.FG.Data.christoffel_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.christoffel_sub
/--
info: 'NullPenrose.Uniformization.FG.Data.ell_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.ell_first
/--
info: 'NullPenrose.Uniformization.FG.Data.expansion_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.expansion_scale
/--
info: 'NullPenrose.Uniformization.FG.Data.mean_rescaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.mean_rescaled
/--
info: 'NullPenrose.Uniformization.FG.Data.normalForm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.normalForm.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Data.normalForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.normalForm_eq
/--
info: 'NullPenrose.Uniformization.FG.Data.normalForm_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.normalForm_scale
/--
info: 'NullPenrose.Uniformization.FG.Data.pairing_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.pairing_N
/--
info: 'NullPenrose.Uniformization.FG.Data.pairing_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.pairing_scale
/--
info: 'NullPenrose.Uniformization.FG.Data.pairing_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Data.pairing_sub
/--
info: 'NullPenrose.Uniformization.FG.dfield.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.dfield.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.basis_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.basis_linear
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.block_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.block_scale
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.dx_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.dx_axis
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.dx_dy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.dx_dy
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.matric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.matric
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.matter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.matter
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.metric
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.preserve_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.preserve_metric
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.pressure
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.pulledAxes_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.pulledAxes_comp
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.pulled_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.pulled_block
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.scale_back' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.scale_back
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.sky_back' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.sky_back
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.torsion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.torsion
/--
info: 'NullPenrose.ShearedFit.Observer.physical.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Observer.physical.eq_1
/--
info: 'NullPenrose.ShearedFit.Physical.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Physical.mk.congr_simp
/--
info: 'NullPenrose.ShearedFit.Physical.shiftW.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Physical.shiftW.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.back_components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.back_components
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.back_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.back_dot
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.connection_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.connection_dot
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.dx_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.dx_tangent
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.dy_dx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.dy_dx
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.gram_compose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.gram_compose
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.gram_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.gram_left
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.gram_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.gram_right
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.gram_scale_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.gram_scale_pair
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.push_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.push_dot
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.scale_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.scale_positive
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.scale_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.scale_smooth
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.scaled_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.scaled_energy
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.stress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.stress
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.stress_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.stress_interior
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.stress_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.stress_scale
/--
info: 'NullPenrose.Uniformization.FG.Rest.Reboost.unboost_time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Reboost.unboost_time
/--
info: 'NullPenrose.ShearedFit.Physical.ambientOuter.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Physical.ambientOuter.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.area
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.integrated_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.integrated_rate
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.kinetic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.kinetic
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.outer_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.outer_price
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.price_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.price_eq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.radius
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.rate_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.rate_eq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.saturated
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.torsion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.torsion
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.vacuum
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.volume_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.volume_eq
/--
info: 'NullPenrose.Uniformization.FG.Rest.Branch.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Branch.zero
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.branch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.branch
/--
info: 'NullPenrose.Uniformization.FG.Rest.angularCost.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.angularCost.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Rest.tilt.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.tilt.eq_1
/--
info: 'NullPenrose.Uniformization.FG.Rest.AtRest.energy_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.AtRest.energy_iff
/--
info: 'NullPenrose.Uniformization.FG.Rest.Exhaustion.equality_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Exhaustion.equality_iff
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.bounds
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.cost_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.cost_limit
/--
info: 'NullPenrose.Uniformization.FG.Rest.Gauge.Radial.energy_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FG.Rest.Gauge.Radial.energy_limit
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.FinallyExpanding.expanding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.FinallyExpanding.expanding
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.InitiallyTrapped.trapped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.InitiallyTrapped.trapped
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.admissible
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.cut
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.expanding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.expanding
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.frame
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.mk.inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.mk.inj
/--
info: 'NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedFit.Horizon.Gaussian.Affine.Segment.mk.injEq
