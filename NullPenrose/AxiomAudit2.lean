module

public import NullPenrose.Schwarzschild
public import NullPenrose.Matrix2x2
public import NullPenrose.Green
public import NullPenrose.Picone
public import NullPenrose.Squares
public import NullPenrose.BochnerFit
public import NullPenrose.FiniteInequality
public import NullPenrose.SphereCalculus
public import NullPenrose.SphereMaximum
public import NullPenrose.SkyDivergence
public import NullPenrose.CoframeTransport
public import NullPenrose.PerRayDerivations
public import NullPenrose.GeneralCoframeReduction
public import NullPenrose.DelayAndDegree
public import NullPenrose.ChargedPenrose
public import NullPenrose.BondiAdS
public import NullPenrose.NonzeroImpactAndBalance
public import NullPenrose.NonzeroImpactFull
public import NullPenrose.NonzeroImpactRay
public import NullPenrose.SphericalHodge
public import NullPenrose.NullConstraints
public import NullPenrose.SharpnessAndBochner
public import NullPenrose.RayFamily
public import NullPenrose.AdaptedFrame
public import NullPenrose.RoundRay
public import NullPenrose.SkyTransport
public import NullPenrose.Degree
public import NullPenrose.Uniformization
public import NullPenrose.NonzeroImpactWitness
public import NullPenrose.ShearedSkyTransport
public import NullPenrose.SphericalHarmonics
public import NullPenrose.Theorem12Fit
public import NullPenrose.SphereGreenOperator
public import NullPenrose.Lemma10Uniformity
public import NullPenrose.ShearedNonzeroImpactComplete
public import NullPenrose.Potential.SphericalPotential
public import NullPenrose.Potential.UnconditionalFit
public import NullPenrose.Potential.NonlinearUniformization
public import NullPenrose.Potential.SphereSchauderKernel
public import NullPenrose.Potential.SphereSchauderBootstrap
public import NullPenrose.Potential.Theorem12Unconditional
public import NullPenrose.Characteristic.SkyFields
public import NullPenrose.Characteristic.SmoothBalance
public import NullPenrose.Characteristic.RotatingRho
public import NullPenrose.Characteristic.BalanceAndSheared
public import NullPenrose.Characteristic.ChargedSheet
public import NullPenrose.Characteristic.ZonalCaps
public import NullPenrose.Characteristic.CapFamily
public import NullPenrose.Characteristic.ChargedAndResolution

/-!
# Complete axiom audit (NullPenrose, shard 2/3)

Every exported `theorem` and `lemma` in this library is checked with `#guard_msgs in #print axioms`
to ensure it depends only on a subset of Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero custom axioms).
-/

public section

/-! ### `NullPenrose/NonzeroImpactRay.lean` -/

/--
info: 'NullPenrose.NonzeroImpactRay.x_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.x_tail
/--
info: 'NullPenrose.NonzeroImpactRay.y_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.y_tail
/--
info: 'NullPenrose.NonzeroImpactRay.Tm_row0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Tm_row0
/--
info: 'NullPenrose.NonzeroImpactRay.Kmat_mul_adapted_row1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Kmat_mul_adapted_row1
/--
info: 'NullPenrose.NonzeroImpactRay.Tm_row1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Tm_row1
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_kx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_kx
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_Ky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_Ky
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_Ix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_Ix
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_bb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_bb
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_int_kc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_int_kc
/--
info: 'NullPenrose.NonzeroImpactRay.cont_linI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_linI
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_int_linI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_int_linI
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_g_sub_gp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_g_sub_gp
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_fluxT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_fluxT
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_PsiT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_PsiT
/--
info: 'NullPenrose.NonzeroImpactRay.cont_fluxT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_fluxT
/--
info: 'NullPenrose.NonzeroImpactRay.cont_PsiT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_PsiT
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Lam_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Lam_T
/--
info: 'NullPenrose.NonzeroImpactRay.bound_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.bound_T
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_wf
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_PpSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_PpSeq
/--
info: 'NullPenrose.NonzeroImpactRay.Ppoly_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Ppoly_eq
/--
info: 'NullPenrose.NonzeroImpactRay.ftc_two_piece' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.ftc_two_piece
/--
info: 'NullPenrose.NonzeroImpactRay.L_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.L_pos
/--
info: 'NullPenrose.NonzeroImpactRay.Fy_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Fy_tail
/--
info: 'NullPenrose.NonzeroImpactRay.Φx_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Φx_tail
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Φx_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Φx_in
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Fy_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Fy_in
/--
info: 'NullPenrose.NonzeroImpactRay.cont_FyT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_FyT
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_FyT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_FyT
/--
info: 'NullPenrose.NonzeroImpactRay.comp_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.comp_cont
/--
info: 'NullPenrose.NonzeroImpactRay.comp_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.comp_tendsto
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_fgΦx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_fgΦx
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_fgFy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_fgFy
/--
info: 'NullPenrose.NonzeroImpactRay.integral_fgΦx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integral_fgΦx
/--
info: 'NullPenrose.NonzeroImpactRay.integral_fgΦy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integral_fgΦy
/--
info: 'NullPenrose.NonzeroImpactRay.normSq_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.normSq_plus
/--
info: 'NullPenrose.NonzeroImpactRay.normSq_minus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.normSq_minus
/--
info: 'NullPenrose.NonzeroImpactRay.Φ_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Φ_tail
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Φ_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Φ_in
/--
info: 'NullPenrose.NonzeroImpactRay.cont_ΦT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_ΦT
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_ΦT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_ΦT
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_fgP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_fgP
/--
info: 'NullPenrose.NonzeroImpactRay.det_Φ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.det_Φ
/--
info: 'NullPenrose.NonzeroImpactRay.WF_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.WF_eq
/--
info: 'NullPenrose.NonzeroImpactRay.Cx_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Cx_apply
/--
info: 'NullPenrose.NonzeroImpactRay.green_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.green_identity
/--
info: 'NullPenrose.NonzeroImpactRay.wedge_ofPM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.wedge_ofPM
/--
info: 'NullPenrose.NonzeroImpactRay.wedge_x_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.wedge_x_y
/--
info: 'NullPenrose.NonzeroImpactRay.wedge_x₁_y₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.wedge_x₁_y₁
/--
info: 'NullPenrose.NonzeroImpactRay.qd_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.qd_eq
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_Brad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_Brad
/--
info: 'NullPenrose.NonzeroImpactRay.Brad_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Brad_zero
/--
info: 'NullPenrose.NonzeroImpactRay.Brad_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Brad_tail
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Brad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Brad
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_frjI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_frjI
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_Brad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_Brad
/--
info: 'NullPenrose.NonzeroImpactRay.cont_qrad_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_qrad_in
/--
info: 'NullPenrose.NonzeroImpactRay.cont_qradT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_qradT
/--
info: 'NullPenrose.NonzeroImpactRay.qrad_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.qrad_tail
/--
info: 'NullPenrose.NonzeroImpactRay.ii_qrad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.ii_qrad
/--
info: 'NullPenrose.NonzeroImpactRay.ii_xi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.ii_xi
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_PradSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_PradSeq
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_Xi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_Xi
/--
info: 'NullPenrose.NonzeroImpactRay.first_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.first_variation
/--
info: 'NullPenrose.NonzeroImpactRay.Φ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Φ_eq
/--
info: 'NullPenrose.NonzeroImpactRay.plus_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.plus_eq
/--
info: 'NullPenrose.NonzeroImpactRay.minus_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.minus_eq
/--
info: 'NullPenrose.NonzeroImpactRay.minus_sub'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.minus_sub'
/--
info: 'NullPenrose.NonzeroImpactRay.Pp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Pp_eq
/--
info: 'NullPenrose.NonzeroImpactRay.Pm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Pm_eq
/--
info: 'NullPenrose.NonzeroImpactRay.y_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.y_apply
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_plusC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_plusC
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_minusC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_minusC
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_Pp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_Pp
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_Pm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_Pm
/--
info: 'NullPenrose.NonzeroImpactRay.slots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.slots
/--
info: 'NullPenrose.NonzeroImpactRay.cont_plusOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_plusOf
/--
info: 'NullPenrose.NonzeroImpactRay.cont_minusOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_minusOf
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Cmat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Cmat
/--
info: 'NullPenrose.NonzeroImpactRay.cont_plusC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_plusC
/--
info: 'NullPenrose.NonzeroImpactRay.cont_minusC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_minusC
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Pp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Pp
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Pm_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Pm_in
/--
info: 'NullPenrose.NonzeroImpactRay.cont_wt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_wt
/--
info: 'NullPenrose.NonzeroImpactRay.contAt_wtPp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.contAt_wtPp
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_vg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_vg
/--
info: 'NullPenrose.NonzeroImpactRay.vg_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.vg_zero
/--
info: 'NullPenrose.NonzeroImpactRay.wtPp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.wtPp_eq
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_wtPp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_wtPp
/--
info: 'NullPenrose.NonzeroImpactRay.integral_wtΦ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integral_wtΦ
/--
info: 'NullPenrose.NonzeroImpactRay.integral_wtPp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integral_wtPp
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_vg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_vg
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_vhg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_vhg
/--
info: 'NullPenrose.NonzeroImpactRay.vhg_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.vhg_zero
/--
info: 'NullPenrose.NonzeroImpactRay.vhgd_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.vhgd_eq
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_vhg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_vhg
/--
info: 'NullPenrose.NonzeroImpactRay.cont_vhg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_vhg
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_Φ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_Φ
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_Pp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_Pp
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Pp_Ici' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Pp_Ici
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Pc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Pc
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_Pc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_Pc
/--
info: 'NullPenrose.NonzeroImpactRay.bound_Pc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.bound_Pc
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_QA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_QA
/--
info: 'NullPenrose.NonzeroImpactRay.cont_vhg_Ici' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_vhg_Ici
/--
info: 'NullPenrose.NonzeroImpactRay.cont_vhgd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_vhgd
/--
info: 'NullPenrose.NonzeroImpactRay.Φ1_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Φ1_tendsto
/--
info: 'NullPenrose.NonzeroImpactRay.Φ2_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Φ2_tail
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_Φ1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_Φ1
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_Φ2_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_Φ2_in
/--
info: 'NullPenrose.NonzeroImpactRay.wm_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.wm_tail
/--
info: 'NullPenrose.NonzeroImpactRay.jx_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.jx_tail
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_Gc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_Gc
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Φ2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Φ2
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Gc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Gc
/--
info: 'NullPenrose.NonzeroImpactRay.cont_wm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_wm
/--
info: 'NullPenrose.NonzeroImpactRay.cont_vhat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_vhat
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_QMZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_QMZ
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_jx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_jx
/--
info: 'NullPenrose.NonzeroImpactRay.cross_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cross_core
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_Fy_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_Fy_in
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_FyT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_FyT
/--
info: 'NullPenrose.NonzeroImpactRay.LambE_row1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.LambE_row1
/--
info: 'NullPenrose.NonzeroImpactRay.Tm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Tm_apply
/--
info: 'NullPenrose.NonzeroImpactRay.LamInf_add_Ky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.LamInf_add_Ky
/--
info: 'NullPenrose.NonzeroImpactRay.Φinf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Φinf_eq
/--
info: 'NullPenrose.NonzeroImpactRay.plus_Φinf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.plus_Φinf
/--
info: 'NullPenrose.NonzeroImpactRay.cross_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cross_identity
/--
info: 'NullPenrose.NonzeroImpactRay.f_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.f_zero
/--
info: 'NullPenrose.NonzeroImpactRay.f_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.f_pos
/--
info: 'NullPenrose.NonzeroImpactRay.kg_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.kg_pos
/--
info: 'NullPenrose.NonzeroImpactRay.cont_kg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_kg
/--
info: 'NullPenrose.NonzeroImpactRay.f_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.f_bounds
/--
info: 'NullPenrose.NonzeroImpactRay.g_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.g_bounds
/--
info: 'NullPenrose.NonzeroImpactRay.bound_Pc_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.bound_Pc_norm
/--
info: 'NullPenrose.NonzeroImpactRay.bound_vhgd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.bound_vhgd
/--
info: 'NullPenrose.NonzeroImpactRay.vhg_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.vhg_eq_integral
/--
info: 'NullPenrose.NonzeroImpactRay.bound_vhg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.bound_vhg
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_vhat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_vhat
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_Yc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_Yc
/--
info: 'NullPenrose.NonzeroImpactRay.lhs_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.lhs_eq
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_pflux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_pflux
/--
info: 'NullPenrose.NonzeroImpactRay.bulkJ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.bulkJ_eq
/--
info: 'NullPenrose.NonzeroImpactRay.bulkJ_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.bulkJ_nonneg
/--
info: 'NullPenrose.NonzeroImpactRay.bulkNM_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.bulkNM_nonneg
/--
info: 'NullPenrose.NonzeroImpactRay.pflux_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.pflux_zero
/--
info: 'NullPenrose.NonzeroImpactRay.cont_vhat_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_vhat_Ioi
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Yc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Yc
/--
info: 'NullPenrose.NonzeroImpactRay.continuousOn_pflux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.continuousOn_pflux
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_pflux_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_pflux_zero
/--
info: 'NullPenrose.NonzeroImpactRay.f_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.f_nonneg
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_sqrt_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_sqrt_f
/--
info: 'NullPenrose.NonzeroImpactRay.sqrt_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.sqrt_aux
/--
info: 'NullPenrose.NonzeroImpactRay.sq_sqrt_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.sq_sqrt_f
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_add_div_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_add_div_R
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_sqrt_f_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_sqrt_f_sub
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_g_sub_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_g_sub_s
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_g_div_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_g_div_s
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_pflux_atTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_pflux_atTop
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Wt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Wt
/--
info: 'NullPenrose.NonzeroImpactRay.norm_wm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.norm_wm_le
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_QM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_QM
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_PJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_PJ
/--
info: 'NullPenrose.NonzeroImpactRay.continuousOn_QA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.continuousOn_QA
/--
info: 'NullPenrose.NonzeroImpactRay.continuousOn_QM_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.continuousOn_QM_in
/--
info: 'NullPenrose.NonzeroImpactRay.QM_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.QM_tail
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_QAM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_QAM
/--
info: 'NullPenrose.NonzeroImpactRay.continuousAt_QAM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.continuousAt_QAM
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_primQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_primQ
/--
info: 'NullPenrose.NonzeroImpactRay.picone_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.picone_core
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_minusOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_minusOf
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_minusC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_minusC
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Cmat_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Cmat_T
/--
info: 'NullPenrose.NonzeroImpactRay.Pm_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Pm_tail
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_wtPm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_wtPm
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_wtPp2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_wtPp2
/--
info: 'NullPenrose.NonzeroImpactRay.Wt_wt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Wt_wt
/--
info: 'NullPenrose.NonzeroImpactRay.Wt_normSq_wt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Wt_normSq_wt
/--
info: 'NullPenrose.NonzeroImpactRay.dir_Lc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.dir_Lc
/--
info: 'NullPenrose.NonzeroImpactRay.dir_Qvhat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.dir_Qvhat
/--
info: 'NullPenrose.NonzeroImpactRay.dir_Qv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.dir_Qv
/--
info: 'NullPenrose.NonzeroImpactRay.dir_Qz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.dir_Qz
/--
info: 'NullPenrose.NonzeroImpactRay.dir_ReQmuz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.dir_ReQmuz
/--
info: 'NullPenrose.NonzeroImpactRay.dir_frj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.dir_frj
/--
info: 'NullPenrose.NonzeroImpactRay.green_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.green_ray
/--
info: 'NullPenrose.NonzeroImpactRay.first_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.first_ray
/--
info: 'NullPenrose.NonzeroImpactRay.cross_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cross_ray
/--
info: 'NullPenrose.NonzeroImpactRay.PicBulk_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.PicBulk_nonneg
/--
info: 'NullPenrose.NonzeroImpactRay.picone_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.picone_ray
/--
info: 'NullPenrose.NonzeroImpactRay.exists_nonzero_impact_ray_solved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.exists_nonzero_impact_ray_solved
/-! ### `NullPenrose/NonzeroImpactWitness.lean` -/

/--
info: 'NullPenrose.NonzeroImpactWitness.cK_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.cK_eq
/--
info: 'NullPenrose.NonzeroImpactWitness.LK_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.LK_eq
/--
info: 'NullPenrose.NonzeroImpactWitness.hasDerivAt_cK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.hasDerivAt_cK
/--
info: 'NullPenrose.NonzeroImpactWitness.continuousOn_LK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.continuousOn_LK
/--
info: 'NullPenrose.NonzeroImpactWitness.contDiffOn_cK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.contDiffOn_cK
/--
info: 'NullPenrose.NonzeroImpactWitness.LY_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.LY_eq
/--
info: 'NullPenrose.NonzeroImpactWitness.integrableOn_inv_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.integrableOn_inv_pow
/--
info: 'NullPenrose.NonzeroImpactWitness.hasDerivAt_lDensY_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.hasDerivAt_lDensY_y
/--
info: 'NullPenrose.NonzeroImpactWitness.Ioi_subset_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.Ioi_subset_half
/--
info: 'NullPenrose.NonzeroImpactWitness.exists_ball_qlow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.exists_ball_qlow
/--
info: 'NullPenrose.NonzeroImpactWitness.continuousOn_lDensY_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.continuousOn_lDensY_Ioi
/--
info: 'NullPenrose.NonzeroImpactWitness.continuousOn_l2Dens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.continuousOn_l2Dens
/--
info: 'NullPenrose.NonzeroImpactWitness.abs_lDensY_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.abs_lDensY_le
/--
info: 'NullPenrose.NonzeroImpactWitness.abs_l2Dens_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.abs_l2Dens_le
/--
info: 'NullPenrose.NonzeroImpactWitness.integrableOn_lDensY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.integrableOn_lDensY
/--
info: 'NullPenrose.NonzeroImpactWitness.hasDerivAt_LY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.hasDerivAt_LY
/--
info: 'NullPenrose.NonzeroImpactWitness.continuousOn_L1Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.continuousOn_L1Y
/--
info: 'NullPenrose.NonzeroImpactWitness.contDiffOn_LY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.contDiffOn_LY
/--
info: 'NullPenrose.NonzeroImpactWitness.plus_eq_zero_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.plus_eq_zero_of
/--
info: 'NullPenrose.NonzeroImpactWitness.plus_zero'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.plus_zero'
/--
info: 'NullPenrose.NonzeroImpactWitness.plus_mInt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.plus_mInt_zero
/--
info: 'NullPenrose.NonzeroImpactWitness.plus_mIoi_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.plus_mIoi_zero
/--
info: 'NullPenrose.NonzeroImpactWitness.Lamb_adapted_entries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.Lamb_adapted_entries
/--
info: 'NullPenrose.NonzeroImpactWitness.plus_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.plus_shape
/--
info: 'NullPenrose.NonzeroImpactWitness.E_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.E_round
/--
info: 'NullPenrose.NonzeroImpactWitness.E₁_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.E₁_round
/--
info: 'NullPenrose.NonzeroImpactWitness.E₂_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.E₂_round
/--
info: 'NullPenrose.NonzeroImpactWitness.plus_Tm_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.plus_Tm_round
/--
info: 'NullPenrose.NonzeroImpactWitness.ζr_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.ζr_round
/--
info: 'NullPenrose.NonzeroImpactWitness.moments_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.moments_round
/--
info: 'NullPenrose.NonzeroImpactWitness.integrableOn_kσ_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.integrableOn_kσ_y
/--
info: 'NullPenrose.NonzeroImpactWitness.integrableOn_Kσ_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.integrableOn_Kσ_y
/--
info: 'NullPenrose.NonzeroImpactWitness.integrableOn_kK_σ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.integrableOn_kK_σ
/--
info: 'NullPenrose.NonzeroImpactWitness.sigma_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.sigma_round
/--
info: 'NullPenrose.NonzeroImpactWitness.Bmom_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.Bmom_eq
/--
info: 'NullPenrose.NonzeroImpactWitness.Amom_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.Amom_eq
/--
info: 'NullPenrose.NonzeroImpactWitness.contDiffOn_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.contDiffOn_moments
/--
info: 'NullPenrose.NonzeroImpactWitness.skyRay_ζr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.skyRay_ζr
/--
info: 'NullPenrose.NonzeroImpactWitness.contDiff_bε' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.contDiff_bε
/--
info: 'NullPenrose.NonzeroImpactWitness.e3_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.e3_dot
/--
info: 'NullPenrose.NonzeroImpactWitness.dot_e3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.dot_e3
/--
info: 'NullPenrose.NonzeroImpactWitness.e3_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.e3_two
/--
info: 'NullPenrose.NonzeroImpactWitness.nVec_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.nVec_two
/--
info: 'NullPenrose.NonzeroImpactWitness.bε_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.bε_dot
/--
info: 'NullPenrose.NonzeroImpactWitness.htan_bε' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.htan_bε
/--
info: 'NullPenrose.NonzeroImpactWitness.bε_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.bε_sq
/--
info: 'NullPenrose.NonzeroImpactWitness.sqS_bε' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.sqS_bε
/--
info: 'NullPenrose.NonzeroImpactWitness.hasDerivAt_bε_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.hasDerivAt_bε_line
/--
info: 'NullPenrose.NonzeroImpactWitness.fderiv_bε' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.fderiv_bε
/--
info: 'NullPenrose.NonzeroImpactWitness.divS_bε' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.divS_bε
/--
info: 'NullPenrose.NonzeroImpactWitness.curlS_bε' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.curlS_bε
/--
info: 'NullPenrose.NonzeroImpactWitness.contDiff_hx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.contDiff_hx
/--
info: 'NullPenrose.NonzeroImpactWitness.hx_nVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.hx_nVec
/--
info: 'NullPenrose.NonzeroImpactWitness.hx_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.hx_sq_le
/--
info: 'NullPenrose.NonzeroImpactWitness.Yb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.Yb_nonneg
/--
info: 'NullPenrose.NonzeroImpactWitness.Yb_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.Yb_le
/--
info: 'NullPenrose.NonzeroImpactWitness.dc_one_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.dc_one_sq
/--
info: 'NullPenrose.NonzeroImpactWitness.Yb_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.Yb_lt
/--
info: 'NullPenrose.NonzeroImpactWitness.contDiff_uε' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.contDiff_uε
/--
info: 'NullPenrose.NonzeroImpactWitness.Yb_nVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.Yb_nVec
/--
info: 'NullPenrose.NonzeroImpactWitness.sqS_bε_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.sqS_bε_lt
/--
info: 'NullPenrose.NonzeroImpactWitness.uε_nVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.uε_nVec
/--
info: 'NullPenrose.NonzeroImpactWitness.uε_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.uε_pos
/--
info: 'NullPenrose.NonzeroImpactWitness.exists_solved_nonzero_impact_cone_b_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactWitness.exists_solved_nonzero_impact_cone_b_ne_zero
/-! ### `NullPenrose/NullConstraints.lean` -/

/--
info: 'NullPenrose.NullConstraints.structure_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.structure_eq
/--
info: 'NullPenrose.NullConstraints.conn_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.conn_unique
/--
info: 'NullPenrose.NullConstraints.CoframeJet.hasDerivAt_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.CoframeJet.hasDerivAt_det
/--
info: 'NullPenrose.NullConstraints.CoframeJet.eta_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.CoframeJet.eta_prime
/--
info: 'NullPenrose.NullConstraints.CoframeJet.eta_sub_star_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.CoframeJet.eta_sub_star_prime
/--
info: 'NullPenrose.NullConstraints.torsion_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.torsion_eq
/--
info: 'NullPenrose.NullConstraints.torsion_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.torsion_transport
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.r'_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.r'_eq_one
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.r_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.r_eq
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.r_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.r_pos
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.const_of_deriv_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.const_of_deriv_zero
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.r2P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.r2P
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.P_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.P_eq
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.cross_conserved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.cross_conserved
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.two_En' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.two_En
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.Wbar_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.Wbar_eq
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.Wbar_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.Wbar_tail
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.vol_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.vol_zero
/--
info: 'NullPenrose.NullConstraints.RadialEMCone.charge_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.RadialEMCone.charge_bound
/--
info: 'NullPenrose.NullConstraints.rn_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NullConstraints.rn_witness
/-! ### `NullPenrose/PerRayDerivations.lean` -/

/--
info: 'NullPenrose.PerRayDerivations.hasDerivAt_radB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.hasDerivAt_radB
/--
info: 'NullPenrose.PerRayDerivations.continuousAt_F_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.continuousAt_F_ray
/--
info: 'NullPenrose.PerRayDerivations.continuousAt_F1_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.continuousAt_F1_ray
/--
info: 'NullPenrose.PerRayDerivations.radial_ibp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.radial_ibp
/--
info: 'NullPenrose.PerRayDerivations.radB_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.radB_zero
/--
info: 'NullPenrose.PerRayDerivations.radB_sub_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.radB_sub_tendsto
/--
info: 'NullPenrose.PerRayDerivations.continuousOn_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.continuousOn_flux
/--
info: 'NullPenrose.PerRayDerivations.picone_integrated_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.picone_integrated_Ioo
/--
info: 'NullPenrose.PerRayDerivations.picone_integrand_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.picone_integrand_identity
/--
info: 'NullPenrose.PerRayDerivations.hasDerivAt_Y0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.hasDerivAt_Y0
/--
info: 'NullPenrose.PerRayDerivations.D_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.D_zero
/--
info: 'NullPenrose.PerRayDerivations.isRay_R0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.isRay_R0
/--
info: 'NullPenrose.PerRayDerivations.R0_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.R0_ge
/--
info: 'NullPenrose.PerRayDerivations.R0_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.R0_deriv
/--
info: 'NullPenrose.PerRayDerivations.F_R0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.F_R0
/--
info: 'NullPenrose.PerRayDerivations.F1_R0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.F1_R0
/--
info: 'NullPenrose.PerRayDerivations.F2_R0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.F2_R0
/--
info: 'NullPenrose.PerRayDerivations.G_R0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.G_R0
/--
info: 'NullPenrose.PerRayDerivations.G1_R0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.G1_R0
/--
info: 'NullPenrose.PerRayDerivations.F_R0_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.F_R0_pos
/--
info: 'NullPenrose.PerRayDerivations.integral_kernel_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.integral_kernel_zero
/--
info: 'NullPenrose.PerRayDerivations.integrableOn_inv_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.integrableOn_inv_sq
/--
info: 'NullPenrose.PerRayDerivations.integrableOn_of_le_inv_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.integrableOn_of_le_inv_sq
/--
info: 'NullPenrose.PerRayDerivations.tendsto_ratio_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.tendsto_ratio_sq
/--
info: 'NullPenrose.PerRayDerivations.integrableOn_Ioi_of_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.integrableOn_Ioi_of_Ioc
/--
info: 'NullPenrose.PerRayDerivations.s_div_cube_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.s_div_cube_le
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.continuousOn_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.continuousOn_r
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.r₁_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.r₁_tail
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.ru_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.ru_pos
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.exists_bound_r₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.exists_bound_r₁
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.exists_bound_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.exists_bound_r
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.exists_lower_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.exists_lower_r
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.exists_bound_j' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.exists_bound_j
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.continuousOn_kr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.continuousOn_kr
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.integrableOn_kr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.integrableOn_kr
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.intervalIntegrable_kr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.intervalIntegrable_kr
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_Imom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_Imom
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.continuousOn_Imom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.continuousOn_Imom
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.Imom_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.Imom_zero
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.tendsto_Imom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.tendsto_Imom
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.Ψ_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.Ψ_tail
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.continuousOn_Ψ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.continuousOn_Ψ
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.exists_bound_Ψ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.exists_bound_Ψ
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_q
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.continuousOn_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.continuousOn_q
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.q_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.q_zero
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.tendsto_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.tendsto_q
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.exists_bound_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.exists_bound_q
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_vg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_vg
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.vg_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.vg_zero
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.continuousOn_vg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.continuousOn_vg
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.tendsto_vg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.tendsto_vg
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.pqd_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.pqd_eq
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.pq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.pq_eq
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_pq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_pq
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_vh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_vh
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.continuousOn_pq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.continuousOn_pq
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.continuousOn_vh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.continuousOn_vh
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.pq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.pq_zero
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.tendsto_pq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.tendsto_pq
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.exists_bound_pq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.exists_bound_pq
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.exists_bound_pqd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.exists_bound_pqd
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.continuousOn_pqd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.continuousOn_pqd
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.Qint_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.Qint_bound
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.continuousOn_Qint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.continuousOn_Qint
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.integrableOn_Qint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.integrableOn_Qint
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.integrableOn_wv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.integrableOn_wv
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.continuousOn_F0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.continuousOn_F0
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.integrableOn_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.integrableOn_J
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.integrableOn_jx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.integrableOn_jx
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.integrableOn_frj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.integrableOn_frj
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.integrableOn_Wwv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.integrableOn_Wwv
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.dir_Qvhat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.dir_Qvhat
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.dir_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.dir_zero
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.dir_jcross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.dir_jcross
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.dir_PicJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.dir_PicJ
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.dir_frj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.dir_frj
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.continuousOn_radI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.continuousOn_radI
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.tendsto_PpSeq_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.tendsto_PpSeq_first
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.continuousOn_QΨ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.continuousOn_QΨ
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.QΨ_eq_Qint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.QΨ_eq_Qint
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.integrableOn_QΨ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.integrableOn_QΨ
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_green' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_green
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.tendsto_PpSeq_green' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.tendsto_PpSeq_green
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.Ppoly_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.Ppoly_first
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.Ppoly_green' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.Ppoly_green
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_Ψ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_Ψ
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.QΨ_ibp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.QΨ_ibp
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_Yc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_Yc
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.lhs_eq_Qint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.lhs_eq_Qint
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.bulkJ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.bulkJ_eq
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.bulkJ_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.bulkJ_nonneg
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.pflux_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.pflux_zero
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_pflux_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_pflux_inner
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_pflux_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_pflux_outer
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.continuousAt_pflux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.continuousAt_pflux
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.tendsto_pflux_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.tendsto_pflux_zero
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.tendsto_pflux_atTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.tendsto_pflux_atTop
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_primQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.hasDerivAt_primQ
/--
info: 'NullPenrose.PerRayDerivations.IsoRay.picone_improper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoRay.picone_improper
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.Cint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.Cint_eq
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.Cm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.Cm_nonneg
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.aC_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.aC_sq
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.mean_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.mean_u
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.Qvhat_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.Qvhat_eq
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.Qv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.Qv_eq
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.Pp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.Pp_eq
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.first_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.first_ray
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.cross_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.cross_ray
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.picone_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.picone_ray
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.integrand_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.integrand_ray
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.first_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.first_sky
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.squaresHyp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.squaresHyp
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.thm_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.thm_squares
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.PicBulk_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.PicBulk_nonneg
/--
info: 'NullPenrose.PerRayDerivations.IsoCone.energy_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.IsoCone.energy_ge
/--
info: 'NullPenrose.PerRayDerivations.hasDerivAt_maxsq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.hasDerivAt_maxsq
/--
info: 'NullPenrose.PerRayDerivations.hasDerivAt_wr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.hasDerivAt_wr
/--
info: 'NullPenrose.PerRayDerivations.wr_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.wr_ge
/--
info: 'NullPenrose.PerRayDerivations.wr_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.wr_zero
/--
info: 'NullPenrose.PerRayDerivations.witnessCone_aC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.witnessCone_aC
/--
info: 'NullPenrose.PerRayDerivations.witnessCone_Estar2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.witnessCone_Estar2
/--
info: 'NullPenrose.PerRayDerivations.exists_isoCone_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.PerRayDerivations.exists_isoCone_strict
/-! ### `NullPenrose/Picone.lean` -/

/--
info: 'NullPenrose.Picone.G_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.G_pos
/--
info: 'NullPenrose.Picone.G_pos_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.G_pos_at
/--
info: 'NullPenrose.Picone.hasDerivAt_δ_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.hasDerivAt_δ_at
/--
info: 'NullPenrose.Picone.hasDerivAt_δ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.hasDerivAt_δ
/--
info: 'NullPenrose.Picone.hasDerivAt_rsq_δ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.hasDerivAt_rsq_δ
/--
info: 'NullPenrose.Picone.hasDerivAt_h0sq_δ_div_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.hasDerivAt_h0sq_δ_div_f
/--
info: 'NullPenrose.Picone.hasDerivAt_h0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.hasDerivAt_h0
/--
info: 'NullPenrose.Picone.picone_pointwise_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.picone_pointwise_at
/--
info: 'NullPenrose.Picone.picone_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.picone_pointwise
/--
info: 'NullPenrose.Picone.hasDerivAt_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.hasDerivAt_normSq
/--
info: 'NullPenrose.Picone.normSq_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.normSq_split
/--
info: 'NullPenrose.Picone.h0'_div_h0_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.h0'_div_h0_at
/--
info: 'NullPenrose.Picone.h0'_div_h0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.h0'_div_h0
/--
info: 'NullPenrose.Picone.picone_total_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.picone_total_at
/--
info: 'NullPenrose.Picone.picone_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.picone_total
/--
info: 'NullPenrose.Picone.bulk_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.bulk_nonneg
/--
info: 'NullPenrose.Picone.picone_integrated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.picone_integrated
/--
info: 'NullPenrose.Picone.flux_tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.flux_tendsto_atTop
/--
info: 'NullPenrose.Picone.flux_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Picone.flux_tendsto_zero
/-! ### `NullPenrose/Potential/NonlinearUniformization.lean` -/

/--
info: 'NullPenrose.Potential.sinc_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.sinc_mul_self
/--
info: 'NullPenrose.Potential.vlen_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.vlen_smul
/--
info: 'NullPenrose.Potential.vlen_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.vlen_sq
/--
info: 'NullPenrose.Potential.expS_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.expS_zero
/--
info: 'NullPenrose.Potential.expS_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.expS_unit
/--
info: 'NullPenrose.Potential.expS_great_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.expS_great_circle
/--
info: 'NullPenrose.Potential.expS_meridian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.expS_meridian
/--
info: 'NullPenrose.Potential.hasDerivAt_expS_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.hasDerivAt_expS_line
/--
info: 'NullPenrose.Potential.hasFDerivAt_rotField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.hasFDerivAt_rotField
/--
info: 'NullPenrose.Potential.boostD_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.boostD_apply
/--
info: 'NullPenrose.Potential.hasFDerivAt_boostField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.hasFDerivAt_boostField
/--
info: 'NullPenrose.Potential.fderiv_boostField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.fderiv_boostField
/--
info: 'NullPenrose.Potential.deform_rotation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.deform_rotation
/--
info: 'NullPenrose.Potential.deform_boost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.deform_boost
/--
info: 'NullPenrose.Potential.single_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.single_dot
/--
info: 'NullPenrose.Potential.divA_boost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.divA_boost
/--
info: 'NullPenrose.Potential.cross_single_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.cross_single_self
/--
info: 'NullPenrose.Potential.divA_rotField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.divA_rotField
/--
info: 'NullPenrose.Potential.confKilling_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.confKilling_six
/--
info: 'NullPenrose.Potential.six_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.six_injective
/--
info: 'NullPenrose.Potential.inv_cosh_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.inv_cosh_eq
/--
info: 'NullPenrose.Potential.sin_merF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.sin_merF
/--
info: 'NullPenrose.Potential.hasDerivAt_merF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.hasDerivAt_merF
/--
info: 'NullPenrose.Potential.merF_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.merF_pos
/--
info: 'NullPenrose.Potential.merF_lt_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.merF_lt_pi
/--
info: 'NullPenrose.Potential.merF_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.merF_strictMono
/--
info: 'NullPenrose.Potential.merF_logTan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.merF_logTan
/--
info: 'NullPenrose.Potential.abs_merF_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.abs_merF_sub
/--
info: 'NullPenrose.Potential.cosh_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.cosh_add_le
/--
info: 'NullPenrose.Potential.abs_log_cosh_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.abs_log_cosh_sub
/--
info: 'NullPenrose.Potential.continuous_zg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.continuous_zg
/--
info: 'NullPenrose.Potential.hasDerivAt_zU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.hasDerivAt_zU
/--
info: 'NullPenrose.Potential.continuous_zU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.continuous_zU
/--
info: 'NullPenrose.Potential.zU_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.zU_strictMono
/--
info: 'NullPenrose.Potential.zPsi_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.zPsi_strictMono
/--
info: 'NullPenrose.Potential.abs_zg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.abs_zg_le
/--
info: 'NullPenrose.Potential.abs_zJ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.abs_zJ_le
/--
info: 'NullPenrose.Potential.vlen_eθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.vlen_eθ
/--
info: 'NullPenrose.Potential.zonal_uniformization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.zonal_uniformization
/--
info: 'NullPenrose.Potential.zonal_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.zonal_bounds
/--
info: 'NullPenrose.Potential.zonal_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.zonal_witness
/-! ### `NullPenrose/Potential/SphereSchauderBootstrap.lean` -/

/--
info: 'NullPenrose.Potential.Schauder.continuous_rotXf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.continuous_rotXf
/--
info: 'NullPenrose.Potential.Schauder.rotX_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.rotX_apply
/--
info: 'NullPenrose.Potential.Schauder.genX_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.genX_apply
/--
info: 'NullPenrose.Potential.Schauder.rotX_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.rotX_hasDerivAt
/--
info: 'NullPenrose.Potential.Schauder.rotX_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.rotX_dot
/--
info: 'NullPenrose.Potential.Schauder.genX_skew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.genX_skew
/--
info: 'NullPenrose.Potential.Schauder.rotX_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.rotX_zero
/--
info: 'NullPenrose.Potential.Schauder.rotX_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.rotX_inv
/--
info: 'NullPenrose.Potential.Schauder.ofLp_Om' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.ofLp_Om
/--
info: 'NullPenrose.Potential.Schauder.ofLp_Om0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.ofLp_Om0
/--
info: 'NullPenrose.Potential.Schauder.ofLp_Om1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.ofLp_Om1
/--
info: 'NullPenrose.Potential.Schauder.ofLp_Om2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.ofLp_Om2
/--
info: 'NullPenrose.Potential.Schauder.sum_inner_Om' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.sum_inner_Om
/--
info: 'NullPenrose.Potential.Schauder.hasDerivAt_liftE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.hasDerivAt_liftE
/--
info: 'NullPenrose.Potential.Schauder.liftE_R0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.liftE_R0
/--
info: 'NullPenrose.Potential.Schauder.hasDerivAt_liftE_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.hasDerivAt_liftE_apply
/--
info: 'NullPenrose.Potential.Schauder.traceE_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.traceE_apply
/--
info: 'NullPenrose.Potential.Schauder.dTrace_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.dTrace_apply
/--
info: 'NullPenrose.Potential.Schauder.continuous_liftE_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.continuous_liftE_R
/--
info: 'NullPenrose.Potential.Schauder.hasDerivAt_rotated_green' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.hasDerivAt_rotated_green
/--
info: 'NullPenrose.Potential.Schauder.fderiv_greenE_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.fderiv_greenE_rot
/--
info: 'NullPenrose.Potential.Schauder.norm_sub_le_two_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_sub_le_two_sqrt
/--
info: 'NullPenrose.Potential.Schauder.holderHalf_of_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.holderHalf_of_lipschitz
/--
info: 'NullPenrose.Potential.Schauder.exists_lipschitz_of_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.exists_lipschitz_of_contDiff
/--
info: 'NullPenrose.Potential.Schauder.convex_closedBall_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.convex_closedBall_one
/--
info: 'NullPenrose.Potential.Schauder.sph_mem_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.sph_mem_closedBall
/--
info: 'NullPenrose.Potential.Schauder.exists_holderHalf_traceE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.exists_holderHalf_traceE
/--
info: 'NullPenrose.Potential.Schauder.HolderHalf.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.HolderHalf.add
/--
info: 'NullPenrose.Potential.Schauder.HolderHalf.clm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.HolderHalf.clm
/--
info: 'NullPenrose.Potential.Schauder.HolderHalf.apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.HolderHalf.apply
/--
info: 'NullPenrose.Potential.Schauder.greenE_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.greenE_smul
/--
info: 'NullPenrose.Potential.Schauder.norm_radE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_radE
/--
info: 'NullPenrose.Potential.Schauder.fderiv_greenE_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.fderiv_greenE_eq
/--
info: 'NullPenrose.Potential.Schauder.contDiffOn_greenE_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.contDiffOn_greenE_two
/--
info: 'NullPenrose.Potential.Schauder.HolderHalf.continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.HolderHalf.continuous
/--
info: 'NullPenrose.Potential.Schauder.IsHolder.continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.IsHolder.continuous
/--
info: 'NullPenrose.Potential.Schauder.IsHolder.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.IsHolder.bounded
/--
info: 'NullPenrose.Potential.Schauder.IsHolder.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.IsHolder.add
/--
info: 'NullPenrose.Potential.Schauder.IsHolder.clm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.IsHolder.clm
/--
info: 'NullPenrose.Potential.Schauder.IsHolder.prodMk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.IsHolder.prodMk
/--
info: 'NullPenrose.Potential.Schauder.IsHolder.apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.IsHolder.apply
/--
info: 'NullPenrose.Potential.Schauder.IsHolder.comp_lipschitzOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.IsHolder.comp_lipschitzOn
/--
info: 'NullPenrose.Potential.Schauder.IsHolder.comp_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.IsHolder.comp_contDiff
/--
info: 'NullPenrose.Potential.Schauder.isHolder_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.isHolder_coe
/--
info: 'NullPenrose.Potential.Schauder.isHolder_greenOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.isHolder_greenOp
/--
info: 'NullPenrose.Potential.Schauder.greenOp_holder_half_of_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.greenOp_holder_half_of_continuous
/--
info: 'NullPenrose.Potential.Schauder.greenOp_C1_of_holder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.greenOp_C1_of_holder
/--
info: 'NullPenrose.Potential.Schauder.greenOp_C1_holder_of_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.greenOp_C1_holder_of_C1
/--
info: 'NullPenrose.Potential.Schauder.greenOp_C2_of_C1_holder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.greenOp_C2_of_C1_holder
/--
info: 'NullPenrose.Potential.Schauder.contDiff_of_contDiffOn_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.contDiff_of_contDiffOn_ne
/--
info: 'NullPenrose.Potential.Schauder.contDiff_chiE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.contDiff_chiE
/--
info: 'NullPenrose.Potential.Schauder.chiE_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.chiE_eventually_zero
/--
info: 'NullPenrose.Potential.Schauder.chiE_eventually_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.chiE_eventually_one
/--
info: 'NullPenrose.Potential.Schauder.chiE_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.chiE_sph
/--
info: 'NullPenrose.Potential.Schauder.greenV_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.greenV_pt
/--
info: 'NullPenrose.Potential.Schauder.greenV_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.greenV_trace
/--
info: 'NullPenrose.Potential.Schauder.greenV_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.greenV_tangent
/--
info: 'NullPenrose.Potential.Schauder.contDiff_greenV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.contDiff_greenV
/--
info: 'NullPenrose.Potential.Schauder.fixedPoint_bootstraps_to_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.fixedPoint_bootstraps_to_C2
/--
info: 'NullPenrose.Potential.Schauder.smoothSources_of_regularSources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.smoothSources_of_regularSources
/--
info: 'NullPenrose.Potential.Schauder.regularFixedPoints_of_smoothSources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.regularFixedPoints_of_smoothSources
/--
info: 'NullPenrose.Potential.Schauder.ellipticRegularity_greenOp_of_smoothSources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.ellipticRegularity_greenOp_of_smoothSources
/--
info: 'NullPenrose.Potential.Schauder.thm_fit_schauder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.thm_fit_schauder
/--
info: 'NullPenrose.Potential.Schauder.round_penrose_schauder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.round_penrose_schauder
/--
info: 'NullPenrose.Potential.Schauder.round_penrose_schauder_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.round_penrose_schauder_rigidity
/-! ### `NullPenrose/Potential/SphereSchauderKernel.lean` -/

/--
info: 'NullPenrose.Potential.Schauder.dotE_eq_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.dotE_eq_inner
/--
info: 'NullPenrose.Potential.Schauder.norm_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_sph
/--
info: 'NullPenrose.Potential.Schauder.norm_sub_sq_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_sub_sq_sph
/--
info: 'NullPenrose.Potential.Schauder.one_sub_dotE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.one_sub_dotE
/--
info: 'NullPenrose.Potential.Schauder.norm_sub_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_sub_le_two
/--
info: 'NullPenrose.Potential.Schauder.sph_eq_of_norm_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.sph_eq_of_norm_sub
/--
info: 'NullPenrose.Potential.Schauder.gK_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.gK_eq
/--
info: 'NullPenrose.Potential.Schauder.norm_gK_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_gK_sq
/--
info: 'NullPenrose.Potential.Schauder.norm_gK_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_gK_le
/--
info: 'NullPenrose.Potential.Schauder.norm_inv_sub_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_inv_sub_inv
/--
info: 'NullPenrose.Potential.Schauder.norm_gK_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_gK_sub_le
/--
info: 'NullPenrose.Potential.Schauder.norm_skyPt_sub_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_skyPt_sub_north
/--
info: 'NullPenrose.Potential.Schauder.norm_skyPt_sub_north_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_skyPt_sub_north_eq
/--
info: 'NullPenrose.Potential.Schauder.measurable_norm_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.measurable_norm_sub
/--
info: 'NullPenrose.Potential.Schauder.lintegral_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.lintegral_north
/--
info: 'NullPenrose.Potential.Schauder.lintegral_theta_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.lintegral_theta_eq
/--
info: 'NullPenrose.Potential.Schauder.lintegral_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.lintegral_dist
/--
info: 'NullPenrose.Potential.Schauder.integral_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.integral_dist_le
/--
info: 'NullPenrose.Potential.Schauder.integral_Icc_indicator_Icc_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.integral_Icc_indicator_Icc_le
/--
info: 'NullPenrose.Potential.Schauder.Icc_inter_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.Icc_inter_Ioi
/--
info: 'NullPenrose.Potential.Schauder.integral_cap_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.integral_cap_le
/--
info: 'NullPenrose.Potential.Schauder.integral_far_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.integral_far_le
/--
info: 'NullPenrose.Potential.Schauder.integral_cap_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.integral_cap_inv
/--
info: 'NullPenrose.Potential.Schauder.integral_far_inv_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.integral_far_inv_sq
/--
info: 'NullPenrose.Potential.Schauder.integral_cap_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.integral_cap_pow
/--
info: 'NullPenrose.Potential.Schauder.integral_cap_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.integral_cap_one
/--
info: 'NullPenrose.Potential.Schauder.inv_nonneg_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.inv_nonneg_indicator
/--
info: 'NullPenrose.Potential.Schauder.six_r_add_log_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.six_r_add_log_le
/--
info: 'NullPenrose.Potential.Schauder.integral_norm_gK_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.integral_norm_gK_sub_le
/--
info: 'NullPenrose.Potential.Schauder.greenOp_holder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.greenOp_holder
/--
info: 'NullPenrose.Potential.Schauder.greenOp_holderHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.greenOp_holderHalf
/--
info: 'NullPenrose.Potential.Schauder.exists_deriv_smoothTransition_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.exists_deriv_smoothTransition_bound
/--
info: 'NullPenrose.Potential.Schauder.cutM_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.cutM_pos
/--
info: 'NullPenrose.Potential.Schauder.abs_deriv_smoothTransition_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.abs_deriv_smoothTransition_le
/--
info: 'NullPenrose.Potential.Schauder.deriv_smoothTransition_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.deriv_smoothTransition_of_gt
/--
info: 'NullPenrose.Potential.Schauder.chiC_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.chiC_eq_zero
/--
info: 'NullPenrose.Potential.Schauder.chiC_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.chiC_eq_one
/--
info: 'NullPenrose.Potential.Schauder.psiC_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.psiC_eq_zero
/--
info: 'NullPenrose.Potential.Schauder.psiC_eq_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.psiC_eq_inv
/--
info: 'NullPenrose.Potential.Schauder.mul_psiC_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.mul_psiC_mem
/--
info: 'NullPenrose.Potential.Schauder.psiC_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.psiC_nonneg
/--
info: 'NullPenrose.Potential.Schauder.psiC_le_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.psiC_le_inv
/--
info: 'NullPenrose.Potential.Schauder.psiC_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.psiC_le
/--
info: 'NullPenrose.Potential.Schauder.contDiff_psiC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.contDiff_psiC
/--
info: 'NullPenrose.Potential.Schauder.hasDerivAt_psiC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.hasDerivAt_psiC
/--
info: 'NullPenrose.Potential.Schauder.continuous_psiC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.continuous_psiC
/--
info: 'NullPenrose.Potential.Schauder.continuous_deriv_psiC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.continuous_deriv_psiC
/--
info: 'NullPenrose.Potential.Schauder.deriv_psiC_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.deriv_psiC_of_gt
/--
info: 'NullPenrose.Potential.Schauder.deriv_psiC_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.deriv_psiC_of_lt
/--
info: 'NullPenrose.Potential.Schauder.abs_deriv_psiC_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.abs_deriv_psiC_le
/--
info: 'NullPenrose.Potential.Schauder.abs_deriv_psiC_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.abs_deriv_psiC_mul_le
/--
info: 'NullPenrose.Potential.Schauder.rk1_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.rk1_apply
/--
info: 'NullPenrose.Potential.Schauder.norm_rk1_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_rk1_le
/--
info: 'NullPenrose.Potential.Schauder.continuous_rk1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.continuous_rk1
/--
info: 'NullPenrose.Potential.Schauder.hasFDerivAt_Kc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.hasFDerivAt_Kc
/--
info: 'NullPenrose.Potential.Schauder.continuous_Kc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.continuous_Kc
/--
info: 'NullPenrose.Potential.Schauder.continuous_DKc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.continuous_DKc
/--
info: 'NullPenrose.Potential.Schauder.norm_smul_id_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_smul_id_le
/--
info: 'NullPenrose.Potential.Schauder.norm_DKc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_DKc_le
/--
info: 'NullPenrose.Potential.Schauder.norm_DKc_le_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_DKc_le_inv
/--
info: 'NullPenrose.Potential.Schauder.norm_DK_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_DK_le
/--
info: 'NullPenrose.Potential.Schauder.DKc_eq_DK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.DKc_eq_DK
/--
info: 'NullPenrose.Potential.Schauder.Kc_eq_gK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.Kc_eq_gK
/--
info: 'NullPenrose.Potential.Schauder.norm_Kc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_Kc_le
/--
info: 'NullPenrose.Potential.Schauder.integrable_of_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.integrable_of_cont
/--
info: 'NullPenrose.Potential.Schauder.zTurn_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.zTurn_north
/--
info: 'NullPenrose.Potential.Schauder.sph_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.sph_ne_zero
/--
info: 'NullPenrose.Potential.Schauder.continuous_Kc_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.continuous_Kc_right
/--
info: 'NullPenrose.Potential.Schauder.continuous_DKc_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.continuous_DKc_right
/--
info: 'NullPenrose.Potential.Schauder.continuous_DKc_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.continuous_DKc_left
/--
info: 'NullPenrose.Potential.Schauder.hasFDerivAt_greenC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.hasFDerivAt_greenC
/--
info: 'NullPenrose.Potential.Schauder.continuous_integral_DKc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.continuous_integral_DKc
/--
info: 'NullPenrose.Potential.Schauder.Kc_liftE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.Kc_liftE
/--
info: 'NullPenrose.Potential.Schauder.greenC_one_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.greenC_one_map
/--
info: 'NullPenrose.Potential.Schauder.greenC_one_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.greenC_one_north
/--
info: 'NullPenrose.Potential.Schauder.greenC_one_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.greenC_one_sph
/--
info: 'NullPenrose.Potential.Schauder.abs_aC_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.abs_aC_le
/--
info: 'NullPenrose.Potential.Schauder.norm_nrmE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_nrmE
/--
info: 'NullPenrose.Potential.Schauder.contDiffAt_nrmE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.contDiffAt_nrmE
/--
info: 'NullPenrose.Potential.Schauder.isOpen_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.isOpen_ne_zero
/--
info: 'NullPenrose.Potential.Schauder.contDiffOn_nrmE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.contDiffOn_nrmE
/--
info: 'NullPenrose.Potential.Schauder.hasFDerivAt_nrmE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.hasFDerivAt_nrmE
/--
info: 'NullPenrose.Potential.Schauder.continuousOn_fderiv_nrmE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.continuousOn_fderiv_nrmE
/--
info: 'NullPenrose.Potential.Schauder.nrmE_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.nrmE_sph
/--
info: 'NullPenrose.Potential.Schauder.radE_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.radE_eq
/--
info: 'NullPenrose.Potential.Schauder.radE_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.radE_coe
/--
info: 'NullPenrose.Potential.Schauder.radE_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.radE_sph
/--
info: 'NullPenrose.Potential.Schauder.integral_DKc_one_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.integral_DKc_one_comp
/--
info: 'NullPenrose.Potential.Schauder.greenE_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.greenE_sph
/--
info: 'NullPenrose.Potential.Schauder.sqrt_div_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.sqrt_div_sq
/--
info: 'NullPenrose.Potential.Schauder.aestronglyMeasurable_DK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.aestronglyMeasurable_DK
/--
info: 'NullPenrose.Potential.Schauder.integrable_Lg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.integrable_Lg
/--
info: 'NullPenrose.Potential.Schauder.norm_DKc_sub_DK_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_DKc_sub_DK_le
/--
info: 'NullPenrose.Potential.Schauder.norm_integral_DKc_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_integral_DKc_sub_le
/--
info: 'NullPenrose.Potential.Schauder.integral_fDKc_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.integral_fDKc_decomp
/--
info: 'NullPenrose.Potential.Schauder.norm_DphiC_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_DphiC_sub_le
/--
info: 'NullPenrose.Potential.Schauder.norm_phiC_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.norm_phiC_sub_le
/--
info: 'NullPenrose.Potential.Schauder.hasFDerivAt_greenE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.hasFDerivAt_greenE
/--
info: 'NullPenrose.Potential.Schauder.contDiffOn_greenE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Schauder.contDiffOn_greenE
/-! ### `NullPenrose/Potential/SphericalPotential.lean` -/

/--
info: 'NullPenrose.Potential.continuous_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.continuous_pt
/--
info: 'NullPenrose.Potential.pt_skyPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.pt_skyPt
/--
info: 'NullPenrose.Potential.pt_dot_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.pt_dot_self
/--
info: 'NullPenrose.Potential.pt_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.pt_north
/--
info: 'NullPenrose.Potential.nVec_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.nVec_zero
/--
info: 'NullPenrose.Potential.nVec_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.nVec_pi
/--
info: 'NullPenrose.Potential.trace_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.trace_apply
/--
info: 'NullPenrose.Potential.measurable_clm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.measurable_clm_apply
/--
info: 'NullPenrose.Potential.measurable_gK_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.measurable_gK_prod
/--
info: 'NullPenrose.Potential.continuous_pair_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.continuous_pair_sph
/--
info: 'NullPenrose.Potential.measurable_gK_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.measurable_gK_sph
/--
info: 'NullPenrose.Potential.measurable_ofLp_gK_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.measurable_ofLp_gK_left
/--
info: 'NullPenrose.Potential.measurable_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.measurable_cross
/--
info: 'NullPenrose.Potential.cos_nVec_sub_e3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.cos_nVec_sub_e3
/--
info: 'NullPenrose.Potential.nVec_cross_eθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.nVec_cross_eθ
/--
info: 'NullPenrose.Potential.ofLp_gK_skyPt_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.ofLp_gK_skyPt_north
/--
info: 'NullPenrose.Potential.sin_mul_dK_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.sin_mul_dK_north
/--
info: 'NullPenrose.Potential.sin_mul_dKcross_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.sin_mul_dKcross_north
/--
info: 'NullPenrose.Potential.continuous_fderiv_h' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.continuous_fderiv_h
/--
info: 'NullPenrose.Potential.hasDerivAt_h_θ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.hasDerivAt_h_θ
/--
info: 'NullPenrose.Potential.hasDerivAt_h_φ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.hasDerivAt_h_φ
/--
info: 'NullPenrose.Potential.continuous_dθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.continuous_dθ
/--
info: 'NullPenrose.Potential.continuous_dφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.continuous_dφ
/--
info: 'NullPenrose.Potential.continuous_h_nVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.continuous_h_nVec
/--
info: 'NullPenrose.Potential.ibp_θ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.ibp_θ
/--
info: 'NullPenrose.Potential.integrable_uncurry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.integrable_uncurry
/--
info: 'NullPenrose.Potential.greenRep_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.greenRep_north
/--
info: 'NullPenrose.Potential.greenRep_curl_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.greenRep_curl_north
/--
info: 'NullPenrose.Potential.rotY_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.rotY_cross
/--
info: 'NullPenrose.Potential.rotZ_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.rotZ_cross
/--
info: 'NullPenrose.Potential.exists_skyRot_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.exists_skyRot_cross
/--
info: 'NullPenrose.Potential.pt_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.pt_map
/--
info: 'NullPenrose.Potential.fderiv_comp_clm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.fderiv_comp_clm
/--
info: 'NullPenrose.Potential.contDiff_comp_clm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.contDiff_comp_clm
/--
info: 'NullPenrose.Potential.greenRep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.greenRep
/--
info: 'NullPenrose.Potential.greenRep_curl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.greenRep_curl
/--
info: 'NullPenrose.Potential.ofLpL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.ofLpL_apply
/--
info: 'NullPenrose.Potential.norm_ofLp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.norm_ofLp_le
/--
info: 'NullPenrose.Potential.integrable_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.integrable_of_continuous
/--
info: 'NullPenrose.Potential.measurable_ofLp_gK_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.measurable_ofLp_gK_sph
/--
info: 'NullPenrose.Potential.integrable_norm_gK_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.integrable_norm_gK_prod
/--
info: 'NullPenrose.Potential.integral_clm_greenOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.integral_clm_greenOp
/--
info: 'NullPenrose.Potential.crossL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.crossL_apply
/--
info: 'NullPenrose.Potential.norm_crossL_pt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.norm_crossL_pt_le
/--
info: 'NullPenrose.Potential.exists_bound_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.exists_bound_fderiv
/--
info: 'NullPenrose.Potential.weak_div_greenOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.weak_div_greenOp
/--
info: 'NullPenrose.Potential.weak_curl_greenOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.weak_curl_greenOp
/--
info: 'NullPenrose.Potential.nVec_cross_eφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.nVec_cross_eφ
/--
info: 'NullPenrose.Potential.map_tangent_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.map_tangent_decomp
/--
info: 'NullPenrose.Potential.cross_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.cross_tangent
/--
info: 'NullPenrose.Potential.continuous_divA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.continuous_divA
/--
info: 'NullPenrose.Potential.continuous_curlA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.continuous_curlA
/--
info: 'NullPenrose.Potential.hasFDerivAt_smul_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.hasFDerivAt_smul_field
/--
info: 'NullPenrose.Potential.divS_smul_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.divS_smul_field
/--
info: 'NullPenrose.Potential.curlS_smul_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.curlS_smul_field
/--
info: 'NullPenrose.Potential.integrable_h_divS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.integrable_h_divS
/--
info: 'NullPenrose.Potential.integrable_h_curlS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.integrable_h_curlS
/--
info: 'NullPenrose.Potential.continuous_dh_B' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.continuous_dh_B
/--
info: 'NullPenrose.Potential.continuous_dh_crossB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.continuous_dh_crossB
/--
info: 'NullPenrose.Potential.integral_mul_divS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.integral_mul_divS
/--
info: 'NullPenrose.Potential.integral_mul_curlS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.integral_mul_curlS
/--
info: 'NullPenrose.Potential.exists_skyDomain_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.exists_skyDomain_eq
/--
info: 'NullPenrose.Potential.eq_zero_of_integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.eq_zero_of_integral_sq
/--
info: 'NullPenrose.Potential.eq_zero_of_forall_c1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.eq_zero_of_forall_c1
/--
info: 'NullPenrose.Potential.integral_eq_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.integral_eq_avg
/--
info: 'NullPenrose.Potential.B_pt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.B_pt_eq
/--
info: 'NullPenrose.Potential.divS_eq_of_trace_greenOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.divS_eq_of_trace_greenOp
/--
info: 'NullPenrose.Potential.curlS_eq_of_trace_greenOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.curlS_eq_of_trace_greenOp
/--
info: 'NullPenrose.Potential.pt_mem_S2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.pt_mem_S2
/--
info: 'NullPenrose.Potential.contDiffOn_integral_weight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.contDiffOn_integral_weight_nonneg
/--
info: 'NullPenrose.Potential.contDiffOn_integral_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.contDiffOn_integral_weight
/--
info: 'NullPenrose.Potential.rodF_eq_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.rodF_eq_rot
/--
info: 'NullPenrose.Potential.contDiffAt_rodF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.contDiffAt_rodF
/--
info: 'NullPenrose.Potential.chartRot_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.chartRot_R
/--
info: 'NullPenrose.Potential.rotZ_e3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.rotZ_e3
/--
info: 'NullPenrose.Potential.chartRot_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.chartRot_north
/--
info: 'NullPenrose.Potential.continuous_rodF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.continuous_rodF
/--
info: 'NullPenrose.Potential.greenOp_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.greenOp_chart
/--
info: 'NullPenrose.Potential.contDiffOn_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.contDiffOn_psi
/--
info: 'NullPenrose.Potential.contDiff_dot_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.contDiff_dot_self
/--
info: 'NullPenrose.Potential.nrm_dot_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.nrm_dot_self
/--
info: 'NullPenrose.Potential.nrm_of_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.nrm_of_unit
/--
info: 'NullPenrose.Potential.contDiffAt_nrm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.contDiffAt_nrm
/--
info: 'NullPenrose.Potential.nrm_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.nrm_map
/--
info: 'NullPenrose.Potential.sph_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.sph_ext
/--
info: 'NullPenrose.Potential.pt_radialSph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.pt_radialSph
/--
info: 'NullPenrose.Potential.radialSph_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.radialSph_pt
/--
info: 'NullPenrose.Potential.contDiff_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.contDiff_cutoff
/--
info: 'NullPenrose.Potential.cutoff_of_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.cutoff_of_unit
/--
info: 'NullPenrose.Potential.greenExt_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.greenExt_pt
/--
info: 'NullPenrose.Potential.greenExt_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.greenExt_trace
/--
info: 'NullPenrose.Potential.greenExt_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.greenExt_tangent
/--
info: 'NullPenrose.Potential.contDiffAt_greenField_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.contDiffAt_greenField_north
/--
info: 'NullPenrose.Potential.halfTurn_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.halfTurn_R
/--
info: 'NullPenrose.Potential.radialSph_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.radialSph_halfTurn
/--
info: 'NullPenrose.Potential.greenField_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.greenField_halfTurn
/--
info: 'NullPenrose.Potential.contDiffAt_greenField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.contDiffAt_greenField
/--
info: 'NullPenrose.Potential.contDiff_greenExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.contDiff_greenExt
/--
info: 'NullPenrose.Potential.greenOp_inverts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.greenOp_inverts
/--
info: 'NullPenrose.Potential.crossBL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.crossBL_apply
/--
info: 'NullPenrose.Potential.fderiv_cross_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.fderiv_cross_field
/--
info: 'NullPenrose.Potential.nVec_cross_dot_eθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.nVec_cross_dot_eθ
/--
info: 'NullPenrose.Potential.nVec_cross_dot_eφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.nVec_cross_dot_eφ
/--
info: 'NullPenrose.Potential.eθ_cross_dot_eφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.eθ_cross_dot_eφ
/--
info: 'NullPenrose.Potential.eφ_cross_dot_eθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.eφ_cross_dot_eθ
/--
info: 'NullPenrose.Potential.cross_self_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.cross_self_dot
/--
info: 'NullPenrose.Potential.divS_cross_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.divS_cross_field
/--
info: 'NullPenrose.Potential.curlS_cross_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.curlS_cross_field
/--
info: 'NullPenrose.Potential.contDiff_cross_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.contDiff_cross_field
/--
info: 'NullPenrose.Potential.divS_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.divS_add
/--
info: 'NullPenrose.Potential.curlS_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.curlS_add
/--
info: 'NullPenrose.Potential.hodgeOp_inverts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.hodgeOp_inverts
/-! ### `NullPenrose/Potential/Theorem12Unconditional.lean` -/

/--
info: 'NullPenrose.Potential.Unconditional.LK_eq_LY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.LK_eq_LY
/--
info: 'NullPenrose.Potential.Unconditional.contDiffOn_cK_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.contDiffOn_cK_two
/--
info: 'NullPenrose.Potential.Unconditional.T0plus_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.T0plus_eq
/--
info: 'NullPenrose.Potential.Unconditional.integral_critDens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.integral_critDens
/--
info: 'NullPenrose.Potential.Unconditional.momentK_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.momentK_le
/--
info: 'NullPenrose.Potential.Unconditional.trace_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.trace_round
/--
info: 'NullPenrose.Potential.Unconditional.contDiff_capY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.contDiff_capY
/--
info: 'NullPenrose.Potential.Unconditional.capY_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.capY_of_le
/--
info: 'NullPenrose.Potential.Unconditional.capY_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.capY_mem
/--
info: 'NullPenrose.Potential.Unconditional.gapU_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.gapU_pos
/--
info: 'NullPenrose.Potential.Unconditional.gapU_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.gapU_le
/--
info: 'NullPenrose.Potential.Unconditional.kapS_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.kapS_pos
/--
info: 'NullPenrose.Potential.Unconditional.kapS_lt_kapO' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.kapS_lt_kapO
/--
info: 'NullPenrose.Potential.Unconditional.kapO_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.kapO_pos
/--
info: 'NullPenrose.Potential.Unconditional.kapO_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.kapO_lt
/--
info: 'NullPenrose.Potential.Unconditional.ub_le_amax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.ub_le_amax
/--
info: 'NullPenrose.Potential.Unconditional.capY_mem_YD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.capY_mem_YD
/--
info: 'NullPenrose.Potential.Unconditional.contDiff_cCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.contDiff_cCap
/--
info: 'NullPenrose.Potential.Unconditional.contDiff_Samb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.contDiff_Samb
/--
info: 'NullPenrose.Potential.Unconditional.hasDerivAt_Samb_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.hasDerivAt_Samb_line
/--
info: 'NullPenrose.Potential.Unconditional.fderiv_Samb_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.fderiv_Samb_eq
/--
info: 'NullPenrose.Potential.Unconditional.norm_le_one_of_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.norm_le_one_of_dot
/--
info: 'NullPenrose.Potential.Unconditional.exists_skyPt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.exists_skyPt_eq
/--
info: 'NullPenrose.Potential.Unconditional.pt_skyPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.pt_skyPt
/--
info: 'NullPenrose.Potential.Unconditional.utS_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.utS_apply
/--
info: 'NullPenrose.Potential.Unconditional.avg_utS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.avg_utS
/--
info: 'NullPenrose.Potential.Unconditional.ut_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.ut_pos
/--
info: 'NullPenrose.Potential.Unconditional.abs_ut_le_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.abs_ut_le_of
/--
info: 'NullPenrose.Potential.Unconditional.cap_params' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.cap_params
/--
info: 'NullPenrose.Potential.Unconditional.contDiff_PsiE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.contDiff_PsiE
/--
info: 'NullPenrose.Potential.Unconditional.source_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.source_eq
/--
info: 'NullPenrose.Potential.Unconditional.two_Sc_eq_PsiE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.two_Sc_eq_PsiE
/--
info: 'NullPenrose.Potential.Unconditional.fixedPoint_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.fixedPoint_field
/--
info: 'NullPenrose.Potential.Unconditional.le_kapS_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.le_kapS_of_gap
/--
info: 'NullPenrose.Potential.Unconditional.fixedPoint_confinement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.fixedPoint_confinement
/--
info: 'NullPenrose.Potential.Unconditional.smoothSources_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.smoothSources_C2
/--
info: 'NullPenrose.Potential.Unconditional.exists_C2_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.exists_C2_bounds
/--
info: 'NullPenrose.Potential.Unconditional.thm_fit_fixedPoint_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.thm_fit_fixedPoint_unconditional
/--
info: 'NullPenrose.Potential.Unconditional.thm_fit_unconditional_solved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.thm_fit_unconditional_solved
/--
info: 'NullPenrose.Potential.Unconditional.thm_fit_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.thm_fit_unconditional
/--
info: 'NullPenrose.Potential.Unconditional.round_penrose_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.round_penrose_unconditional
/--
info: 'NullPenrose.Potential.Unconditional.round_penrose_unconditional_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.round_penrose_unconditional_rigidity
/--
info: 'NullPenrose.Potential.Unconditional.fderiv_eq_zero_of_const_on_S2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.fderiv_eq_zero_of_const_on_S2
/--
info: 'NullPenrose.Potential.Unconditional.flatW_eq_zero_of_schwarzschild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.flatW_eq_zero_of_schwarzschild
/--
info: 'NullPenrose.Potential.Unconditional.flatE2_eq_of_schwarzschild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.flatE2_eq_of_schwarzschild
/--
info: 'NullPenrose.Potential.Unconditional.round_penrose_unconditional_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.round_penrose_unconditional_iff
/--
info: 'NullPenrose.Potential.Unconditional.contDiff_uBig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.contDiff_uBig
/--
info: 'NullPenrose.Potential.Unconditional.uBig_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.uBig_pos
/--
info: 'NullPenrose.Potential.Unconditional.large_amplitude_unconditional_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.Unconditional.large_amplitude_unconditional_witness
/-! ### `NullPenrose/Potential/UnconditionalFit.lean` -/

/--
info: 'NullPenrose.Potential.fixedPoint_eq_greenOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.fixedPoint_eq_greenOp
/--
info: 'NullPenrose.Potential.avg_two_Sc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.avg_two_Sc
/--
info: 'NullPenrose.Potential.fixedPoint_div_curl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.fixedPoint_div_curl
/--
info: 'NullPenrose.Potential.fixedPoint_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.fixedPoint_regular
/--
info: 'NullPenrose.Potential.regularFixedPoints_of_sources' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.regularFixedPoints_of_sources
/--
info: 'NullPenrose.Potential.ellipticRegularity_greenOp_of_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.ellipticRegularity_greenOp_of_regular
/--
info: 'NullPenrose.Potential.ellipticRegularity_greenOp_of_sources' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.ellipticRegularity_greenOp_of_sources
/--
info: 'NullPenrose.Potential.thm_fit_greenOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.thm_fit_greenOp
/--
info: 'NullPenrose.Potential.thm_fit_greenOp_solved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.thm_fit_greenOp_solved
/--
info: 'NullPenrose.Potential.round_penrose_greenOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.round_penrose_greenOp
/--
info: 'NullPenrose.Potential.round_penrose_greenOp_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Potential.round_penrose_greenOp_rigidity
/-! ### `NullPenrose/RayFamily.lean` -/

/--
info: 'NullPenrose.RayFamily.Q_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.Q_eq
/--
info: 'NullPenrose.RayFamily.D_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.D_eq
/--
info: 'NullPenrose.RayFamily.travel_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.travel_eq
/--
info: 'NullPenrose.RayFamily.lDens_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.lDens_eq
/--
info: 'NullPenrose.RayFamily.lker_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.lker_eq
/--
info: 'NullPenrose.RayFamily.isOpen_YD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.isOpen_YD
/--
info: 'NullPenrose.RayFamily.continuous_qlow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.continuous_qlow
/--
info: 'NullPenrose.RayFamily.qlow_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.qlow_pos
/--
info: 'NullPenrose.RayFamily.QY_ge_qlow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.QY_ge_qlow
/--
info: 'NullPenrose.RayFamily.QY_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.QY_pos
/--
info: 'NullPenrose.RayFamily.DY_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.DY_pos
/--
info: 'NullPenrose.RayFamily.eventually_qlow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.eventually_qlow
/--
info: 'NullPenrose.RayFamily.continuous_Qc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.continuous_Qc
/--
info: 'NullPenrose.RayFamily.Qc_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.Qc_pos
/--
info: 'NullPenrose.RayFamily.Qc_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.Qc_eq
/--
info: 'NullPenrose.RayFamily.continuous_Gc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.continuous_Gc
/--
info: 'NullPenrose.RayFamily.travelY_eq_Gc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.travelY_eq_Gc
/--
info: 'NullPenrose.RayFamily.continuous_lc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.continuous_lc
/--
info: 'NullPenrose.RayFamily.lc_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.lc_eq
/--
info: 'NullPenrose.RayFamily.continuousAt_primitive_clamp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.continuousAt_primitive_clamp
/--
info: 'NullPenrose.RayFamily.continuousAt_travelY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.continuousAt_travelY
/--
info: 'NullPenrose.RayFamily.continuousAt_lkerY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.continuousAt_lkerY
/--
info: 'NullPenrose.RayFamily.continuousAt_QY_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.continuousAt_QY_joint
/--
info: 'NullPenrose.RayFamily.continuousAt_DY_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.continuousAt_DY_joint
/--
info: 'NullPenrose.RayFamily.continuousAt_invDY_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.continuousAt_invDY_joint
/--
info: 'NullPenrose.RayFamily.continuousOn_invDY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.continuousOn_invDY
/--
info: 'NullPenrose.RayFamily.continuousOn_lDensY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.continuousOn_lDensY
/--
info: 'NullPenrose.RayFamily.intervalIntegrable_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.intervalIntegrable_half
/--
info: 'NullPenrose.RayFamily.hasDerivAt_travelY_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.hasDerivAt_travelY_R
/--
info: 'NullPenrose.RayFamily.hasDerivAt_invDY_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.hasDerivAt_invDY_y
/--
info: 'NullPenrose.RayFamily.hasDerivAt_travelY_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.hasDerivAt_travelY_y
/--
info: 'NullPenrose.RayFamily.travelY_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.travelY_self
/--
info: 'NullPenrose.RayFamily.abs_f_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.abs_f_le_one
/--
info: 'NullPenrose.RayFamily.QY_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.QY_le
/--
info: 'NullPenrose.RayFamily.continuousOn_travelY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.continuousOn_travelY
/--
info: 'NullPenrose.RayFamily.strictMonoOn_travelY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.strictMonoOn_travelY
/--
info: 'NullPenrose.RayFamily.tendsto_travelY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.tendsto_travelY
/--
info: 'NullPenrose.RayFamily.image_travelY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.image_travelY
/--
info: 'NullPenrose.RayFamily.travelY_half_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.travelY_half_neg
/--
info: 'NullPenrose.RayFamily.rayY_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.rayY_spec
/--
info: 'NullPenrose.RayFamily.rayY_travelY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.rayY_travelY
/--
info: 'NullPenrose.RayFamily.rayY_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.rayY_zero
/--
info: 'NullPenrose.RayFamily.lt_rayY_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.lt_rayY_iff
/--
info: 'NullPenrose.RayFamily.rayY_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.rayY_lt_iff
/--
info: 'NullPenrose.RayFamily.a_le_rayY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.a_le_rayY
/--
info: 'NullPenrose.RayFamily.a_lt_rayY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.a_lt_rayY
/--
info: 'NullPenrose.RayFamily.continuousAt_rayY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.continuousAt_rayY
/--
info: 'NullPenrose.RayFamily.continuousAt_rayY_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.continuousAt_rayY_s
/--
info: 'NullPenrose.RayFamily.hasDerivAt_rayY_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.hasDerivAt_rayY_s
/--
info: 'NullPenrose.RayFamily.isRay_rayY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.isRay_rayY
/--
info: 'NullPenrose.RayFamily.rayY_zero'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.rayY_zero'
/--
info: 'NullPenrose.RayFamily.travelY_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.travelY_sub
/--
info: 'NullPenrose.RayFamily.implicit_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.implicit_bound
/--
info: 'NullPenrose.RayFamily.hasDerivAt_rayY_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RayFamily.hasDerivAt_rayY_y
/-! ### `NullPenrose/RoundRay.lean` -/

/--
info: 'NullPenrose.RoundRay.sqrt_lt_dc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.sqrt_lt_dc
/--
info: 'NullPenrose.RoundRay.isRay_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.isRay_round
/--
info: 'NullPenrose.RoundRay.rayY_zero_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.rayY_zero_round
/--
info: 'NullPenrose.RoundRay.isRound_roundRay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.isRound_roundRay
/--
info: 'NullPenrose.RoundRay.IsRound.x0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.x0
/--
info: 'NullPenrose.RoundRay.IsRound.x1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.x1
/--
info: 'NullPenrose.RoundRay.IsRound.y0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.y0
/--
info: 'NullPenrose.RoundRay.IsRound.y1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.y1
/--
info: 'NullPenrose.RoundRay.IsRound.y₁0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.y₁0
/--
info: 'NullPenrose.RoundRay.IsRound.y₁1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.y₁1
/--
info: 'NullPenrose.RoundRay.IsRound.Ix1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.Ix1
/--
info: 'NullPenrose.RoundRay.IsRound.Tm00' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.Tm00
/--
info: 'NullPenrose.RoundRay.IsRound.Tm01' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.Tm01
/--
info: 'NullPenrose.RoundRay.IsRound.Tm10' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.Tm10
/--
info: 'NullPenrose.RoundRay.IsRound.Tm11' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.Tm11
/--
info: 'NullPenrose.RoundRay.IsRound.lin_eq_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.lin_eq_moments
/--
info: 'NullPenrose.RoundRay.IsRound.integrableOn_kσ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.integrableOn_kσ
/--
info: 'NullPenrose.RoundRay.IsRound.integrableOn_Kσ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.integrableOn_Kσ
/--
info: 'NullPenrose.RoundRay.IsRound.lin_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.lin_eq
/--
info: 'NullPenrose.RoundRay.integrableOn_of_le_inv_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.integrableOn_of_le_inv_sq
/--
info: 'NullPenrose.RoundRay.continuousOn_Ici_of_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.continuousOn_Ici_of_Icc
/--
info: 'NullPenrose.RoundRay.IsRound.σ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.σ_pos
/--
info: 'NullPenrose.RoundRay.IsRound.Im_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.Im_zero
/--
info: 'NullPenrose.RoundRay.IsRound.hasDerivAt_Im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.hasDerivAt_Im
/--
info: 'NullPenrose.RoundRay.IsRound.continuousOn_Im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.continuousOn_Im
/--
info: 'NullPenrose.RoundRay.IsRound.tendsto_Im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.tendsto_Im
/--
info: 'NullPenrose.RoundRay.IsRound.continuousOn_σinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.continuousOn_σinv
/--
info: 'NullPenrose.RoundRay.IsRound.continuousOn_mR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.continuousOn_mR
/--
info: 'NullPenrose.RoundRay.IsRound.kσ2_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.kσ2_le
/--
info: 'NullPenrose.RoundRay.IsRound.exists_bound_mR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.exists_bound_mR
/--
info: 'NullPenrose.RoundRay.IsRound.xi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.xi_eq
/--
info: 'NullPenrose.RoundRay.IsRound.continuousOn_xi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.continuousOn_xi
/--
info: 'NullPenrose.RoundRay.IsRound.integrableOn_wm2_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.integrableOn_wm2_aux
/--
info: 'NullPenrose.RoundRay.IsRound.integrableOn_wm2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.integrableOn_wm2
/--
info: 'NullPenrose.RoundRay.IsRound.Xi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.Xi_eq
/--
info: 'NullPenrose.RoundRay.Cm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.Cm_nonneg
/--
info: 'NullPenrose.RoundRay.wv_dot_wv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.wv_dot_wv
/--
info: 'NullPenrose.RoundRay.wv_dot_b' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.wv_dot_b
/--
info: 'NullPenrose.RoundRay.dv_dot_dv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.dv_dot_dv
/--
info: 'NullPenrose.RoundRay.IsRound.continuousOn_wv2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.continuousOn_wv2
/--
info: 'NullPenrose.RoundRay.IsRound.continuousOn_wvb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.continuousOn_wvb
/--
info: 'NullPenrose.RoundRay.IsRound.wv2_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.wv2_le
/--
info: 'NullPenrose.RoundRay.IsRound.integrableOn_wv2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.integrableOn_wv2
/--
info: 'NullPenrose.RoundRay.IsRound.integrableOn_mwvb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.integrableOn_mwvb
/--
info: 'NullPenrose.RoundRay.IsRound.integrableOn_dv2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.integrableOn_dv2
/--
info: 'NullPenrose.RoundRay.IsRound.integrableOn_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.integrableOn_k
/--
info: 'NullPenrose.RoundRay.IsRound.Cflat_sub_Cm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.IsRound.Cflat_sub_Cm
/--
info: 'NullPenrose.RoundRay.Kray_sub_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.RoundRay.Kray_sub_k
/-! ### `NullPenrose/Schwarzschild.lean` -/

/--
info: 'NullPenrose.Schwarzschild.dc_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.dc_sq
/--
info: 'NullPenrose.Schwarzschild.Δc_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Δc_eq
/--
info: 'NullPenrose.Schwarzschild.dc_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.dc_pos
/--
info: 'NullPenrose.Schwarzschild.Δc_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Δc_pos
/--
info: 'NullPenrose.Schwarzschild.Δc_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Δc_le_one
/--
info: 'NullPenrose.Schwarzschild.d_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.d_sq_eq
/--
info: 'NullPenrose.Schwarzschild.photon_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.photon_sphere
/--
info: 'NullPenrose.Schwarzschild.photon_sphere_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.photon_sphere_attained
/--
info: 'NullPenrose.Schwarzschild.f_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.f_nonneg
/--
info: 'NullPenrose.Schwarzschild.f_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.f_lt_one
/--
info: 'NullPenrose.Schwarzschild.Q_ge_Δc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Q_ge_Δc
/--
info: 'NullPenrose.Schwarzschild.subcritical_positivity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.subcritical_positivity
/--
info: 'NullPenrose.Schwarzschild.Q_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Q_pos
/--
info: 'NullPenrose.Schwarzschild.Q_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Q_le_one
/--
info: 'NullPenrose.Schwarzschild.D_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.D_pos
/--
info: 'NullPenrose.Schwarzschild.D_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.D_le_one
/--
info: 'NullPenrose.Schwarzschild.sqrt_Δc_le_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.sqrt_Δc_le_D
/--
info: 'NullPenrose.Schwarzschild.D_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.D_sq
/--
info: 'NullPenrose.Schwarzschild.Q_eq_p' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Q_eq_p
/--
info: 'NullPenrose.Schwarzschild.Q_le_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Q_le_quadratic
/--
info: 'NullPenrose.Schwarzschild.hasDerivAt_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.hasDerivAt_Q
/--
info: 'NullPenrose.Schwarzschild.hasDerivAt_D_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.hasDerivAt_D_at
/--
info: 'NullPenrose.Schwarzschild.hasDerivAt_f_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.hasDerivAt_f_at
/--
info: 'NullPenrose.Schwarzschild.hasDerivAt_g_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.hasDerivAt_g_at
/--
info: 'NullPenrose.Schwarzschild.hasDerivAt_g'_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.hasDerivAt_g'_at
/--
info: 'NullPenrose.Schwarzschild.hasDerivAt_k_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.hasDerivAt_k_at
/--
info: 'NullPenrose.Schwarzschild.fpp_eq_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.fpp_eq_at
/--
info: 'NullPenrose.Schwarzschild.hasDerivAt_f'_U_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.hasDerivAt_f'_U_at
/--
info: 'NullPenrose.Schwarzschild.IsRay.R_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.R_pos
/--
info: 'NullPenrose.Schwarzschild.IsRay.D_pos'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.D_pos'
/--
info: 'NullPenrose.Schwarzschild.IsRay.hasDerivAt_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.hasDerivAt_D
/--
info: 'NullPenrose.Schwarzschild.IsRay.hasDerivAt_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.hasDerivAt_f
/--
info: 'NullPenrose.Schwarzschild.IsRay.hasDerivAt_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.hasDerivAt_g
/--
info: 'NullPenrose.Schwarzschild.IsRay.hasDerivAt_g'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.hasDerivAt_g'
/--
info: 'NullPenrose.Schwarzschild.IsRay.hasDerivAt_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.hasDerivAt_k
/--
info: 'NullPenrose.Schwarzschild.IsRay.deriv_g_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.deriv_g_eq
/--
info: 'NullPenrose.Schwarzschild.IsRay.deriv_f_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.deriv_f_eq
/--
info: 'NullPenrose.Schwarzschild.IsRay.deriv2_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.deriv2_g
/--
info: 'NullPenrose.Schwarzschild.IsRay.d_sq_deriv_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.d_sq_deriv_k
/--
info: 'NullPenrose.Schwarzschild.IsRay.hasDerivAt_f'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.hasDerivAt_f'
/--
info: 'NullPenrose.Schwarzschild.IsRay.fpp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.fpp_eq
/--
info: 'NullPenrose.Schwarzschild.IsRay.hasDerivAt_f'_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.hasDerivAt_f'_U
/--
info: 'NullPenrose.Schwarzschild.IsRay.deriv2_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.deriv2_f
/--
info: 'NullPenrose.Schwarzschild.IsRay.strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.strictMono
/--
info: 'NullPenrose.Schwarzschild.hasDerivAt_inv_pow_prim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.hasDerivAt_inv_pow_prim
/--
info: 'NullPenrose.Schwarzschild.tendsto_inv_pow_prim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.tendsto_inv_pow_prim
/--
info: 'NullPenrose.Schwarzschild.integral_Ioi_inv_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.integral_Ioi_inv_pow
/--
info: 'NullPenrose.Schwarzschild.IsRay.subcrit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.IsRay.subcrit
/--
info: 'NullPenrose.Schwarzschild.continuousAt_Q'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.continuousAt_Q'
/--
info: 'NullPenrose.Schwarzschild.continuousAt_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.continuousAt_D
/--
info: 'NullPenrose.Schwarzschild.continuousAt_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.continuousAt_f
/--
info: 'NullPenrose.Schwarzschild.Kker_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Kker_eq
/--
info: 'NullPenrose.Schwarzschild.Subcrit.Δpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.Δpos
/--
info: 'NullPenrose.Schwarzschild.Subcrit.Dpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.Dpos
/--
info: 'NullPenrose.Schwarzschild.Subcrit.continuousOn_invD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.continuousOn_invD
/--
info: 'NullPenrose.Schwarzschild.Subcrit.continuousOn_lDens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.continuousOn_lDens
/--
info: 'NullPenrose.Schwarzschild.Subcrit.invD_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.invD_ge_one
/--
info: 'NullPenrose.Schwarzschild.Subcrit.invD_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.invD_le
/--
info: 'NullPenrose.Schwarzschild.Subcrit.delay_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.delay_bound
/--
info: 'NullPenrose.Schwarzschild.Subcrit.integrableOn_delay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.integrableOn_delay
/--
info: 'NullPenrose.Schwarzschild.Subcrit.intercept_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.intercept_le
/--
info: 'NullPenrose.Schwarzschild.Subcrit.delay_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.delay_le
/--
info: 'NullPenrose.Schwarzschild.Subcrit.delay_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.delay_quadratic
/--
info: 'NullPenrose.Schwarzschild.Subcrit.Q_pos_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.Q_pos_all
/--
info: 'NullPenrose.Schwarzschild.Subcrit.D_pos_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.D_pos_all
/--
info: 'NullPenrose.Schwarzschild.Subcrit.continuousOn_invD'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.continuousOn_invD'
/--
info: 'NullPenrose.Schwarzschild.Subcrit.continuousOn_lDens'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.continuousOn_lDens'
/--
info: 'NullPenrose.Schwarzschild.Subcrit.hasDerivAt_primitive_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.hasDerivAt_primitive_pos
/--
info: 'NullPenrose.Schwarzschild.Subcrit.hasDerivAt_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.hasDerivAt_primitive
/--
info: 'NullPenrose.Schwarzschild.Subcrit.continuousOn_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.continuousOn_primitive
/--
info: 'NullPenrose.Schwarzschild.Subcrit.intervalIntegrable_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.intervalIntegrable_of
/--
info: 'NullPenrose.Schwarzschild.Subcrit.primitive_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.primitive_mono
/--
info: 'NullPenrose.Schwarzschild.Subcrit.hasDerivAt_arsinh_prim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.hasDerivAt_arsinh_prim
/--
info: 'NullPenrose.Schwarzschild.Subcrit.arsinh_ge_log_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.arsinh_ge_log_two_mul
/--
info: 'NullPenrose.Schwarzschild.Subcrit.travel_two_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.travel_two_ge
/--
info: 'NullPenrose.Schwarzschild.Subcrit.travel_two_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.travel_two_log
/--
info: 'NullPenrose.Schwarzschild.Subcrit.delay_ge_travel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.delay_ge_travel
/--
info: 'NullPenrose.Schwarzschild.Subcrit.delay_ratio_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.delay_ratio_log
/--
info: 'NullPenrose.Schwarzschild.Subcrit.lDens_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.lDens_nonneg
/--
info: 'NullPenrose.Schwarzschild.Subcrit.lDens_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.lDens_le
/--
info: 'NullPenrose.Schwarzschild.Subcrit.integrableOn_lDens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.integrableOn_lDens
/--
info: 'NullPenrose.Schwarzschild.Subcrit.Lker_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.Lker_le
/--
info: 'NullPenrose.Schwarzschild.Subcrit.Lker_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.Lker_ge
/--
info: 'NullPenrose.Schwarzschild.Subcrit.Lker_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.Lker_pos
/--
info: 'NullPenrose.Schwarzschild.Subcrit.lker_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.lker_nonneg
/--
info: 'NullPenrose.Schwarzschild.Subcrit.lker_le_Lker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.lker_le_Lker
/--
info: 'NullPenrose.Schwarzschild.Subcrit.lker_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.lker_mono
/--
info: 'NullPenrose.Schwarzschild.Subcrit.D_ge_third' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.D_ge_third
/--
info: 'NullPenrose.Schwarzschild.Subcrit.tail_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.tail_le
/--
info: 'NullPenrose.Schwarzschild.Subcrit.hasDerivAt_cube_prim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.hasDerivAt_cube_prim
/--
info: 'NullPenrose.Schwarzschild.Subcrit.lker_two_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.lker_two_ge
/--
info: 'NullPenrose.Schwarzschild.Subcrit.Lker_ge_crit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.Lker_ge_crit
/--
info: 'NullPenrose.Schwarzschild.Subcrit.Lker_le_two_lker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.Lker_le_two_lker
/--
info: 'NullPenrose.Schwarzschild.Subcrit.travel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.travel_nonneg
/--
info: 'NullPenrose.Schwarzschild.Subcrit.travel_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.travel_mono
/--
info: 'NullPenrose.Schwarzschild.Subcrit.travel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.travel_le
/--
info: 'NullPenrose.Schwarzschild.Subcrit.Kker_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.Kker_nonneg
/--
info: 'NullPenrose.Schwarzschild.Subcrit.momentDens_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.momentDens_nonneg
/--
info: 'NullPenrose.Schwarzschild.Subcrit.momentDens_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.momentDens_le
/--
info: 'NullPenrose.Schwarzschild.Subcrit.continuousOn_momentDens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.continuousOn_momentDens
/--
info: 'NullPenrose.Schwarzschild.Subcrit.integrableOn_momentDens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.integrableOn_momentDens
/--
info: 'NullPenrose.Schwarzschild.Subcrit.momentK_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.momentK_ge
/--
info: 'NullPenrose.Schwarzschild.Subcrit.momentK_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.Subcrit.momentK_unbounded
/--
info: 'NullPenrose.Schwarzschild.comparison_ray_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.comparison_ray_exists
/--
info: 'NullPenrose.Schwarzschild.intercept_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Schwarzschild.intercept_zero
/-! ### `NullPenrose/SharpnessAndBochner.lean` -/

/--
info: 'NullPenrose.SharpnessAndBochner.r6_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.r6_pos
/--
info: 'NullPenrose.SharpnessAndBochner.six_focusing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.six_focusing
/--
info: 'NullPenrose.SharpnessAndBochner.hasDerivAt_phi6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.hasDerivAt_phi6
/--
info: 'NullPenrose.SharpnessAndBochner.hasDerivAt_oneSubSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.hasDerivAt_oneSubSq
/--
info: 'NullPenrose.SharpnessAndBochner.hasDerivAt_r6_x' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.hasDerivAt_r6_x
/--
info: 'NullPenrose.SharpnessAndBochner.hasDerivAt_log_r6_x' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.hasDerivAt_log_r6_x
/--
info: 'NullPenrose.SharpnessAndBochner.Zx6_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.Zx6_eq
/--
info: 'NullPenrose.SharpnessAndBochner.hasDerivAt_divZ6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.hasDerivAt_divZ6
/--
info: 'NullPenrose.SharpnessAndBochner.hasDerivAt_lap6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.hasDerivAt_lap6
/--
info: 'NullPenrose.SharpnessAndBochner.hasDerivAt_divw6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.hasDerivAt_divw6
/--
info: 'NullPenrose.SharpnessAndBochner.hasDerivAt_inv_pow_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.hasDerivAt_inv_pow_shift
/--
info: 'NullPenrose.SharpnessAndBochner.six_momentum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.six_momentum
/--
info: 'NullPenrose.SharpnessAndBochner.r2p6_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.r2p6_eq
/--
info: 'NullPenrose.SharpnessAndBochner.six_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.six_cross
/--
info: 'NullPenrose.SharpnessAndBochner.six_p0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.six_p0
/--
info: 'NullPenrose.SharpnessAndBochner.six_F_third' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.six_F_third
/--
info: 'NullPenrose.SharpnessAndBochner.six_F_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.six_F_tau
/--
info: 'NullPenrose.SharpnessAndBochner.six_rZsq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.six_rZsq
/--
info: 'NullPenrose.SharpnessAndBochner.dens6_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.dens6_eq
/--
info: 'NullPenrose.SharpnessAndBochner.tau_one_third_realization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.tau_one_third_realization
/--
info: 'NullPenrose.SharpnessAndBochner.plus_diag_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.plus_diag_mul
/--
info: 'NullPenrose.SharpnessAndBochner.TcofM_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.TcofM_re
/--
info: 'NullPenrose.SharpnessAndBochner.TcofM_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.TcofM_diag
/--
info: 'NullPenrose.SharpnessAndBochner.kernel_moment_of_crit2_M2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.kernel_moment_of_crit2_M2
/--
info: 'NullPenrose.SharpnessAndBochner.fderiv_at_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.fderiv_at_max
/--
info: 'NullPenrose.SharpnessAndBochner.boch_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.boch_fixed_point
/--
info: 'NullPenrose.SharpnessAndBochner.hasDerivAt_parallel_e₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.hasDerivAt_parallel_e₁
/--
info: 'NullPenrose.SharpnessAndBochner.hasDerivAt_parallel_e₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.hasDerivAt_parallel_e₂
/--
info: 'NullPenrose.SharpnessAndBochner.hasDerivAt_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.hasDerivAt_rot
/--
info: 'NullPenrose.SharpnessAndBochner.exists_bochnerMax_of_fixed_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.exists_bochnerMax_of_fixed_point
/--
info: 'NullPenrose.SharpnessAndBochner.exists_fitData_of_fixed_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.exists_fitData_of_fixed_point
/--
info: 'NullPenrose.SharpnessAndBochner.fixed_point_apriori' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.fixed_point_apriori
/--
info: 'NullPenrose.SharpnessAndBochner.odd_moment_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.odd_moment_zero
/--
info: 'NullPenrose.SharpnessAndBochner.Lδ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.Lδ_pos
/--
info: 'NullPenrose.SharpnessAndBochner.sq_lt_self'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.sq_lt_self'
/--
info: 'NullPenrose.SharpnessAndBochner.capk_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.capk_in
/--
info: 'NullPenrose.SharpnessAndBochner.capk_ann' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.capk_ann
/--
info: 'NullPenrose.SharpnessAndBochner.capk_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.capk_out
/--
info: 'NullPenrose.SharpnessAndBochner.log_ratio_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.log_ratio_mem
/--
info: 'NullPenrose.SharpnessAndBochner.ii_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.ii_congr
/--
info: 'NullPenrose.SharpnessAndBochner.capK_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.capK_split
/--
info: 'NullPenrose.SharpnessAndBochner.capK_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.capK_zero
/--
info: 'NullPenrose.SharpnessAndBochner.capK_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.capK_bounds
/--
info: 'NullPenrose.SharpnessAndBochner.capE_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.capE_bounds
/--
info: 'NullPenrose.SharpnessAndBochner.capG_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.capG_mean
/--
info: 'NullPenrose.SharpnessAndBochner.capC_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.capC_eq
/--
info: 'NullPenrose.SharpnessAndBochner.hasDerivAt_capk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.hasDerivAt_capk
/--
info: 'NullPenrose.SharpnessAndBochner.energy_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.energy_term
/--
info: 'NullPenrose.SharpnessAndBochner.Mom_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.Mom_eq_integral
/--
info: 'NullPenrose.SharpnessAndBochner.continuous_Mom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.continuous_Mom
/--
info: 'NullPenrose.SharpnessAndBochner.Mom_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.Mom_self
/--
info: 'NullPenrose.SharpnessAndBochner.Mom_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.Mom_bound
/--
info: 'NullPenrose.SharpnessAndBochner.capU_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.capU_le
/--
info: 'NullPenrose.SharpnessAndBochner.capU_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.capU_pos
/--
info: 'NullPenrose.SharpnessAndBochner.capC_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.capC_nonneg
/--
info: 'NullPenrose.SharpnessAndBochner.chMean_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.chMean_bound
/--
info: 'NullPenrose.SharpnessAndBochner.continuous_chMean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.continuous_chMean
/--
info: 'NullPenrose.SharpnessAndBochner.chMean_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.chMean_self
/--
info: 'NullPenrose.SharpnessAndBochner.prop_chresolution_construction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SharpnessAndBochner.prop_chresolution_construction
/-! ### `NullPenrose/ShearedComplete/DiagRay.lean` -/

/--
info: 'NullPenrose.ShearedComplete.Diag.hasDerivAt_hm_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.hasDerivAt_hm_four
/--
info: 'NullPenrose.ShearedComplete.Diag.continuous_pp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.continuous_pp
/--
info: 'NullPenrose.ShearedComplete.Diag.continuous_ph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.continuous_ph
/--
info: 'NullPenrose.ShearedComplete.Diag.continuous_ph₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.continuous_ph₁
/--
info: 'NullPenrose.ShearedComplete.Diag.continuous_P2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.continuous_P2
/--
info: 'NullPenrose.ShearedComplete.Diag.hasDerivAt_ph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.hasDerivAt_ph
/--
info: 'NullPenrose.ShearedComplete.Diag.hasDerivAt_ph₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.hasDerivAt_ph₁
/--
info: 'NullPenrose.ShearedComplete.Diag.hasDerivAt_P2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.hasDerivAt_P2
/--
info: 'NullPenrose.ShearedComplete.Diag.pp_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.pp_nonneg
/--
info: 'NullPenrose.ShearedComplete.Diag.pp_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.pp_le_one
/--
info: 'NullPenrose.ShearedComplete.Diag.pp_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.pp_tail
/--
info: 'NullPenrose.ShearedComplete.Diag.ph_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.ph_tail
/--
info: 'NullPenrose.ShearedComplete.Diag.ph₁_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.ph₁_tail
/--
info: 'NullPenrose.ShearedComplete.Diag.P2_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.P2_tail
/--
info: 'NullPenrose.ShearedComplete.Diag.ph_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.ph_zero
/--
info: 'NullPenrose.ShearedComplete.Diag.ph_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.ph_ge
/--
info: 'NullPenrose.ShearedComplete.Diag.ph_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.ph_pos
/--
info: 'NullPenrose.ShearedComplete.Diag.ph_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.ph_le
/--
info: 'NullPenrose.ShearedComplete.Diag.ph₁_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.ph₁_ge
/--
info: 'NullPenrose.ShearedComplete.Diag.ph₁_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.ph₁_le
/--
info: 'NullPenrose.ShearedComplete.Diag.P2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.P2_nonneg
/--
info: 'NullPenrose.ShearedComplete.Diag.P2_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.P2_le
/--
info: 'NullPenrose.ShearedComplete.Diag.isDiag_sRay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.isDiag_sRay
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.σ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.σ_pos
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.φ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.φ_pos
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.φ_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.φ_ge
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.x0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.x0
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.x1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.x1
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.y0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.y0
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.y1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.y1
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.y₁0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.y₁0
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.y₁1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.y₁1
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.Ix1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.Ix1
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.ρ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.ρ_eq
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.r_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.r_sq
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.r_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.r_pos
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.Tm00' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.Tm00
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.Tm01' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.Tm01
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.Tm10' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.Tm10
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.Tm11' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.Tm11
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.lin_eq_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.lin_eq_moments
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_kφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_kφ
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_Kσ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_Kσ
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.k_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.k_nonneg
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_kσ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_kσ
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_k
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_kp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_kp
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.Tm00_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.Tm00_eq
/--
info: 'NullPenrose.ShearedComplete.Diag.ζr_sRay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.ζr_sRay
/--
info: 'NullPenrose.ShearedComplete.Diag.kσ2_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.kσ2_le
/--
info: 'NullPenrose.ShearedComplete.Diag.hasDerivAt_ph₁_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.hasDerivAt_ph₁_tail
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.hasDerivAt_Im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.hasDerivAt_Im
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.xi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.xi_eq
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.j_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.j_in
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.j_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.j_tail
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.jV_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.jV_tail
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.jV_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.jV_nonneg
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.continuousOn_mS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.continuousOn_mS
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.continuousOn_xi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.continuousOn_xi
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.continuousOn_jV_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.continuousOn_jV_in
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.continuousOn_Qr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.continuousOn_Qr
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.hasDerivAt_Qr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.hasDerivAt_Qr
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.hasDerivAt_Qr_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.hasDerivAt_Qr_in
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.hasDerivAt_Qr_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.hasDerivAt_Qr_tail
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.Qr_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.Qr_zero
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.Qr_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.Qr_tail
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.tendsto_Qr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.tendsto_Qr
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.exists_bound_Im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.exists_bound_Im
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.exists_bound_mS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.exists_bound_mS
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_mS2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_mS2
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_jV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_jV
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_rho
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.Xi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.Xi_eq
/--
info: 'NullPenrose.ShearedComplete.Diag.wn_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.wn_eq
/--
info: 'NullPenrose.ShearedComplete.Diag.continuous_wn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.continuous_wn
/--
info: 'NullPenrose.ShearedComplete.Diag.continuousOn_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.continuousOn_dot
/--
info: 'NullPenrose.ShearedComplete.Diag.dot_add3_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.dot_add3_le
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.rφ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.rφ_pos
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.rφ_sq_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.rφ_sq_ge
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.continuousOn_wv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.continuousOn_wv
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.coeff_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.coeff_bounds
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.wv_dot_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.wv_dot_le
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_wv2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_wv2
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.exists_bound_ψ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.exists_bound_ψ
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_mSψ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_mSψ
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_kL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.integrableOn_kL
/--
info: 'NullPenrose.ShearedComplete.Diag.IsDiag.exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.Diag.IsDiag.exchange
/-! ### `NullPenrose/ShearedComplete/ExplicitSheared.lean` -/

/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.isDiag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.isDiag
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hb1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hb1
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hbb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hbb
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.cont_un' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.cont_un
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hYD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.hYD
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.divZS_Zs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.divZS_Zs
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.skyFieldFamily_Zs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.skyFieldFamily_Zs
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.divZS_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.divZS_bound
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.leibniz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.leibniz
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.lin_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.lin_eq
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.exchange
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.wst_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.wst_dot
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.rho' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.rho
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.iX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.iX
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.iR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.iR
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.iC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.iC
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.w_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.w_eq
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.continuous_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.continuous_flat
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.flat_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.flat_bound
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.energy_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.energy_ge
/--
info: 'NullPenrose.ShearedComplete.ExplicitShearedSkyCone.aC_lt_Estar2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ExplicitShearedSkyCone.aC_lt_Estar2
/-! ### `NullPenrose/ShearedComplete/Rigidity.lean` -/

/--
info: 'NullPenrose.ShearedComplete.eq_zero_of_plus_minus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.eq_zero_of_plus_minus
/--
info: 'NullPenrose.Squares.SquaresHyp.rigidity_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.SquaresHyp.rigidity_full
/--
info: 'NullPenrose.ShearedComplete.isOpen_skyInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.isOpen_skyInt
/--
info: 'NullPenrose.ShearedComplete.skyInt_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.skyInt_subset
/--
info: 'NullPenrose.ShearedComplete.closure_skyInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.closure_skyInt
/--
info: 'NullPenrose.ShearedComplete.eqOn_skyDomain_of_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.eqOn_skyDomain_of_ae
/--
info: 'NullPenrose.ShearedComplete.exists_skyDomain_nVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.exists_skyDomain_nVec
/--
info: 'NullPenrose.ShearedComplete.fderiv_eq_zero_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.fderiv_eq_zero_of_sphere
/--
info: 'NullPenrose.ShearedComplete.fderiv_frame_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.fderiv_frame_zero
/--
info: 'NullPenrose.ShearedComplete.minus_Φ_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.minus_Φ_re
/--
info: 'NullPenrose.ShearedComplete.dir_QzMu_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.dir_QzMu_round
/--
info: 'NullPenrose.ShearedComplete.round_d_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.round_d_eq_zero
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.QzMu_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.QzMu_nonneg
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.MatSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.MatSq_nonneg
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.wv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.wv_eq
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.rigidity_schwarzschild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.rigidity_schwarzschild
/-! ### `NullPenrose/ShearedComplete/Sharpness.lean` -/

/--
info: 'NullPenrose.ShearedComplete.r7_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.r7_eq
/--
info: 'NullPenrose.ShearedComplete.r6_ne_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.r6_ne_of
/--
info: 'NullPenrose.ShearedComplete.seven_focusing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.seven_focusing
/--
info: 'NullPenrose.ShearedComplete.hasDerivAt_div_const'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.hasDerivAt_div_const'
/--
info: 'NullPenrose.ShearedComplete.seven_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.seven_div
/--
info: 'NullPenrose.ShearedComplete.seven_momentum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.seven_momentum
/--
info: 'NullPenrose.ShearedComplete.r2p7_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.r2p7_eq
/--
info: 'NullPenrose.ShearedComplete.seven_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.seven_cross
/--
info: 'NullPenrose.ShearedComplete.seven_p0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.seven_p0
/--
info: 'NullPenrose.ShearedComplete.dens7_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.dens7_eq
/--
info: 'NullPenrose.ShearedComplete.sixth_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.sixth_avg
/--
info: 'NullPenrose.ShearedComplete.aCirc_cube_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.aCirc_cube_le
/--
info: 'NullPenrose.ShearedComplete.aCirc7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.aCirc7
/--
info: 'NullPenrose.ShearedComplete.intervalIntegrable_dens6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.intervalIntegrable_dens6
/--
info: 'NullPenrose.ShearedComplete.avg_dens7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.avg_dens7
/--
info: 'NullPenrose.ShearedComplete.tau_one_third_sharp_pos_nu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.tau_one_third_sharp_pos_nu
/--
info: 'NullPenrose.ShearedComplete.dot3'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.dot3'
/--
info: 'NullPenrose.ShearedComplete.dot_self_nonneg3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.dot_self_nonneg3
/--
info: 'NullPenrose.ShearedComplete.dot_le_vlen_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.dot_le_vlen_mul
/--
info: 'NullPenrose.ShearedComplete.vlen_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.vlen_add_le
/--
info: 'NullPenrose.ShearedComplete.energy_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.energy_shift
/--
info: 'NullPenrose.ShearedComplete.dipole_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.dipole_shift
/--
info: 'NullPenrose.ShearedComplete.vlen_avg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.vlen_avg_le
/--
info: 'NullPenrose.ShearedComplete.dipole_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.dipole_shift_le
/--
info: 'NullPenrose.ShearedComplete.energy_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.energy_mono
/--
info: 'NullPenrose.ShearedComplete.energy_minus_dipole_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.energy_minus_dipole_mono
/--
info: 'NullPenrose.ShearedComplete.mass_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.mass_mono
/-! ### `NullPenrose/ShearedComplete/ShearedWitness.lean` -/

/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.hε' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.hε
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.y_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.y_nonneg
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.y_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.y_le
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.y_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.y_lt
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.isRay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.isRay
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.integrableOn_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.integrableOn_compact
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.integral_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.integral_compact
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.pp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.pp_eq
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.integral_pp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.integral_pp
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.Ap_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.Ap_ge
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.Ap_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.Ap_pos
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.hYD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.hYD
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.hb1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.hb1
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.continuous_Ap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.continuous_Ap
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.L_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.L_ge
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.L_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.L_pos
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.iL_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.iL_pos
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.iL_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.iL_le
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.continuous_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.continuous_L
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.continuous_iL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.continuous_iL
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.int_iL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.int_iL
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.int_yiL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.int_yiL
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.integral_pos_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.integral_pos_of
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.pi2_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.pi2_mem
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.y_pi2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.y_pi2
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.int_iL_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.int_iL_pos
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.int_yiL_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.int_yiL_pos
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.ζW_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.ζW_neg
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.ζW_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.ζW_ge
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.ζW_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.ζW_fit
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.Yb_YD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.Yb_YD
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.LY_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.LY_pos
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.contDiff_uW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.contDiff_uW
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.uW_nVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.uW_nVec
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.uW_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.uW_ge
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.uW_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.uW_pos
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.κW_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.κW_nonneg
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.continuous_κW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.continuous_κW
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.κW_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.κW_u
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.Hadapt11' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.Hadapt11
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.continuous_Λ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.continuous_Λ
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.fit_mean_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.fit_mean_W
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.fit_plus_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.fit_plus_W
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witness_b_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witness_b_ne
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witness_ζ_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witness_ζ_ne
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witness_Cv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witness_Cv
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witness_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witness_u
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witness_b' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witness_b
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witness_κ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witness_κ
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witness_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witness_shear
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.gradS_dot_n' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.gradS_dot_n
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witness_w_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witness_w_tangent
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.uW_const_φ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.uW_const_φ
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.fderiv_uW_eφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.fderiv_uW_eφ
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.eφ_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.eφ_two
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.witness_w_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.witness_w_ne
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.exists_explicit_sheared_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.exists_explicit_sheared_cone
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.exists_sheared_nonzero_impact_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.exists_sheared_nonzero_impact_cone
/--
info: 'NullPenrose.ShearedComplete.ShearedWitness.exists_round_tangent_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ShearedWitness.exists_round_tangent_current
/-! ### `NullPenrose/ShearedComplete/ZeroImpactWitness.lean` -/

/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.hm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.hm_nonneg
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.hm_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.hm_le_one
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.one_sub_hm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.one_sub_hm_le
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.hm_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.hm_of_ge
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.hm_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.hm_of_le
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.continuous_hm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.continuous_hm
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.continuous_zα' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.continuous_zα
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.continuous_zα₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.continuous_zα₁
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.continuous_zβ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.continuous_zβ
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.continuous_zρ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.continuous_zρ
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.zα_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.zα_tail
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.zβ_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.zβ_tail
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.hasDerivAt_hm_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.hasDerivAt_hm_sq
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.hasDerivAt_hm_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.hasDerivAt_hm_cube
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.hasDerivAt_zα' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.hasDerivAt_zα
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.hasDerivAt_zα₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.hasDerivAt_zα₁
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.hasDerivAt_zβ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.hasDerivAt_zβ
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.zc_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.zc_nonneg
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.zc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.zc_le
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.zα_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.zα_ge
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.zα_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.zα_pos
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.zρ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.zρ_pos
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.zα₁_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.zα₁_ge
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.zj_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.zj_eq
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.zj_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.zj_nonneg
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.zRay_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.zRay_u
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.zRay_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.zRay_T
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.zRay_ρ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.zRay_ρ
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.zρ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.zρ_zero
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.zRay_Tα' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.zRay_Tα
/--
info: 'NullPenrose.ShearedComplete.ZeroImpact.zRay_μ₁_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.ZeroImpact.zRay_μ₁_ne
/--
info: 'NullPenrose.ShearedComplete.zw_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.zw_norm_sq
/--
info: 'NullPenrose.ShearedComplete.integral_zw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.integral_zw
/--
info: 'NullPenrose.ShearedComplete.integral_zu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.integral_zu
/--
info: 'NullPenrose.ShearedComplete.zCone_ri_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.zCone_ri_sq_le
/--
info: 'NullPenrose.ShearedComplete.zCone_aC_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.zCone_aC_lt
/--
info: 'NullPenrose.ShearedComplete.zCone_Estar2_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.zCone_Estar2_ge
/--
info: 'NullPenrose.ShearedComplete.exists_shearCone_nonconstant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedComplete.exists_shearCone_nonconstant
/-! ### `NullPenrose/ShearedNonzeroImpactComplete.lean` -/

/--
info: 'NullPenrose.ShearedNonzeroImpactComplete.sheared_nonzero_impact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedNonzeroImpactComplete.sheared_nonzero_impact
/--
info: 'NullPenrose.ShearedNonzeroImpactComplete.explicit_sheared_nonzero_impact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedNonzeroImpactComplete.explicit_sheared_nonzero_impact
/--
info: 'NullPenrose.ShearedNonzeroImpactComplete.round_tangent_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedNonzeroImpactComplete.round_tangent_current
/--
info: 'NullPenrose.ShearedNonzeroImpactComplete.schwarzschild_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedNonzeroImpactComplete.schwarzschild_rigidity
/--
info: 'NullPenrose.ShearedNonzeroImpactComplete.nonconstant_zero_impact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedNonzeroImpactComplete.nonconstant_zero_impact
/--
info: 'NullPenrose.ShearedNonzeroImpactComplete.tau_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedNonzeroImpactComplete.tau_sharp
/-! ### `NullPenrose/ShearedSkyTransport.lean` -/

/--
info: 'NullPenrose.ShearedSkyTransport.paired_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.paired_transport
/--
info: 'NullPenrose.ShearedSkyTransport.integral_divZS_skyProb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.integral_divZS_skyProb
/--
info: 'NullPenrose.ShearedSkyTransport.sky_pairing_zero_sheared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.sky_pairing_zero_sheared
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.Cm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.Cm_nonneg
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.integrableOn_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.integrableOn_flat
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.pairing
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.sky
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.int_Cflat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.int_Cflat
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.pairing_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.pairing_ae
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.int_Cmix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.int_Cmix
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.transport
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hplus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hplus
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.hdet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.hdet
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.int_ri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.int_ri
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.int_p0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.int_p0
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.energy_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.energy_ge
/--
info: 'NullPenrose.ShearedSkyTransport.ShearedSkyCone.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.ShearedSkyCone.rigidity
/--
info: 'NullPenrose.ShearedSkyTransport.RoundCone.hYD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.RoundCone.hYD
/--
info: 'NullPenrose.ShearedSkyTransport.RoundCone.divZS_Zs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.RoundCone.divZS_Zs
/--
info: 'NullPenrose.ShearedSkyTransport.RoundCone.skyFieldFamily_Zs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.RoundCone.skyFieldFamily_Zs
/--
info: 'NullPenrose.ShearedSkyTransport.RoundCone.divZS_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.RoundCone.divZS_bound
/--
info: 'NullPenrose.ShearedSkyTransport.RoundCone.flat_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.RoundCone.flat_bound
/--
info: 'NullPenrose.ShearedSkyTransport.RoundCone.hbb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.RoundCone.hbb
/--
info: 'NullPenrose.ShearedSkyTransport.RoundCone.exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.RoundCone.exchange
/--
info: 'NullPenrose.ShearedSkyTransport.exists_sheared_cone_b_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.exists_sheared_cone_b_ne_zero
/--
info: 'NullPenrose.ShearedSkyTransport.shearRay_Xi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.shearRay_Xi
/--
info: 'NullPenrose.ShearedSkyTransport.shearRay_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.shearRay_lin
/--
info: 'NullPenrose.ShearedSkyTransport.shearRay_β' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.shearRay_β
/--
info: 'NullPenrose.ShearedSkyTransport.Hframe_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.Hframe_zero
/--
info: 'NullPenrose.ShearedSkyTransport.Hadapt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.Hadapt_zero
/--
info: 'NullPenrose.ShearedSkyTransport.divZS_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.divZS_zero
/--
info: 'NullPenrose.ShearedSkyTransport.skyFieldFamily_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.skyFieldFamily_zero
/--
info: 'NullPenrose.ShearedSkyTransport.exists_sheared_cone_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.exists_sheared_cone_shear
/--
info: 'NullPenrose.ShearedSkyTransport.exists_sheared_cones' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ShearedSkyTransport.exists_sheared_cones
/-! ### `NullPenrose/SkyDivergence.lean` -/

/--
info: 'NullPenrose.SkyDivergence.sqrt_one_sub_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.sqrt_one_sub_pos
/--
info: 'NullPenrose.SkyDivergence.hasDerivAt_hq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.hasDerivAt_hq
/--
info: 'NullPenrose.SkyDivergence.continuousAt_hq'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.continuousAt_hq'
/--
info: 'NullPenrose.SkyDivergence.q_mul_hq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.q_mul_hq
/--
info: 'NullPenrose.SkyDivergence.hq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.hq_add
/--
info: 'NullPenrose.SkyDivergence.hq_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.hq_bounds
/--
info: 'NullPenrose.SkyDivergence.dc_sq_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.dc_sq_pos
/--
info: 'NullPenrose.SkyDivergence.q_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.q_le
/--
info: 'NullPenrose.SkyDivergence.qmax_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.qmax_lt
/--
info: 'NullPenrose.SkyDivergence.f_le_one'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.f_le_one'
/--
info: 'NullPenrose.SkyDivergence.chiF_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.chiF_bound
/--
info: 'NullPenrose.SkyDivergence.chiF'_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.chiF'_bound
/--
info: 'NullPenrose.SkyDivergence.measurable_chiF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.measurable_chiF
/--
info: 'NullPenrose.SkyDivergence.measurable_chiF'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.measurable_chiF'
/--
info: 'NullPenrose.SkyDivergence.integrable_chiF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.integrable_chiF
/--
info: 'NullPenrose.SkyDivergence.integrable_chiF'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.integrable_chiF'
/--
info: 'NullPenrose.SkyDivergence.hasDerivAt_chiF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.hasDerivAt_chiF
/--
info: 'NullPenrose.SkyDivergence.hasDerivAt_chiK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.hasDerivAt_chiK
/--
info: 'NullPenrose.SkyDivergence.continuousOn_chiK'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.continuousOn_chiK'
/--
info: 'NullPenrose.SkyDivergence.D_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.D_sqrt
/--
info: 'NullPenrose.SkyDivergence.chiK_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.chiK_mul
/--
info: 'NullPenrose.SkyDivergence.chiK_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.chiK_add
/--
info: 'NullPenrose.SkyDivergence.intercept_eq_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.intercept_eq_chi
/--
info: 'NullPenrose.SkyDivergence.continuousOn_chiK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.continuousOn_chiK
/--
info: 'NullPenrose.SkyDivergence.continuous_intercept_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.continuous_intercept_sky
/--
info: 'NullPenrose.SkyDivergence.div_eq_bochner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.div_eq_bochner
/--
info: 'NullPenrose.SkyDivergence.continuous_div_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.continuous_div_sky
/--
info: 'NullPenrose.SkyDivergence.sky_divergence_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyDivergence.sky_divergence_zero
/-! ### `NullPenrose/SkyTransport.lean` -/

/--
info: 'NullPenrose.SkyTransport.rayY_gt_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.rayY_gt_half
/--
info: 'NullPenrose.SkyTransport.hasDerivAt_kap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.hasDerivAt_kap
/--
info: 'NullPenrose.SkyTransport.continuousAt_kap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.continuousAt_kap
/--
info: 'NullPenrose.SkyTransport.continuousAt_kap'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.continuousAt_kap'
/--
info: 'NullPenrose.SkyTransport.continuousOn_kapC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.continuousOn_kapC
/--
info: 'NullPenrose.SkyTransport.continuousOn_kap'C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.continuousOn_kap'C
/--
info: 'NullPenrose.SkyTransport.YD_of_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.YD_of_sub
/--
info: 'NullPenrose.SkyTransport.Δc_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.Δc_anti
/--
info: 'NullPenrose.SkyTransport.rayY_ge_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.rayY_ge_lin
/--
info: 'NullPenrose.SkyTransport.ΔY_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.ΔY_pos
/--
info: 'NullPenrose.SkyTransport.kap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.kap_nonneg
/--
info: 'NullPenrose.SkyTransport.kap_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.kap_le
/--
info: 'NullPenrose.SkyTransport.kap'_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.kap'_bounds
/--
info: 'NullPenrose.SkyTransport.integral_divD_skyProb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.integral_divD_skyProb
/--
info: 'NullPenrose.SkyTransport.differentiableAt_dot_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.differentiableAt_dot_self
/--
info: 'NullPenrose.SkyTransport.differentiableAt_Zs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.differentiableAt_Zs
/--
info: 'NullPenrose.SkyTransport.hasDerivAt_Zs_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.hasDerivAt_Zs_line
/--
info: 'NullPenrose.SkyTransport.fderiv_Zs_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.fderiv_Zs_apply
/--
info: 'NullPenrose.SkyTransport.divD_Zs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.divD_Zs
/--
info: 'NullPenrose.SkyTransport.continuous_sqS1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.continuous_sqS1
/--
info: 'NullPenrose.SkyTransport.continuous_kap_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.continuous_kap_sky
/--
info: 'NullPenrose.SkyTransport.continuous_kap'_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.continuous_kap'_sky
/--
info: 'NullPenrose.SkyTransport.continuous_fderivU_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.continuous_fderivU_frame
/--
info: 'NullPenrose.SkyTransport.continuous_fderivZs_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.continuous_fderivZs_frame
