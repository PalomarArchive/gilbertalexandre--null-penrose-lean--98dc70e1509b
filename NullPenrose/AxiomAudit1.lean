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
# Complete axiom audit (NullPenrose, shard 1)

Every exported `theorem` and `lemma` in this library is checked with `#guard_msgs in #print axioms`
to ensure it depends only on a subset of Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero custom axioms).
-/

public section

/-! ### `NullPenrose/AdaptedFrame.lean` -/

/--
info: 'NullPenrose.AdaptedFrame.plus_conj_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.AdaptedFrame.plus_conj_rot
/--
info: 'NullPenrose.AdaptedFrame.det_conj_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.AdaptedFrame.det_conj_rot
/--
info: 'NullPenrose.AdaptedFrame.plus_Hadapt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.AdaptedFrame.plus_Hadapt
/--
info: 'NullPenrose.AdaptedFrame.det_Hframe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.AdaptedFrame.det_Hframe
/--
info: 'NullPenrose.AdaptedFrame.det_Hadapt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.AdaptedFrame.det_Hadapt
/--
info: 'NullPenrose.AdaptedFrame.Hadapt_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.AdaptedFrame.Hadapt_apply
/--
info: 'NullPenrose.AdaptedFrame.normSq_bC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.AdaptedFrame.normSq_bC
/--
info: 'NullPenrose.AdaptedFrame.norm_bC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.AdaptedFrame.norm_bC
/--
info: 'NullPenrose.AdaptedFrame.b_eq_adapted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.AdaptedFrame.b_eq_adapted
/--
info: 'NullPenrose.AdaptedFrame.sqS_mul_Hadapt00' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.AdaptedFrame.sqS_mul_Hadapt00
/-! ### `NullPenrose/BochnerFit.lean` -/

/--
info: 'NullPenrose.BochnerFit.bochner_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.bochner_max
/--
info: 'NullPenrose.BochnerFit.bochner_d_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.bochner_d_le
/--
info: 'NullPenrose.BochnerFit.bochner_FC_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.bochner_FC_le
/--
info: 'NullPenrose.BochnerFit.Δmin_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.Δmin_pos
/--
info: 'NullPenrose.BochnerFit.good_Δ_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.good_Δ_of
/--
info: 'NullPenrose.BochnerFit.good_invL_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.good_invL_of
/--
info: 'NullPenrose.BochnerFit.delay_mean_of_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.delay_mean_of_fit
/--
info: 'NullPenrose.BochnerFit.half_sky_of_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.half_sky_of_fit
/--
info: 'NullPenrose.BochnerFit.pstar_ge_of_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.pstar_ge_of_fit
/--
info: 'NullPenrose.BochnerFit.FitData.ha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.ha
/--
info: 'NullPenrose.BochnerFit.FitData.ubar_le_a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.ubar_le_a
/--
info: 'NullPenrose.BochnerFit.FitData.delay_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.delay_mean
/--
info: 'NullPenrose.BochnerFit.FitData.half_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.half_sky
/--
info: 'NullPenrose.BochnerFit.FitData.good_Δ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.good_Δ
/--
info: 'NullPenrose.BochnerFit.FitData.good_invL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.good_invL
/--
info: 'NullPenrose.BochnerFit.FitData.Pstar_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.Pstar_ge
/--
info: 'NullPenrose.BochnerFit.FitData.zeta_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.zeta_le
/--
info: 'NullPenrose.BochnerFit.FitData.a_le_amax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.a_le_amax
/--
info: 'NullPenrose.BochnerFit.FitData.Δ_max_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.Δ_max_ge
/--
info: 'NullPenrose.BochnerFit.FitData.bochner_apriori_confinement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.FitData.bochner_apriori_confinement
/--
info: 'NullPenrose.BochnerFit.Lker_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.Lker_zero
/--
info: 'NullPenrose.BochnerFit.round_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.round_moment
/--
info: 'NullPenrose.BochnerFit.round_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BochnerFit.round_seed
/-! ### `NullPenrose/BondiAdS.lean` -/

/--
info: 'NullPenrose.BondiAdS.exists_seq_cube_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.exists_seq_cube_tendsto_zero
/--
info: 'NullPenrose.BondiAdS.hardy_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.hardy_tail
/--
info: 'NullPenrose.BondiAdS.majorant_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.majorant_bound
/--
info: 'NullPenrose.BondiAdS.lum3_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.lum3_bound
/--
info: 'NullPenrose.BondiAdS.uniformization_error_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.uniformization_error_tendsto
/--
info: 'NullPenrose.BondiAdS.lum_radial_RN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.lum_radial_RN
/--
info: 'NullPenrose.BondiAdS.limit_passage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.limit_passage
/--
info: 'NullPenrose.BondiAdS.BondiEnd.charged_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.BondiEnd.charged_bound
/--
info: 'NullPenrose.BondiAdS.exists_bondiEnd_radialRN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.exists_bondiEnd_radialRN
/--
info: 'NullPenrose.BondiAdS.AdSEnd.charged_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.AdSEnd.charged_bound
/--
info: 'NullPenrose.BondiAdS.exists_adSEnd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.exists_adSEnd
/--
info: 'NullPenrose.BondiAdS.row1_jacobi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.row1_jacobi
/--
info: 'NullPenrose.BondiAdS.row2_jacobi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.row2_jacobi
/--
info: 'NullPenrose.BondiAdS.rn_row2_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.rn_row2_coefficient
/--
info: 'NullPenrose.BondiAdS.rn_g_jacobi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.rn_g_jacobi
/--
info: 'NullPenrose.BondiAdS.rows_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.BondiAdS.rows_witness
/-! ### `NullPenrose/Characteristic/BalanceAndSheared.lean` -/

/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.integrableOn_divZS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.integrableOn_divZS
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.general_sheared_nonzero_impact_penrose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.general_sheared_nonzero_impact_penrose
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.general_sheared_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.general_sheared_rigidity
/--
info: 'NullPenrose.Characteristic.GeneralShearedSkyCone.general_sheared_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.GeneralShearedSkyCone.general_sheared_strict
/--
info: 'NullPenrose.Characteristic.diag_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.diag_rows
/--
info: 'NullPenrose.Characteristic.diag_Ix1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.diag_Ix1
/--
info: 'NullPenrose.Characteristic.diag_wstSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.diag_wstSq
/--
info: 'NullPenrose.Characteristic.diag_jVr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.diag_jVr
/--
info: 'NullPenrose.Characteristic.exists_general_sheared_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.exists_general_sheared_cone
/--
info: 'NullPenrose.Characteristic.cnd_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.cnd_nonneg
/--
info: 'NullPenrose.Characteristic.cnd_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.cnd_le
/--
info: 'NullPenrose.Characteristic.cnd_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.cnd_tail
/--
info: 'NullPenrose.Characteristic.cnd₁_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.cnd₁_tail
/--
info: 'NullPenrose.Characteristic.cnd_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.cnd_eventually
/--
info: 'NullPenrose.Characteristic.cnd₁_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.cnd₁_eventually
/--
info: 'NullPenrose.Characteristic.continuous_cnd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.continuous_cnd
/--
info: 'NullPenrose.Characteristic.continuous_cnd₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.continuous_cnd₁
/--
info: 'NullPenrose.Characteristic.den_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.den_pos
/--
info: 'NullPenrose.Characteristic.one_lt_dc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.one_lt_dc
/--
info: 'NullPenrose.Characteristic.ndRay_x' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ndRay_x
/--
info: 'NullPenrose.Characteristic.exists_nondiagonal_generator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.exists_nondiagonal_generator
/-! ### `NullPenrose/Characteristic/CapFamily.lean` -/

/--
info: 'NullPenrose.Characteristic.CapFamily.dot_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.dot_le_one
/--
info: 'NullPenrose.Characteristic.CapFamily.dot_self_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.dot_self_nonneg'
/--
info: 'NullPenrose.Characteristic.CapFamily.dist_sq_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.dist_sq_unit
/--
info: 'NullPenrose.Characteristic.CapFamily.sep_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.sep_le
/--
info: 'NullPenrose.Characteristic.CapFamily.exists_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.exists_sep
/--
info: 'NullPenrose.Characteristic.CapFamily.Sep.eq_of_near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.Sep.eq_of_near
/--
info: 'NullPenrose.Characteristic.CapFamily.Sep.far_of_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.Sep.far_of_charge
/--
info: 'NullPenrose.Characteristic.CapFamily.contDiff_dotc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.contDiff_dotc
/--
info: 'NullPenrose.Characteristic.CapFamily.contDiff_capk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.contDiff_capk
/--
info: 'NullPenrose.Characteristic.CapFamily.contDiff_capG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.contDiff_capG
/--
info: 'NullPenrose.Characteristic.CapFamily.capk_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.capk_nonneg
/--
info: 'NullPenrose.Characteristic.CapFamily.capk_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.capk_le_one
/--
info: 'NullPenrose.Characteristic.CapFamily.capk_eq_one_of_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.capk_eq_one_of_charge
/--
info: 'NullPenrose.Characteristic.CapFamily.capG_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.capG_nonneg
/--
info: 'NullPenrose.Characteristic.CapFamily.capG_eq_zero_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.capG_eq_zero_of_ne
/--
info: 'NullPenrose.Characteristic.CapFamily.dotL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.dotL_apply
/--
info: 'NullPenrose.Characteristic.CapFamily.hasFDerivAt_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.hasFDerivAt_dot
/--
info: 'NullPenrose.Characteristic.CapFamily.hasFDerivAt_capk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.hasFDerivAt_capk
/--
info: 'NullPenrose.Characteristic.CapFamily.grad_capk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.grad_capk
/--
info: 'NullPenrose.Characteristic.CapFamily.grad_affine_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.grad_affine_sq
/--
info: 'NullPenrose.Characteristic.CapFamily.tproj_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.tproj_smul
/--
info: 'NullPenrose.Characteristic.CapFamily.tproj_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.tproj_sum
/--
info: 'NullPenrose.Characteristic.CapFamily.tproj_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.tproj_sq
/--
info: 'NullPenrose.Characteristic.CapFamily.dot_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.dot_sum_le
/--
info: 'NullPenrose.Characteristic.CapFamily.tgrad_capk_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.tgrad_capk_sq_le
/--
info: 'NullPenrose.Characteristic.CapFamily.continuous_dotc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.continuous_dotc
/--
info: 'NullPenrose.Characteristic.CapFamily.smean_capk_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.smean_capk_le
/--
info: 'NullPenrose.Characteristic.CapFamily.smean_tgrad_capk_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.smean_tgrad_capk_le
/--
info: 'NullPenrose.Characteristic.CapFamily.integrable_bump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.integrable_bump
/--
info: 'NullPenrose.Characteristic.CapFamily.smean_capG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.smean_capG
/--
info: 'NullPenrose.Characteristic.CapFamily.capG_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.capG_sq_le
/--
info: 'NullPenrose.Characteristic.CapFamily.smean_capG_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.smean_capG_sq_le
/--
info: 'NullPenrose.Characteristic.CapFamily.tendsto_bump_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.CapFamily.tendsto_bump_moment
/-! ### `NullPenrose/Characteristic/ChargedAndResolution.lean` -/

/--
info: 'NullPenrose.Characteristic.ChargedResolution.int_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.int_cont
/--
info: 'NullPenrose.Characteristic.ChargedResolution.integral_const_sky' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.integral_const_sky
/--
info: 'NullPenrose.Characteristic.ChargedResolution.pow_succ_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.pow_succ_sub_le
/--
info: 'NullPenrose.Characteristic.ChargedResolution.affine_pow_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.affine_pow_sub
/--
info: 'NullPenrose.Characteristic.ChargedResolution.integral_dot_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.integral_dot_sq_le
/--
info: 'NullPenrose.Characteristic.ChargedResolution.mul_abs_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.mul_abs_le_one
/--
info: 'NullPenrose.Characteristic.ChargedResolution.exists_bound_sky' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.exists_bound_sky
/--
info: 'NullPenrose.Characteristic.ChargedResolution.resM_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.resM_eq
/--
info: 'NullPenrose.Characteristic.ChargedResolution.continuous_resΨ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.continuous_resΨ
/--
info: 'NullPenrose.Characteristic.ChargedResolution.Good.U_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.Good.U_pos
/--
info: 'NullPenrose.Characteristic.ChargedResolution.Good.U_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.Good.U_lt
/--
info: 'NullPenrose.Characteristic.ChargedResolution.Good.S_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.Good.S_pos
/--
info: 'NullPenrose.Characteristic.ChargedResolution.Good.S_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.Good.S_sq
/--
info: 'NullPenrose.Characteristic.ChargedResolution.Good.C_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.Good.C_nonneg
/--
info: 'NullPenrose.Characteristic.ChargedResolution.Good.C_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.Good.C_le
/--
info: 'NullPenrose.Characteristic.ChargedResolution.chDensity_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.chDensity_eq
/--
info: 'NullPenrose.Characteristic.ChargedResolution.smean_resG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.smean_resG
/--
info: 'NullPenrose.Characteristic.ChargedResolution.chDensity_eq'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.chDensity_eq'
/--
info: 'NullPenrose.Characteristic.ChargedResolution.contDiff_resu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.contDiff_resu
/--
info: 'NullPenrose.Characteristic.ChargedResolution.continuous_resE0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.continuous_resE0
/--
info: 'NullPenrose.Characteristic.ChargedResolution.mean_resE0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.mean_resE0
/--
info: 'NullPenrose.Characteristic.ChargedResolution.mean_chDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.mean_chDensity
/--
info: 'NullPenrose.Characteristic.ChargedResolution.mean_capk_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.mean_capk_bounds
/--
info: 'NullPenrose.Characteristic.ChargedResolution.resM_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.resM_sub
/--
info: 'NullPenrose.Characteristic.ChargedResolution.sum_sq_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.sum_sq_le_one
/--
info: 'NullPenrose.Characteristic.ChargedResolution.resG2_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.resG2_bounds
/--
info: 'NullPenrose.Characteristic.ChargedResolution.resEk_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.resEk_bounds
/--
info: 'NullPenrose.Characteristic.ChargedResolution.resΨ_err' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.resΨ_err
/--
info: 'NullPenrose.Characteristic.ChargedResolution.tendsto_capE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.tendsto_capE
/--
info: 'NullPenrose.Characteristic.ChargedResolution.tendsto_resBnd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.tendsto_resBnd
/--
info: 'NullPenrose.Characteristic.ChargedResolution.tgrad_resu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.tgrad_resu
/--
info: 'NullPenrose.Characteristic.ChargedResolution.tgrad_resu_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.tgrad_resu_sq_le
/--
info: 'NullPenrose.Characteristic.ChargedResolution.resE0_sub_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.resE0_sub_nonneg
/--
info: 'NullPenrose.Characteristic.ChargedResolution.moment_err' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.moment_err
/--
info: 'NullPenrose.Characteristic.ChargedResolution.smean_resG_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.smean_resG_mul
/--
info: 'NullPenrose.Characteristic.ChargedResolution.prop_chresolution_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.prop_chresolution_smooth
/--
info: 'NullPenrose.Characteristic.ChargedResolution.integral_mul_poly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.integral_mul_poly
/--
info: 'NullPenrose.Characteristic.ChargedResolution.prop_chresolution_smooth_general_N' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedResolution.prop_chresolution_smooth_general_N
/-! ### `NullPenrose/Characteristic/ChargedSheet.lean` -/

/--
info: 'NullPenrose.Characteristic.int_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.int_C2
/--
info: 'NullPenrose.Characteristic.integral_pos_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.integral_pos_sky
/--
info: 'NullPenrose.Characteristic.integral_const_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.integral_const_sky
/--
info: 'NullPenrose.Characteristic.Estar2_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Estar2_int
/--
info: 'NullPenrose.Characteristic.const_on_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.const_on_Icc
/--
info: 'NullPenrose.Characteristic.ChargedSheet.cq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.cq_nonneg
/--
info: 'NullPenrose.Characteristic.ChargedSheet.cont_r2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.cont_r2
/--
info: 'NullPenrose.Characteristic.ChargedSheet.fluxE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.fluxE
/--
info: 'NullPenrose.Characteristic.ChargedSheet.fluxB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.fluxB
/--
info: 'NullPenrose.Characteristic.ChargedSheet.cq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.cq_le
/--
info: 'NullPenrose.Characteristic.ChargedSheet.C2_r0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.C2_r0
/--
info: 'NullPenrose.Characteristic.ChargedSheet.C2_Gc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.C2_Gc
/--
info: 'NullPenrose.Characteristic.ChargedSheet.C2_Hc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.C2_Hc
/--
info: 'NullPenrose.Characteristic.ChargedSheet.C2_cq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.C2_cq
/--
info: 'NullPenrose.Characteristic.ChargedSheet.R1_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.R1_eq
/--
info: 'NullPenrose.Characteristic.ChargedSheet.graph_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.graph_value
/--
info: 'NullPenrose.Characteristic.ChargedSheet.tail_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.tail_value
/--
info: 'NullPenrose.Characteristic.ChargedSheet.C2_R1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.C2_R1
/--
info: 'NullPenrose.Characteristic.ChargedSheet.C2_cqR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.C2_cqR
/--
info: 'NullPenrose.Characteristic.ChargedSheet.En2ch_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.En2ch_eq
/--
info: 'NullPenrose.Characteristic.ChargedSheet.Estar2ch_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.Estar2ch_eq
/--
info: 'NullPenrose.Characteristic.ChargedSheet.balance_ch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.balance_ch
/--
info: 'NullPenrose.Characteristic.ChargedSheet.C3_rinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.C3_rinv
/--
info: 'NullPenrose.Characteristic.ChargedSheet.C2_Iinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.C2_Iinv
/--
info: 'NullPenrose.Characteristic.ChargedSheet.C2_tailc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.C2_tailc
/--
info: 'NullPenrose.Characteristic.ChargedSheet.C2_XN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.C2_XN
/--
info: 'NullPenrose.Characteristic.ChargedSheet.RHS_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.RHS_eq
/--
info: 'NullPenrose.Characteristic.ChargedSheet.tailc_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.tailc_nonneg
/--
info: 'NullPenrose.Characteristic.ChargedSheet.XN_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.XN_nonneg
/--
info: 'NullPenrose.Characteristic.ChargedSheet.ray_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.ray_bound
/--
info: 'NullPenrose.Characteristic.ChargedSheet.Qc_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.Qc_nonneg
/--
info: 'NullPenrose.Characteristic.ChargedSheet.dir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.dir
/--
info: 'NullPenrose.Characteristic.ChargedSheet.rp0_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.rp0_eq
/--
info: 'NullPenrose.Characteristic.ChargedSheet.C2_rp0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.C2_rp0
/--
info: 'NullPenrose.Characteristic.ChargedSheet.XNbar_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.XNbar_nonneg
/--
info: 'NullPenrose.Characteristic.ChargedSheet.ri2p0_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.ri2p0_nonneg
/--
info: 'NullPenrose.Characteristic.ChargedSheet.master' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.master
/--
info: 'NullPenrose.Characteristic.ChargedSheet.flatprice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.flatprice
/--
info: 'NullPenrose.Characteristic.ChargedSheet.aC_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.aC_pos
/--
info: 'NullPenrose.Characteristic.ChargedSheet.iU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.iU
/--
info: 'NullPenrose.Characteristic.ChargedSheet.iU2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.iU2
/--
info: 'NullPenrose.Characteristic.ChargedSheet.iU3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.iU3
/--
info: 'NullPenrose.Characteristic.ChargedSheet.U1_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.U1_pos
/--
info: 'NullPenrose.Characteristic.ChargedSheet.U1_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.U1_sq_le
/--
info: 'NullPenrose.Characteristic.ChargedSheet.U1_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.U1_cube
/--
info: 'NullPenrose.Characteristic.ChargedSheet.two_charge_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.two_charge_bound
/--
info: 'NullPenrose.Characteristic.ChargedSheet.thm_charge_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.thm_charge_coordinate
/--
info: 'NullPenrose.Characteristic.ChargedSheet.thm_charge_coordinate_of_overcharged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.thm_charge_coordinate_of_overcharged
/--
info: 'NullPenrose.Characteristic.ChargedSheet.thm_charge_coordinate_of_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ChargedSheet.thm_charge_coordinate_of_mean
/--
info: 'NullPenrose.Characteristic.exp_sq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.exp_sq_mul
/--
info: 'NullPenrose.Characteristic.continuous_wP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.continuous_wP
/--
info: 'NullPenrose.Characteristic.wP_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.wP_flux
/--
info: 'NullPenrose.Characteristic.chargedMoving_Gc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.chargedMoving_Gc
/--
info: 'NullPenrose.Characteristic.chargedMoving_Hbar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.chargedMoving_Hbar
/--
info: 'NullPenrose.Characteristic.chargedMoving_ua' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.chargedMoving_ua
/--
info: 'NullPenrose.Characteristic.chargedMoving_Qc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.chargedMoving_Qc
/--
info: 'NullPenrose.Characteristic.chargedMoving_aC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.chargedMoving_aC
/--
info: 'NullPenrose.Characteristic.exists_nonradial_charged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.exists_nonradial_charged
/--
info: 'NullPenrose.Characteristic.contDiff_rnℓ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_rnℓ
/--
info: 'NullPenrose.Characteristic.rn_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rn_r
/--
info: 'NullPenrose.Characteristic.rn_rdot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rn_rdot
/--
info: 'NullPenrose.Characteristic.continuous_rnP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.continuous_rnP
/--
info: 'NullPenrose.Characteristic.rnP_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rnP_flux
/--
info: 'NullPenrose.Characteristic.rn_ua' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rn_ua
/--
info: 'NullPenrose.Characteristic.rn_rs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rn_rs
/--
info: 'NullPenrose.Characteristic.rn_du' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rn_du
/--
info: 'NullPenrose.Characteristic.rn_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rn_Z
/--
info: 'NullPenrose.Characteristic.rn_R1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rn_R1
/--
info: 'NullPenrose.Characteristic.rn_Gc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rn_Gc
/--
info: 'NullPenrose.Characteristic.rn_Hc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rn_Hc
/--
info: 'NullPenrose.Characteristic.rn_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rn_e
/--
info: 'NullPenrose.Characteristic.rn_Wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rn_Wf
/--
info: 'NullPenrose.Characteristic.rn_RHS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rn_RHS
/--
info: 'NullPenrose.Characteristic.rn_cosmo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rn_cosmo
/--
info: 'NullPenrose.Characteristic.rn_Qc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rn_Qc
/--
info: 'NullPenrose.Characteristic.rn_aC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rn_aC
/--
info: 'NullPenrose.Characteristic.rn_ads_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.rn_ads_equality
/-! ### `NullPenrose/Characteristic/RotatingRho.lean` -/

/--
info: 'NullPenrose.Characteristic.plucker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.plucker
/--
info: 'NullPenrose.Characteristic.wedge_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.wedge_smul_left
/--
info: 'NullPenrose.Characteristic.wedge_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.wedge_self
/--
info: 'NullPenrose.Characteristic.RotRay.Dt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.Dt_eq
/--
info: 'NullPenrose.Characteristic.RotRay.Dt_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.Dt_pos
/--
info: 'NullPenrose.Characteristic.RotRay.x_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.x_apply
/--
info: 'NullPenrose.Characteristic.RotRay.y_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.y_apply
/--
info: 'NullPenrose.Characteristic.RotRay.x₁_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.x₁_apply
/--
info: 'NullPenrose.Characteristic.RotRay.y₁_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.y₁_apply
/--
info: 'NullPenrose.Characteristic.RotRay.two_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.two_P
/--
info: 'NullPenrose.Characteristic.RotRay.par_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.par_eq
/--
info: 'NullPenrose.Characteristic.RotRay.par' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.par
/--
info: 'NullPenrose.Characteristic.RotRay.P₁_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.P₁_eq
/--
info: 'NullPenrose.Characteristic.RotRay.hasDerivAt_x' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.hasDerivAt_x
/--
info: 'NullPenrose.Characteristic.RotRay.hasDerivAt_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.hasDerivAt_y
/--
info: 'NullPenrose.Characteristic.RotRay.hasDerivAt_Yv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.hasDerivAt_Yv
/--
info: 'NullPenrose.Characteristic.RotRay.hasDerivAt_Dt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.hasDerivAt_Dt
/--
info: 'NullPenrose.Characteristic.RotRay.hasDerivAt_ψ0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.hasDerivAt_ψ0
/--
info: 'NullPenrose.Characteristic.RotRay.hasDerivAt_ψ1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.hasDerivAt_ψ1
/--
info: 'NullPenrose.Characteristic.RotRay.e2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.e2
/--
info: 'NullPenrose.Characteristic.RotRay.e3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.e3
/--
info: 'NullPenrose.Characteristic.RotRay.e4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.e4
/--
info: 'NullPenrose.Characteristic.RotRay.e5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.e5
/--
info: 'NullPenrose.Characteristic.RotRay.hasDerivAt_Qp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.hasDerivAt_Qp
/--
info: 'NullPenrose.Characteristic.RotRay.contOn_Ici_of_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.contOn_Ici_of_Icc
/--
info: 'NullPenrose.Characteristic.RotRay.continuousOn_Yv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.continuousOn_Yv
/--
info: 'NullPenrose.Characteristic.RotRay.continuousOn_Dt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.continuousOn_Dt
/--
info: 'NullPenrose.Characteristic.RotRay.continuousOn_ψ0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.continuousOn_ψ0
/--
info: 'NullPenrose.Characteristic.RotRay.continuousOn_ψ1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.continuousOn_ψ1
/--
info: 'NullPenrose.Characteristic.RotRay.continuousOn_Qp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.continuousOn_Qp
/--
info: 'NullPenrose.Characteristic.RotRay.Qp_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.Qp_zero
/--
info: 'NullPenrose.Characteristic.RotRay.continuousOn_rho_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.continuousOn_rho_in
/--
info: 'NullPenrose.Characteristic.RotRay.tail_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.tail_rows
/--
info: 'NullPenrose.Characteristic.RotRay.rho_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.rho_tail
/--
info: 'NullPenrose.Characteristic.RotRay.continuousOn_rhoT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.continuousOn_rhoT
/--
info: 'NullPenrose.Characteristic.RotRay.Qp_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.Qp_tail
/--
info: 'NullPenrose.Characteristic.RotRay.tendsto_Qp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.tendsto_Qp
/--
info: 'NullPenrose.Characteristic.RotRay.rho_general' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.rho_general
/--
info: 'NullPenrose.Characteristic.RotRay.Xi_eq_general' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.Xi_eq_general
/--
info: 'NullPenrose.Characteristic.RotRay.integrableOn_linI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.integrableOn_linI
/--
info: 'NullPenrose.Characteristic.RotRay.lin_eq_general' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.RotRay.lin_eq_general
/-! ### `NullPenrose/Characteristic/SkyFields.lean` -/

/--
info: 'NullPenrose.Characteristic.contDiff_nVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_nVec
/--
info: 'NullPenrose.Characteristic.contDiff_eθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_eθ
/--
info: 'NullPenrose.Characteristic.contDiff_eφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_eφ
/--
info: 'NullPenrose.Characteristic.contDiff_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_dot
/--
info: 'NullPenrose.Characteristic.nVec_periodic0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.nVec_periodic0
/--
info: 'NullPenrose.Characteristic.eθ_periodic0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.eθ_periodic0
/--
info: 'NullPenrose.Characteristic.eφ_periodic0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.eφ_periodic0
/--
info: 'NullPenrose.Characteristic.nVec_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.nVec_unit
/--
info: 'NullPenrose.Characteristic.clm_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.clm_expand
/--
info: 'NullPenrose.Characteristic.grad_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.grad_dot
/--
info: 'NullPenrose.Characteristic.contDiff_grad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_grad
/--
info: 'NullPenrose.Characteristic.hasDerivAt_comp_nVec_θ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.hasDerivAt_comp_nVec_θ
/--
info: 'NullPenrose.Characteristic.hasDerivAt_comp_nVec_φ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.hasDerivAt_comp_nVec_φ
/--
info: 'NullPenrose.Characteristic.continuous_fderiv_nVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.continuous_fderiv_nVec
/--
info: 'NullPenrose.Characteristic.bF_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.bF_sum
/--
info: 'NullPenrose.Characteristic.continuous_bFθ'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.continuous_bFθ'
/--
info: 'NullPenrose.Characteristic.continuous_bFφ'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.continuous_bFφ'
/--
info: 'NullPenrose.Characteristic.skyFlux_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.skyFlux_field
/--
info: 'NullPenrose.Characteristic.gFθ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.gFθ_eq
/--
info: 'NullPenrose.Characteristic.lap_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.lap_flux
/--
info: 'NullPenrose.Characteristic.continuous_lapS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.continuous_lapS
/--
info: 'NullPenrose.Characteristic.tproj_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.tproj_tangent
/--
info: 'NullPenrose.Characteristic.tproj_dot_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.tproj_dot_tan
/--
info: 'NullPenrose.Characteristic.contDiff_tproj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_tproj
/--
info: 'NullPenrose.Characteristic.contDiff_tgrad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_tgrad
/--
info: 'NullPenrose.Characteristic.tgrad_dot_eθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.tgrad_dot_eθ
/--
info: 'NullPenrose.Characteristic.tgrad_dot_eφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.tgrad_dot_eφ
/--
info: 'NullPenrose.Characteristic.fderiv_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.fderiv_slice
/--
info: 'NullPenrose.Characteristic.contDiff_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_slice
/--
info: 'NullPenrose.Characteristic.gx_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.gx_dot
/--
info: 'NullPenrose.Characteristic.contDiff_gx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_gx
/--
info: 'NullPenrose.Characteristic.grad_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.grad_slice
/--
info: 'NullPenrose.Characteristic.hasDerivAt_ds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.hasDerivAt_ds
/--
info: 'NullPenrose.Characteristic.continuous_ds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.continuous_ds
/--
info: 'NullPenrose.Characteristic.fderiv_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.fderiv_graph
/--
info: 'NullPenrose.Characteristic.hasDerivAt_jfθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.hasDerivAt_jfθ
/--
info: 'NullPenrose.Characteristic.hasDerivAt_jfφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.hasDerivAt_jfφ
/--
info: 'NullPenrose.Characteristic.jflux_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.jflux_sum
/--
info: 'NullPenrose.Characteristic.contDiff_jfθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_jfθ
/--
info: 'NullPenrose.Characteristic.contDiff_jfφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_jfφ
/--
info: 'NullPenrose.Characteristic.continuous_jG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.continuous_jG
/--
info: 'NullPenrose.Characteristic.continuous_jdG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.continuous_jdG
/--
info: 'NullPenrose.Characteristic.continuous_jfθ'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.continuous_jfθ'
/--
info: 'NullPenrose.Characteristic.continuous_jfφ'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.continuous_jfφ'
/--
info: 'NullPenrose.Characteristic.continuous_jdiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.continuous_jdiv
/--
info: 'NullPenrose.Characteristic.jfθ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.jfθ_zero
/--
info: 'NullPenrose.Characteristic.jfθ_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.jfθ_pi
/--
info: 'NullPenrose.Characteristic.jfφ_per' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.jfφ_per
/-! ### `NullPenrose/Characteristic/SmoothBalance.lean` -/

/--
info: 'NullPenrose.Characteristic.mkE2_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.mkE2_zero
/--
info: 'NullPenrose.Characteristic.mkE2_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.mkE2_one
/--
info: 'NullPenrose.Characteristic.inner_E2'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.inner_E2'
/--
info: 'NullPenrose.Characteristic.inner_mkE2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.inner_mkE2
/--
info: 'NullPenrose.Characteristic.norm_sq_mkE2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.norm_sq_mkE2
/--
info: 'NullPenrose.Characteristic.mkE2_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.mkE2_sub
/--
info: 'NullPenrose.Characteristic.smul_mkE2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.smul_mkE2
/--
info: 'NullPenrose.Characteristic.continuous_mkE2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.continuous_mkE2
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.r_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.r_pos
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.r_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.r_ne
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hℓ1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hℓ1
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hT1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hT1
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C3_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C3_r
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hgxℓ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hgxℓ
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C3_lapL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C3_lapL
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C3_Kq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C3_Kq
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C3_divw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C3_divw
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C3_wq2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C3_wq2
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C3_ee' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C3_ee
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C3_crossI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C3_crossI
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C3_rp2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C3_rp2
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C3_p' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C3_p
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hcross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hcross
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hgb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hgb
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hdivw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hdivw
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hL1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hL1
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hR1a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hR1a
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hua' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hua
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.R1a_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.R1a_pos
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.R1a_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.R1a_ne
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.T_add_ua' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.T_add_ua
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.r_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.r_T
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.fderiv_ua' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.fderiv_ua
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.fderiv_R1a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.fderiv_R1a
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.fderiv_L1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.fderiv_L1
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.k2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.k2_eq
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hZamb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hZamb
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.Zamb_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.Zamb_tan
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.Zamb_eθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.Zamb_eθ
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.Zamb_eφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.Zamb_eφ
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_comp
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_fd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_fd
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_R1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_R1
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_Wt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_Wt
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_wk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_wk
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_k2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_k2
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_bkk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_bkk
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_Kg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_Kg
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_lapT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_lapT
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_pT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_pT
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_pg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_pg
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_divZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_divZ
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_Zf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_Zf
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_du' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_du
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_dR1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_dR1
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.map_smul_eφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.map_smul_eφ
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hwk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hwk
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hgbg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hgbg
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hdGamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hdGamma
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hlap
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hgraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hgraph
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hdivZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hdivZ
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hgZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hgZ
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hgu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hgu
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hwg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hwg
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.balance
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.hasDerivAt_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.hasDerivAt_r
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.continuous_rdot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.continuous_rdot
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.r_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.r_le
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.ri_le_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.ri_le_u
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.ua_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.ua_pos
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.aC_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.aC_nonneg
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.aC_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.aC_sq
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.C2_ri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.C2_ri
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.aC_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.aC_sq_le
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.balance_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.balance_ge
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.int_u3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.int_u3
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.int_vol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.int_vol
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.cosmo_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.cosmo_split
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.volDef_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.volDef_nonneg
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.cube_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.cube_gap
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.balance_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.balance_defect
/--
info: 'NullPenrose.Characteristic.SmoothBalanceSheet.balance_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.SmoothBalanceSheet.balance_eq_iff
/--
info: 'NullPenrose.Characteristic.contDiff_Fid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_Fid
/--
info: 'NullPenrose.Characteristic.Fid_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Fid_eq
/--
info: 'NullPenrose.Characteristic.Fid_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Fid_pos
/--
info: 'NullPenrose.Characteristic.Fid_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.Fid_eventually
/--
info: 'NullPenrose.Characteristic.nVec_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.nVec_two
/--
info: 'NullPenrose.Characteristic.wu_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.wu_ge
/--
info: 'NullPenrose.Characteristic.wT_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.wT_ge
/--
info: 'NullPenrose.Characteristic.contDiff_wu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_wu
/--
info: 'NullPenrose.Characteristic.contDiff_wT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_wT
/--
info: 'NullPenrose.Characteristic.contDiff_wℓ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_wℓ
/--
info: 'NullPenrose.Characteristic.contDiff_wW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.contDiff_wW
/--
info: 'NullPenrose.Characteristic.wW_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.wW_tan
/--
info: 'NullPenrose.Characteristic.w_rdot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.w_rdot
/--
info: 'NullPenrose.Characteristic.movingSheet_ua' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.movingSheet_ua
/--
info: 'NullPenrose.Characteristic.exists_moving_break_sheet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.exists_moving_break_sheet
/-! ### `NullPenrose/Characteristic/ZonalCaps.lean` -/

/--
info: 'NullPenrose.Characteristic.ZonalCaps.integrable_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.integrable_comp
/--
info: 'NullPenrose.Characteristic.ZonalCaps.integral_sin_mul_comp_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.integral_sin_mul_comp_cos
/--
info: 'NullPenrose.Characteristic.ZonalCaps.zonal_mean_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.zonal_mean_north
/--
info: 'NullPenrose.Characteristic.ZonalCaps.zonal_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.zonal_mean
/--
info: 'NullPenrose.Characteristic.ZonalCaps.tan_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.tan_dot
/--
info: 'NullPenrose.Characteristic.ZonalCaps.tgrad_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.tgrad_tan
/--
info: 'NullPenrose.Characteristic.ZonalCaps.continuous_grad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.continuous_grad
/--
info: 'NullPenrose.Characteristic.ZonalCaps.continuous_tgrad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.continuous_tgrad
/--
info: 'NullPenrose.Characteristic.ZonalCaps.continuous_tgrad_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.continuous_tgrad_sky
/--
info: 'NullPenrose.Characteristic.ZonalCaps.sky_ibp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.sky_ibp
/--
info: 'NullPenrose.Characteristic.ZonalCaps.mean_lapS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.mean_lapS
/--
info: 'NullPenrose.Characteristic.ZonalCaps.isCompact_convexHull_pi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.isCompact_convexHull_pi
/--
info: 'NullPenrose.Characteristic.ZonalCaps.exists_sky_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.exists_sky_quadrature
/--
info: 'NullPenrose.Characteristic.ZonalCaps.exists_bound_deriv_st' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.exists_bound_deriv_st
/--
info: 'NullPenrose.Characteristic.ZonalCaps.capB_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.capB_nonneg
/--
info: 'NullPenrose.Characteristic.ZonalCaps.abs_deriv_st_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.abs_deriv_st_le
/--
info: 'NullPenrose.Characteristic.ZonalCaps.capL_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.capL_pos
/--
info: 'NullPenrose.Characteristic.ZonalCaps.capκ_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.capκ_eq_one
/--
info: 'NullPenrose.Characteristic.ZonalCaps.capκ_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.capκ_eq_zero
/--
info: 'NullPenrose.Characteristic.ZonalCaps.capκ_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.capκ_nonneg
/--
info: 'NullPenrose.Characteristic.ZonalCaps.capκ_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.capκ_le_one
/--
info: 'NullPenrose.Characteristic.ZonalCaps.capκ_eventually_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.capκ_eventually_one
/--
info: 'NullPenrose.Characteristic.ZonalCaps.contDiff_capκ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.contDiff_capκ
/--
info: 'NullPenrose.Characteristic.ZonalCaps.contDiff_capβ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.contDiff_capβ
/--
info: 'NullPenrose.Characteristic.ZonalCaps.capβ_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.capβ_nonneg
/--
info: 'NullPenrose.Characteristic.ZonalCaps.capβ_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.capβ_le_one
/--
info: 'NullPenrose.Characteristic.ZonalCaps.capβ_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.capβ_eq_one
/--
info: 'NullPenrose.Characteristic.ZonalCaps.capβ_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.capβ_ne_zero
/--
info: 'NullPenrose.Characteristic.ZonalCaps.deriv_capκ_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.deriv_capκ_eq_zero
/--
info: 'NullPenrose.Characteristic.ZonalCaps.hasDerivAt_capκ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.hasDerivAt_capκ
/--
info: 'NullPenrose.Characteristic.ZonalCaps.abs_deriv_capκ_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.abs_deriv_capκ_mul_le
/--
info: 'NullPenrose.Characteristic.ZonalCaps.capκ_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.capκ_energy_le
/--
info: 'NullPenrose.Characteristic.ZonalCaps.continuous_capκ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.continuous_capκ
/--
info: 'NullPenrose.Characteristic.ZonalCaps.continuous_capβ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.continuous_capβ
/--
info: 'NullPenrose.Characteristic.ZonalCaps.continuous_deriv_capκ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.continuous_deriv_capκ
/--
info: 'NullPenrose.Characteristic.ZonalCaps.integral_capκ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.integral_capκ_le
/--
info: 'NullPenrose.Characteristic.ZonalCaps.integral_shift_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.integral_shift_inv
/--
info: 'NullPenrose.Characteristic.ZonalCaps.integral_capκ_energy_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.integral_capκ_energy_le
/--
info: 'NullPenrose.Characteristic.ZonalCaps.integral_capβ_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.integral_capβ_ge
/--
info: 'NullPenrose.Characteristic.ZonalCaps.smean_capκ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.smean_capκ_le
/--
info: 'NullPenrose.Characteristic.ZonalCaps.smean_capκ_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.smean_capκ_energy_le
/--
info: 'NullPenrose.Characteristic.ZonalCaps.smean_capβ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.smean_capβ
/--
info: 'NullPenrose.Characteristic.ZonalCaps.capM_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.capM_ge
/--
info: 'NullPenrose.Characteristic.ZonalCaps.capM_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Characteristic.ZonalCaps.capM_pos
/-! ### `NullPenrose/ChargedPenrose.lean` -/

/--
info: 'NullPenrose.ChargedPenrose.Jrot_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.Jrot_apply_zero
/--
info: 'NullPenrose.ChargedPenrose.Jrot_apply_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.Jrot_apply_one
/--
info: 'NullPenrose.ChargedPenrose.inner_E2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.inner_E2
/--
info: 'NullPenrose.ChargedPenrose.norm_sq_E2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.norm_sq_E2
/--
info: 'NullPenrose.ChargedPenrose.inner_Jrot_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.inner_Jrot_self
/--
info: 'NullPenrose.ChargedPenrose.norm_Jrot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.norm_Jrot
/--
info: 'NullPenrose.ChargedPenrose.maxwell_cone_saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.maxwell_cone_saturated
/--
info: 'NullPenrose.ChargedPenrose.maxwell_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.maxwell_cone
/--
info: 'NullPenrose.ChargedPenrose.maxwell_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.maxwell_square
/--
info: 'NullPenrose.ChargedPenrose.fQ_horizon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.fQ_horizon
/--
info: 'NullPenrose.ChargedPenrose.fQ_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.fQ_factor
/--
info: 'NullPenrose.ChargedPenrose.fQ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.fQ_pos
/--
info: 'NullPenrose.ChargedPenrose.fQ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.fQ_eq
/--
info: 'NullPenrose.ChargedPenrose.hasDerivAt_fQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.hasDerivAt_fQ
/--
info: 'NullPenrose.ChargedPenrose.hasDerivAt_fQ_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.hasDerivAt_fQ_div
/--
info: 'NullPenrose.ChargedPenrose.disc_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.disc_pos
/--
info: 'NullPenrose.ChargedPenrose.sqrt_disc_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.sqrt_disc_sq
/--
info: 'NullPenrose.ChargedPenrose.pph_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.pph_factor
/--
info: 'NullPenrose.ChargedPenrose.pph_Rph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.pph_Rph
/--
info: 'NullPenrose.ChargedPenrose.Rin_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.Rin_le
/--
info: 'NullPenrose.ChargedPenrose.Rph_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.Rph_ge
/--
info: 'NullPenrose.ChargedPenrose.Rph_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.Rph_le
/--
info: 'NullPenrose.ChargedPenrose.Rph_uncharged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.Rph_uncharged
/--
info: 'NullPenrose.ChargedPenrose.Rph_extremal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.Rph_extremal
/--
info: 'NullPenrose.ChargedPenrose.pph_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.pph_eq_zero_iff
/--
info: 'NullPenrose.ChargedPenrose.photon_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.photon_max
/--
info: 'NullPenrose.ChargedPenrose.fQRR_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.fQRR_identity
/--
info: 'NullPenrose.ChargedPenrose.chU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.chU
/--
info: 'NullPenrose.ChargedPenrose.R4_fQR_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.R4_fQR_sq
/--
info: 'NullPenrose.ChargedPenrose.Theta_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.Theta_eq
/--
info: 'NullPenrose.ChargedPenrose.Theta_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.Theta_nonneg
/--
info: 'NullPenrose.ChargedPenrose.Theta_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.Theta_pos
/--
info: 'NullPenrose.ChargedPenrose.q0_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.q0_transport
/--
info: 'NullPenrose.ChargedPenrose.chwork_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.chwork_identity
/--
info: 'NullPenrose.ChargedPenrose.chfocus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.chfocus
/--
info: 'NullPenrose.ChargedPenrose.complex_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.complex_square
/--
info: 'NullPenrose.ChargedPenrose.complex_square_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.complex_square_nonneg
/--
info: 'NullPenrose.ChargedPenrose.flatprice_of_chidentity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.flatprice_of_chidentity
/--
info: 'NullPenrose.ChargedPenrose.ae_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ae_sq
/--
info: 'NullPenrose.ChargedPenrose.ae_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ae_spec
/--
info: 'NullPenrose.ChargedPenrose.ae_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ae_unique
/--
info: 'NullPenrose.ChargedPenrose.ae_nu_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ae_nu_zero
/--
info: 'NullPenrose.ChargedPenrose.ae_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ae_formula
/--
info: 'NullPenrose.ChargedPenrose.ae_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ae_le
/--
info: 'NullPenrose.ChargedPenrose.ae_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ae_pos
/--
info: 'NullPenrose.ChargedPenrose.sq_le_of_ae_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.sq_le_of_ae_le
/--
info: 'NullPenrose.ChargedPenrose.phiQ_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.phiQ_sub
/--
info: 'NullPenrose.ChargedPenrose.phiQ_lt_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.phiQ_lt_of_gt
/--
info: 'NullPenrose.ChargedPenrose.phiQ_lt_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.phiQ_lt_of_lt
/--
info: 'NullPenrose.ChargedPenrose.phiQ_bStar_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.phiQ_bStar_lt
/--
info: 'NullPenrose.ChargedPenrose.phiQ_bStar_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.phiQ_bStar_le
/--
info: 'NullPenrose.ChargedPenrose.mCharged_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.mCharged_isLeast
/--
info: 'NullPenrose.ChargedPenrose.bStar_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.bStar_pos
/--
info: 'NullPenrose.ChargedPenrose.mCharged_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.mCharged_pos
/--
info: 'NullPenrose.ChargedPenrose.mν_le_mCharged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.mν_le_mCharged
/--
info: 'NullPenrose.ChargedPenrose.bStar_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.bStar_of_le
/--
info: 'NullPenrose.ChargedPenrose.mCharged_subextremal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.mCharged_subextremal
/--
info: 'NullPenrose.ChargedPenrose.mCharged_uncharged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.mCharged_uncharged
/--
info: 'NullPenrose.ChargedPenrose.continuousAt_mCharged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.continuousAt_mCharged
/--
info: 'NullPenrose.ChargedPenrose.level_flux_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.level_flux_bound
/--
info: 'NullPenrose.ChargedPenrose.restart_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.restart_integral
/--
info: 'NullPenrose.ChargedPenrose.restart_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.restart_bound
/--
info: 'NullPenrose.ChargedPenrose.three_terms_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.three_terms_ge
/--
info: 'NullPenrose.ChargedPenrose.three_terms_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.three_terms_eq
/--
info: 'NullPenrose.ChargedPenrose.ChargedData.chargedsharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ChargedData.chargedsharp
/--
info: 'NullPenrose.ChargedPenrose.ChargedData.energy_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ChargedData.energy_ge
/--
info: 'NullPenrose.ChargedPenrose.ChargedData.extremal_of_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ChargedData.extremal_of_equality
/--
info: 'NullPenrose.ChargedPenrose.charged_penrose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.charged_penrose
/--
info: 'NullPenrose.ChargedPenrose.integral_Ioi_coulomb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.integral_Ioi_coulomb
/--
info: 'NullPenrose.ChargedPenrose.exists_chargedData_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.exists_chargedData_radial
/--
info: 'NullPenrose.ChargedPenrose.exists_chargedData_subextremal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.exists_chargedData_subextremal
/--
info: 'NullPenrose.ChargedPenrose.exists_chargedData_overcharged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.exists_chargedData_overcharged
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.hasDerivAt_rδ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.hasDerivAt_rδ
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.hasDerivAt_rδ'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.hasDerivAt_rδ'
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.rδ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.rδ_zero
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.one_le_rδ'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.one_le_rδ'
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.rδ_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.rδ_bounds
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.rδ_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.rδ_outer
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.jN_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.jN_nonneg
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.continuous_rδ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.continuous_rδ
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.obs_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.obs_bounds
/--
info: 'NullPenrose.ChargedPenrose.ConvexCutoff.tendsto_obs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.ConvexCutoff.tendsto_obs
/--
info: 'NullPenrose.ChargedPenrose.overcharged_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.overcharged_sharpness
/--
info: 'NullPenrose.ChargedPenrose.hasDerivAt_hinge_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.hasDerivAt_hinge_pow
/--
info: 'NullPenrose.ChargedPenrose.cubic_increment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.cubic_increment
/--
info: 'NullPenrose.ChargedPenrose.exists_unique_aplus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.exists_unique_aplus
/--
info: 'NullPenrose.ChargedPenrose.aC_lt_aplus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.aC_lt_aplus
/--
info: 'NullPenrose.ChargedPenrose.tendsto_aC_of_caps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.tendsto_aC_of_caps
/--
info: 'NullPenrose.ChargedPenrose.inner_cap_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.inner_cap_bound
/--
info: 'NullPenrose.ChargedPenrose.log_cutoff_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.log_cutoff_energy
/--
info: 'NullPenrose.ChargedPenrose.tendsto_log_cutoff_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.ChargedPenrose.tendsto_log_cutoff_energy
/-! ### `NullPenrose/CoframeTransport.lean` -/

/--
info: 'NullPenrose.CoframeTransport.frob_cof_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.frob_cof_mul
/--
info: 'NullPenrose.CoframeTransport.frob_cof_symTF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.frob_cof_symTF
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.T_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.T_mem_Icc
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.T_mem_Ici' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.T_mem_Ici
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.r_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.r_continuous
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.inner_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.inner_identity
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.outer_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.outer_identity
/--
info: 'NullPenrose.CoframeTransport.OneBreakCoframe.rprime_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.OneBreakCoframe.rprime_continuous
/--
info: 'NullPenrose.CoframeTransport.exists_oneBreakCoframe_nondegenerate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.exists_oneBreakCoframe_nondegenerate
/--
info: 'NullPenrose.CoframeTransport.flux_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.flux_continuous
/--
info: 'NullPenrose.CoframeTransport.picone_two_piece' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.picone_two_piece
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.capacity
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.expand
/--
info: 'NullPenrose.CoframeTransport.RayDirichlet.matter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.RayDirichlet.matter
/--
info: 'NullPenrose.CoframeTransport.FittedCone.squaresHyp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.squaresHyp
/--
info: 'NullPenrose.CoframeTransport.FittedCone.thm_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.thm_squares
/--
info: 'NullPenrose.CoframeTransport.FittedCone.G_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.G_nonneg
/--
info: 'NullPenrose.CoframeTransport.FittedCone.energy_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.energy_ge
/--
info: 'NullPenrose.CoframeTransport.FittedCone.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.FittedCone.rigidity
/--
info: 'NullPenrose.CoframeTransport.integral_flat_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.integral_flat_kernel
/--
info: 'NullPenrose.CoframeTransport.exists_rayDirichlet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.exists_rayDirichlet
/--
info: 'NullPenrose.CoframeTransport.flatRay_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.flatRay_zero
/--
info: 'NullPenrose.CoframeTransport.zero_field_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.zero_field_sky
/--
info: 'NullPenrose.CoframeTransport.exists_fittedCone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.CoframeTransport.exists_fittedCone
/-! ### `NullPenrose/Degree/Brouwer.lean` -/

/--
info: 'NullPenrose.Degree.not_contDiff_fixedPointFree_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.not_contDiff_fixedPointFree_closedBall
/--
info: 'NullPenrose.Degree.brouwer_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.brouwer_closedBall
/--
info: 'NullPenrose.Degree.brouwer_of_isCompact_convex_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.brouwer_of_isCompact_convex_inner
/--
info: 'NullPenrose.Degree.brouwer_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.brouwer_fixedPoint
/-! ### `NullPenrose/Degree/Continuation.lean` -/

/--
info: 'NullPenrose.Degree.leraySchauder_continuation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.leraySchauder_continuation
/--
info: 'NullPenrose.Degree.leraySchauder_continuation_of_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.leraySchauder_continuation_of_convex
/--
info: 'NullPenrose.Degree.leraySchauder_alternative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.leraySchauder_alternative
/--
info: 'NullPenrose.Degree.schaefer_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.schaefer_fixedPoint
/--
info: 'NullPenrose.Degree.continuous_witnessMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.continuous_witnessMap
/--
info: 'NullPenrose.Degree.norm_witnessMap_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.norm_witnessMap_le
/--
info: 'NullPenrose.Degree.witnessMap_not_lipschitzWith_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.witnessMap_not_lipschitzWith_one
/--
info: 'NullPenrose.Degree.witnessMap_not_contracting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.witnessMap_not_contracting
/--
info: 'NullPenrose.Degree.witnessMap_exists_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.witnessMap_exists_fixedPoint
/-! ### `NullPenrose/Degree/ConvexProjection.lean` -/

/--
info: 'NullPenrose.Degree.convexProj_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.convexProj_spec
/--
info: 'NullPenrose.Degree.convexProj_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.convexProj_mem
/--
info: 'NullPenrose.Degree.convexProj_inner_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.convexProj_inner_le
/--
info: 'NullPenrose.Degree.convexProj_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.convexProj_of_mem
/--
info: 'NullPenrose.Degree.dist_convexProj_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.dist_convexProj_le
/--
info: 'NullPenrose.Degree.lipschitzWith_convexProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.lipschitzWith_convexProj
/--
info: 'NullPenrose.Degree.continuous_convexProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.continuous_convexProj
/-! ### `NullPenrose/Degree/Essential.lean` -/

/--
info: 'NullPenrose.Degree.IsEssential.exists_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.IsEssential.exists_fixedPoint
/--
info: 'NullPenrose.Degree.IsEssential.congr_frontier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.IsEssential.congr_frontier
/--
info: 'NullPenrose.Degree.not_mem_of_mem_frontier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.not_mem_of_mem_frontier
/--
info: 'NullPenrose.Degree.isEssential_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.isEssential_const
/--
info: 'NullPenrose.Degree.continuous_clampA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.continuous_clampA
/--
info: 'NullPenrose.Degree.continuous_clampB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.continuous_clampB
/--
info: 'NullPenrose.Degree.clampA_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.clampA_mem
/--
info: 'NullPenrose.Degree.clampB_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.clampB_mem
/--
info: 'NullPenrose.Degree.clampA_of_clampB_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.clampA_of_clampB_ne
/--
info: 'NullPenrose.Degree.IsEssential.of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.IsEssential.of_homotopy
/--
info: 'NullPenrose.Degree.shrinkHomotopy_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.shrinkHomotopy_zero
/--
info: 'NullPenrose.Degree.shrinkHomotopy_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.shrinkHomotopy_one
/--
info: 'NullPenrose.Degree.StarConvex.closure_of_isStar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.StarConvex.closure_of_isStar
/--
info: 'NullPenrose.Degree.add_smul_sub_mem_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.add_smul_sub_mem_closure
/--
info: 'NullPenrose.Degree.shrinkHomotopy_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.shrinkHomotopy_small
/--
info: 'NullPenrose.Degree.isEssential_of_unique_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.isEssential_of_unique_fixedPoint
/-! ### `NullPenrose/Degree/NoRetraction.lean` -/

/--
info: 'NullPenrose.Degree.continuous_principalMinorSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.continuous_principalMinorSum
/--
info: 'NullPenrose.Degree.det_one_add_smul_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.det_one_add_smul_eq_sum
/--
info: 'NullPenrose.Degree.extendByZero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.extendByZero_of_le
/--
info: 'NullPenrose.Degree.extendByZero_of_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.extendByZero_of_one_le
/--
info: 'NullPenrose.Degree.exists_norm_eq_one_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.exists_norm_eq_one_segment
/--
info: 'NullPenrose.Degree.norm_extendByZero_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.norm_extendByZero_sub_le
/--
info: 'NullPenrose.Degree.det_eq_zero_of_hasFDerivAt_of_norm_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.det_eq_zero_of_hasFDerivAt_of_norm_eq_one
/--
info: 'NullPenrose.Degree.integral_det_eq_volume_of_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.integral_det_eq_volume_of_small
/--
info: 'NullPenrose.Degree.exists_poly_setIntegral_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.exists_poly_setIntegral_det
/--
info: 'NullPenrose.Degree.not_exists_C1_retraction_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.not_exists_C1_retraction_aux
/--
info: 'NullPenrose.Degree.not_exists_C1_retraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.not_exists_C1_retraction
/-! ### `NullPenrose/Degree/Schauder.lean` -/

/--
info: 'NullPenrose.Degree.schauderWeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.schauderWeight_nonneg
/--
info: 'NullPenrose.Degree.continuous_schauderWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.continuous_schauderWeight
/--
info: 'NullPenrose.Degree.sum_schauderWeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.sum_schauderWeight_pos
/--
info: 'NullPenrose.Degree.schauderProj_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.schauderProj_mem_convexHull
/--
info: 'NullPenrose.Degree.schauderProj_mem_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.schauderProj_mem_span
/--
info: 'NullPenrose.Degree.norm_schauderProj_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.norm_schauderProj_sub_le
/--
info: 'NullPenrose.Degree.continuousAt_schauderProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.continuousAt_schauderProj
/--
info: 'NullPenrose.Degree.exists_approx_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.exists_approx_fixedPoint
/--
info: 'NullPenrose.Degree.schauder_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Degree.schauder_fixedPoint
/-! ### `NullPenrose/DelayAndDegree.lean` -/

/--
info: 'NullPenrose.DelayAndDegree.Nc_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.Nc_ge_one
/--
info: 'NullPenrose.DelayAndDegree.abs_log_Δ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.abs_log_Δ
/--
info: 'NullPenrose.DelayAndDegree.log_inv_Δ_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.log_inv_Δ_nonneg
/--
info: 'NullPenrose.DelayAndDegree.Δ_mul_Nc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.Δ_mul_Nc_le
/--
info: 'NullPenrose.DelayAndDegree.Δ_mul_Nc_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.Δ_mul_Nc_sq_le
/--
info: 'NullPenrose.DelayAndDegree.Q_ge_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.Q_ge_quad
/--
info: 'NullPenrose.DelayAndDegree.D_ge_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.D_ge_quad
/--
info: 'NullPenrose.DelayAndDegree.travel_two_le_arsinh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.travel_two_le_arsinh
/--
info: 'NullPenrose.DelayAndDegree.arsinh_inv_sqrt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.arsinh_inv_sqrt_le
/--
info: 'NullPenrose.DelayAndDegree.travel_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.travel_two_le
/--
info: 'NullPenrose.DelayAndDegree.lker_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.lker_two_le
/--
info: 'NullPenrose.DelayAndDegree.Lker_le_crit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.Lker_le_crit
/--
info: 'NullPenrose.DelayAndDegree.invL_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.invL_le
/--
info: 'NullPenrose.DelayAndDegree.delay_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.delay_far
/--
info: 'NullPenrose.DelayAndDegree.d_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.d_sq_le
/--
info: 'NullPenrose.DelayAndDegree.setIntegral_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.setIntegral_le_pow
/--
info: 'NullPenrose.DelayAndDegree.integrableOn_of_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.integrableOn_of_le_pow
/--
info: 'NullPenrose.DelayAndDegree.delay_le_crit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.delay_le_crit
/--
info: 'NullPenrose.DelayAndDegree.delay_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.delay_ratio_le
/--
info: 'NullPenrose.DelayAndDegree.travel_le_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.travel_le_lin
/--
info: 'NullPenrose.DelayAndDegree.kD_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.kD_nonneg
/--
info: 'NullPenrose.DelayAndDegree.critDens_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.critDens_nonneg
/--
info: 'NullPenrose.DelayAndDegree.critDens_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.critDens_le
/--
info: 'NullPenrose.DelayAndDegree.continuousOn_kD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.continuousOn_kD
/--
info: 'NullPenrose.DelayAndDegree.continuousOn_critDens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.continuousOn_critDens
/--
info: 'NullPenrose.DelayAndDegree.kD_le_crude' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.kD_le_crude
/--
info: 'NullPenrose.DelayAndDegree.integrableOn_kD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.integrableOn_kD
/--
info: 'NullPenrose.DelayAndDegree.integrableOn_critDens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.integrableOn_critDens
/--
info: 'NullPenrose.DelayAndDegree.integrableOn_critDens_travel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.integrableOn_critDens_travel
/--
info: 'NullPenrose.DelayAndDegree.kD_le_near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.kD_le_near
/--
info: 'NullPenrose.DelayAndDegree.kD_le_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.kD_le_far
/--
info: 'NullPenrose.DelayAndDegree.int_Bterm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.int_Bterm
/--
info: 'NullPenrose.DelayAndDegree.crit2_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.crit2_first
/--
info: 'NullPenrose.DelayAndDegree.crit2_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.crit2_second
/--
info: 'NullPenrose.DelayAndDegree.kernel_moment_of_crit2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.kernel_moment_of_crit2
/--
info: 'NullPenrose.DelayAndDegree.Nc_le_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.Nc_le_of_gap
/--
info: 'NullPenrose.DelayAndDegree.Nc_le_delay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.Nc_le_delay
/--
info: 'NullPenrose.DelayAndDegree.apriori_confinement_of_crit2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.apriori_confinement_of_crit2
/--
info: 'NullPenrose.DelayAndDegree.roundT_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.roundT_eq
/--
info: 'NullPenrose.DelayAndDegree.round_seed_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.round_seed_values
/--
info: 'NullPenrose.DelayAndDegree.round_seed_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.round_seed_unique
/--
info: 'NullPenrose.DelayAndDegree.hasDerivAt_zero_of_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.hasDerivAt_zero_of_sq_bound
/--
info: 'NullPenrose.DelayAndDegree.lt_dc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.lt_dc
/--
info: 'NullPenrose.DelayAndDegree.eventually_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.eventually_small
/--
info: 'NullPenrose.DelayAndDegree.hasDerivAt_intercept_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.hasDerivAt_intercept_seed
/--
info: 'NullPenrose.DelayAndDegree.Lker_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.Lker_sub_le
/--
info: 'NullPenrose.DelayAndDegree.hasDerivAt_Lker_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.hasDerivAt_Lker_seed
/--
info: 'NullPenrose.DelayAndDegree.roundS_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.roundS_eq_zero
/--
info: 'NullPenrose.DelayAndDegree.hasDerivAt_roundS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.hasDerivAt_roundS
/--
info: 'NullPenrose.DelayAndDegree.degree_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.degree_one
/--
info: 'NullPenrose.DelayAndDegree.D_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.D_zero
/--
info: 'NullPenrose.DelayAndDegree.travel_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.travel_zero
/--
info: 'NullPenrose.DelayAndDegree.Kker_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.Kker_zero
/--
info: 'NullPenrose.DelayAndDegree.T0plus_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.T0plus_zero
/--
info: 'NullPenrose.DelayAndDegree.travel_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.travel_sub_le
/--
info: 'NullPenrose.DelayAndDegree.T0plus_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.T0plus_sub_le
/--
info: 'NullPenrose.DelayAndDegree.hasDerivAt_T0plus_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.hasDerivAt_T0plus_seed
/--
info: 'NullPenrose.DelayAndDegree.S0_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.S0_eq
/--
info: 'NullPenrose.DelayAndDegree.S0_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.S0_zero
/--
info: 'NullPenrose.DelayAndDegree.hasDerivAt_S0_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.hasDerivAt_S0_seed
/--
info: 'NullPenrose.DelayAndDegree.degree_one_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.degree_one_full
/--
info: 'NullPenrose.DelayAndDegree.exists_critFit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.exists_critFit
/--
info: 'NullPenrose.DelayAndDegree.momentK_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.momentK_zero
/--
info: 'NullPenrose.DelayAndDegree.exists_fitData_of_sphereField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.exists_fitData_of_sphereField
/--
info: 'NullPenrose.DelayAndDegree.divA_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.divA_zero
/--
info: 'NullPenrose.DelayAndDegree.curlA_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.curlA_zero
/--
info: 'NullPenrose.DelayAndDegree.exists_roundFitData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.exists_roundFitData
/--
info: 'NullPenrose.DelayAndDegree.bulk_ge_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.bulk_ge_Y
/--
info: 'NullPenrose.DelayAndDegree.vh_eq_zero_of_bulkNM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.vh_eq_zero_of_bulkNM
/--
info: 'NullPenrose.DelayAndDegree.Tmom_straight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.Tmom_straight
/--
info: 'NullPenrose.DelayAndDegree.ray_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.ray_rigid
/--
info: 'NullPenrose.DelayAndDegree.isoCone_MatSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.isoCone_MatSq_nonneg
/--
info: 'NullPenrose.DelayAndDegree.isoCone_integrand_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.isoCone_integrand_eq
/--
info: 'NullPenrose.DelayAndDegree.isoCone_rigidity_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.isoCone_rigidity_iff
/--
info: 'NullPenrose.DelayAndDegree.exists_isoCone_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.exists_isoCone_equality
/-! ### `NullPenrose/FiniteInequality.lean` -/

/--
info: 'NullPenrose.FiniteInequality.integral_Ioi_shift_inv_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.integral_Ioi_shift_inv_pow
/--
info: 'NullPenrose.FiniteInequality.tail_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.tail_integral
/--
info: 'NullPenrose.FiniteInequality.terminal_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.terminal_cost
/--
info: 'NullPenrose.FiniteInequality.terminal_cost_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.terminal_cost_ge
/--
info: 'NullPenrose.FiniteInequality.third_minus_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.third_minus_quarter
/--
info: 'NullPenrose.FiniteInequality.power_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.power_mean
/--
info: 'NullPenrose.FiniteInequality.cube_mean_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.cube_mean_ge
/--
info: 'NullPenrose.FiniteInequality.sq_mean_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.sq_mean_ge
/--
info: 'NullPenrose.FiniteInequality.cosmological_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.cosmological_identity
/--
info: 'NullPenrose.FiniteInequality.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.balance
/--
info: 'NullPenrose.FiniteInequality.lorentz_invariant_mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.lorentz_invariant_mass_bound
/--
info: 'NullPenrose.FiniteInequality.thm_finite_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.thm_finite_inequality
/--
info: 'NullPenrose.FiniteInequality.initial_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.initial_value
/--
info: 'NullPenrose.FiniteInequality.area_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.area_avg
/--
info: 'NullPenrose.FiniteInequality.energy_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.energy_avg
/--
info: 'NullPenrose.FiniteInequality.quartic_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.quartic_excess
/--
info: 'NullPenrose.FiniteInequality.Wcorr_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.Wcorr_ge
/--
info: 'NullPenrose.FiniteInequality.tau_one_third_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.FiniteInequality.tau_one_third_sharp
/-! ### `NullPenrose/Fit/Domain.lean` -/

/--
info: 'NullPenrose.Fit.mem_Ostar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.mem_Ostar
/--
info: 'NullPenrose.Fit.mem_OstarLe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.mem_OstarLe
/--
info: 'NullPenrose.Fit.isOpen_Ostar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.isOpen_Ostar
/--
info: 'NullPenrose.Fit.isClosed_OstarLe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.isClosed_OstarLe
/--
info: 'NullPenrose.Fit.Ostar_subset_OstarLe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.Ostar_subset_OstarLe
/--
info: 'NullPenrose.Fit.closure_Ostar_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.closure_Ostar_subset
/--
info: 'NullPenrose.Fit.convex_Ostar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.convex_Ostar
/--
info: 'NullPenrose.Fit.isBounded_Ostar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.isBounded_Ostar
/--
info: 'NullPenrose.Fit.seed_mem_Ostar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.seed_mem_Ostar
/--
info: 'NullPenrose.Fit.mem_frontier_Ostar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.mem_frontier_Ostar
/--
info: 'NullPenrose.Fit.exists_fixedPoint_of_apriori' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.exists_fixedPoint_of_apriori
/--
info: 'NullPenrose.Fit.continuous_toyHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.continuous_toyHom
/--
info: 'NullPenrose.Fit.toyHom_one_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.toyHom_one_ne
/--
info: 'NullPenrose.Fit.toyHom_exists_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.toyHom_exists_fixedPoint
/-! ### `NullPenrose/Fit/Homotopy.lean` -/

/--
info: 'NullPenrose.Fit.norm_toLp_nVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.norm_toLp_nVec
/--
info: 'NullPenrose.Fit.continuous_skyPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.continuous_skyPt
/--
info: 'NullPenrose.Fit.skyPt_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.skyPt_coe
/--
info: 'NullPenrose.Fit.integrable_comp_skyPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.integrable_comp_skyPt
/--
info: 'NullPenrose.Fit.avg_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.avg_add
/--
info: 'NullPenrose.Fit.avg_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.avg_smul
/--
info: 'NullPenrose.Fit.avg_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.avg_sub
/--
info: 'NullPenrose.Fit.avg_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.avg_const
/--
info: 'NullPenrose.Fit.avg_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.avg_mono
/--
info: 'NullPenrose.Fit.abs_avg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.abs_avg_le
/--
info: 'NullPenrose.Fit.avg_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.avg_le_of_le
/--
info: 'NullPenrose.Fit.le_avg_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.le_avg_of_le
/--
info: 'NullPenrose.Fit.continuous_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.continuous_avg
/--
info: 'NullPenrose.Fit.FitData.aC_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.aC_pos
/--
info: 'NullPenrose.Fit.FitData.dC_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.dC_nonneg
/--
info: 'NullPenrose.Fit.FitData.dC_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.dC_le_norm
/--
info: 'NullPenrose.Fit.FitData.dC_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.dC_le
/--
info: 'NullPenrose.Fit.FitData.subcrit_clamp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.subcrit_clamp
/--
info: 'NullPenrose.Fit.FitData.mem_Sub2_clamp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.mem_Sub2_clamp
/--
info: 'NullPenrose.Fit.FitData.continuous_clamp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.continuous_clamp
/--
info: 'NullPenrose.Fit.FitData.aC_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.aC_eq
/--
info: 'NullPenrose.Fit.FitData.dC_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.dC_eq
/--
info: 'NullPenrose.Fit.FitData.continuous_cK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.continuous_cK
/--
info: 'NullPenrose.Fit.FitData.continuous_LK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.continuous_LK
/--
info: 'NullPenrose.Fit.FitData.continuous_TK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.continuous_TK
/--
info: 'NullPenrose.Fit.FitData.LK_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.LK_pos
/--
info: 'NullPenrose.Fit.FitData.inv_LK_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.inv_LK_le
/--
info: 'NullPenrose.Fit.FitData.cK_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.cK_le
/--
info: 'NullPenrose.Fit.FitData.continuous_ut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.continuous_ut
/--
info: 'NullPenrose.Fit.FitData.abs_ut_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.abs_ut_le
/--
info: 'NullPenrose.Fit.FitData.continuous_evalPar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.continuous_evalPar
/--
info: 'NullPenrose.Fit.FitData.continuous_Tpt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.continuous_Tpt
/--
info: 'NullPenrose.Fit.FitData.continuous_Lpt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.continuous_Lpt
/--
info: 'NullPenrose.Fit.FitData.continuous_cpt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.continuous_cpt
/--
info: 'NullPenrose.Fit.FitData.Lpt_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.Lpt_pos
/--
info: 'NullPenrose.Fit.FitData.continuous_QTpt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.continuous_QTpt
/--
info: 'NullPenrose.Fit.FitData.continuous_ILpt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.continuous_ILpt
/--
info: 'NullPenrose.Fit.FitData.QTc_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.QTc_apply
/--
info: 'NullPenrose.Fit.FitData.ILc_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.ILc_apply
/--
info: 'NullPenrose.Fit.FitData.Cc_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.Cc_apply
/--
info: 'NullPenrose.Fit.FitData.avg_ILc_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.avg_ILc_pos
/--
info: 'NullPenrose.Fit.FitData.continuous_zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.continuous_zeta
/--
info: 'NullPenrose.Fit.FitData.zeta_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.zeta_mul
/--
info: 'NullPenrose.Fit.FitData.continuous_Spt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.continuous_Spt
/--
info: 'NullPenrose.Fit.FitData.Sc_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.Sc_apply
/--
info: 'NullPenrose.Fit.FitData.avg_Sc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.avg_Sc
/--
info: 'NullPenrose.Fit.FitData.continuous_uncurry_Hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.continuous_uncurry_Hom
/--
info: 'NullPenrose.Fit.FitData.isCompact_ArgBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.isCompact_ArgBox
/--
info: 'NullPenrose.Fit.FitData.arg_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.arg_mem
/--
info: 'NullPenrose.Fit.FitData.exists_kernel_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.exists_kernel_bounds
/--
info: 'NullPenrose.Fit.FitData.exists_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.exists_bounds
/--
info: 'NullPenrose.Fit.FitData.mem_ParBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.mem_ParBox
/--
info: 'NullPenrose.Fit.FitData.exists_compact_Hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.exists_compact_Hom
/--
info: 'NullPenrose.Fit.FitData.Tpt_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.Tpt_seed
/--
info: 'NullPenrose.Fit.FitData.Hom_zero_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.Hom_zero_seed
/--
info: 'NullPenrose.Fit.FitData.hasFDerivAt_zero_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.hasFDerivAt_zero_of_sq
/--
info: 'NullPenrose.Fit.FitData.seed_remainder_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.seed_remainder_bound
/--
info: 'NullPenrose.Fit.FitData.hasFDerivAt_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.hasFDerivAt_seed
/--
info: 'NullPenrose.Fit.FitData.clamp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.clamp_eq
/--
info: 'NullPenrose.Fit.FitData.subcrit_of_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.subcrit_of_closure
/--
info: 'NullPenrose.Fit.FitData.ub_le_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.ub_le_of_fixed
/--
info: 'NullPenrose.Fit.FitData.fixed_point_eqs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.FitData.fixed_point_eqs
/-! ### `NullPenrose/Fit/Kernels.lean` -/

/--
info: 'NullPenrose.Fit.Q_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.Q_abs
/--
info: 'NullPenrose.Fit.D_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.D_abs
/--
info: 'NullPenrose.Fit.travel_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.travel_abs
/--
info: 'NullPenrose.Fit.lDens_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.lDens_abs
/--
info: 'NullPenrose.Fit.lker_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.lker_abs
/--
info: 'NullPenrose.Fit.Kker_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.Kker_abs
/--
info: 'NullPenrose.Fit.Lker_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.Lker_abs
/--
info: 'NullPenrose.Fit.intercept_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.intercept_abs
/--
info: 'NullPenrose.Fit.T0plus_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.T0plus_abs
/--
info: 'NullPenrose.Fit.dc_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.dc_eq_mul
/--
info: 'NullPenrose.Fit.f_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.f_scale
/--
info: 'NullPenrose.Fit.Q_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.Q_scale
/--
info: 'NullPenrose.Fit.D_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.D_scale
/--
info: 'NullPenrose.Fit.k_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.k_scale
/--
info: 'NullPenrose.Fit.lDens_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.lDens_scale
/--
info: 'NullPenrose.Fit.travel_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.travel_scale
/--
info: 'NullPenrose.Fit.lker_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.lker_scale
/--
info: 'NullPenrose.Fit.Kker_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.Kker_scale
/--
info: 'NullPenrose.Fit.intercept_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.intercept_scale
/--
info: 'NullPenrose.Fit.Lker_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.Lker_scale
/--
info: 'NullPenrose.Fit.T0plus_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.T0plus_scale
/--
info: 'NullPenrose.Fit.isOpen_U1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.isOpen_U1
/--
info: 'NullPenrose.Fit.subcrit_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.subcrit_abs
/--
info: 'NullPenrose.Fit.sq_lt_dc_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.sq_lt_dc_one
/--
info: 'NullPenrose.Fit.intercept_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.intercept_one_eq
/--
info: 'NullPenrose.Fit.Lker_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.Lker_one_eq
/--
info: 'NullPenrose.Fit.continuousOn_chiK_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.continuousOn_chiK_sq
/--
info: 'NullPenrose.Fit.continuousOn_chiK'_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.continuousOn_chiK'_sq
/--
info: 'NullPenrose.Fit.continuousOn_intercept_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.continuousOn_intercept_one
/--
info: 'NullPenrose.Fit.continuousOn_Lker_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.continuousOn_Lker_one
/--
info: 'NullPenrose.Fit.T0plus_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.T0plus_one_eq
/--
info: 'NullPenrose.Fit.Δc_one_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.Δc_one_anti
/--
info: 'NullPenrose.Fit.continuousAt_D_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.continuousAt_D_one
/--
info: 'NullPenrose.Fit.continuousAt_travel_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.continuousAt_travel_one
/--
info: 'NullPenrose.Fit.continuousAt_lker_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.continuousAt_lker_one
/--
info: 'NullPenrose.Fit.continuousAt_tInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.continuousAt_tInt
/--
info: 'NullPenrose.Fit.abs_tInt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.abs_tInt_le
/--
info: 'NullPenrose.Fit.continuousOn_tInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.continuousOn_tInt
/--
info: 'NullPenrose.Fit.continuousAt_T0plus_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.continuousAt_T0plus_one
/--
info: 'NullPenrose.Fit.isOpen_Sub2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.isOpen_Sub2
/--
info: 'NullPenrose.Fit.div_mem_U1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.div_mem_U1
/--
info: 'NullPenrose.Fit.continuousOn_intercept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.continuousOn_intercept
/--
info: 'NullPenrose.Fit.continuousOn_Lker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.continuousOn_Lker
/--
info: 'NullPenrose.Fit.continuousOn_T0plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.continuousOn_T0plus
/-! ### `NullPenrose/Fit/MomentIdentity.lean` -/

/--
info: 'NullPenrose.Fit.D_sqrt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.D_sqrt_eq
/--
info: 'NullPenrose.Fit.travel_sqrt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.travel_sqrt_eq
/--
info: 'NullPenrose.Fit.Kray_eq_Kker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.Kray_eq_Kker
/--
info: 'NullPenrose.Fit.integral_roundMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.integral_roundMoment
/--
info: 'NullPenrose.Fit.plus_Tm_roundRay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Fit.plus_Tm_roundRay
/-! ### `NullPenrose/GeneralCoframeReduction.lean` -/

/--
info: 'NullPenrose.GeneralCoframeReduction.plus_ofPM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.plus_ofPM
/--
info: 'NullPenrose.GeneralCoframeReduction.minus_ofPM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.minus_ofPM
/--
info: 'NullPenrose.GeneralCoframeReduction.symTF_Lamb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.symTF_Lamb
/--
info: 'NullPenrose.GeneralCoframeReduction.kernel_matrix_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.kernel_matrix_identity
/--
info: 'NullPenrose.GeneralCoframeReduction.Lamb_adapted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.Lamb_adapted
/--
info: 'NullPenrose.GeneralCoframeReduction.Kmat_adapted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.Kmat_adapted
/--
info: 'NullPenrose.GeneralCoframeReduction.hasDerivAt_glp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.hasDerivAt_glp
/--
info: 'NullPenrose.GeneralCoframeReduction.hasDerivAt_gl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.hasDerivAt_gl
/--
info: 'NullPenrose.GeneralCoframeReduction.hasDerivAt_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.hasDerivAt_re
/--
info: 'NullPenrose.GeneralCoframeReduction.hasDerivAt_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.hasDerivAt_conj
/--
info: 'NullPenrose.GeneralCoframeReduction.hasDerivAt_fg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.hasDerivAt_fg
/--
info: 'NullPenrose.GeneralCoframeReduction.hasDerivAt_ramp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.hasDerivAt_ramp
/--
info: 'NullPenrose.GeneralCoframeReduction.continuousOn_kz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.continuousOn_kz
/--
info: 'NullPenrose.GeneralCoframeReduction.continuousOn_κ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.continuousOn_κ
/--
info: 'NullPenrose.GeneralCoframeReduction.continuousOn_fg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.continuousOn_fg
/--
info: 'NullPenrose.GeneralCoframeReduction.continuousOn_ramp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.continuousOn_ramp
/--
info: 'NullPenrose.GeneralCoframeReduction.κ_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.κ_nonneg
/--
info: 'NullPenrose.GeneralCoframeReduction.κ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.κ_le
/--
info: 'NullPenrose.GeneralCoframeReduction.kz_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.kz_le
/--
info: 'NullPenrose.GeneralCoframeReduction.Wg_mul_κ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.Wg_mul_κ
/--
info: 'NullPenrose.GeneralCoframeReduction.Wg_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.Wg_eq
/--
info: 'NullPenrose.GeneralCoframeReduction.continuousOn_Wg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.continuousOn_Wg
/--
info: 'NullPenrose.GeneralCoframeReduction.κ_le_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.κ_le_s
/--
info: 'NullPenrose.GeneralCoframeReduction.integrableOn_of_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.integrableOn_of_norm_le
/--
info: 'NullPenrose.GeneralCoframeReduction.integral_κ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.integral_κ
/--
info: 'NullPenrose.GeneralCoframeReduction.integral_kz_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.integral_kz_lin
/--
info: 'NullPenrose.GeneralCoframeReduction.continuousOn_kx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.continuousOn_kx
/--
info: 'NullPenrose.GeneralCoframeReduction.intervalIntegrable_kx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.intervalIntegrable_kx
/--
info: 'NullPenrose.GeneralCoframeReduction.hasDerivAt_Imom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.hasDerivAt_Imom
/--
info: 'NullPenrose.GeneralCoframeReduction.continuousOn_Imom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.continuousOn_Imom
/--
info: 'NullPenrose.GeneralCoframeReduction.Imom_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.Imom_zero
/--
info: 'NullPenrose.GeneralCoframeReduction.qf_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.qf_zero
/--
info: 'NullPenrose.GeneralCoframeReduction.continuousOn_qf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.continuousOn_qf
/--
info: 'NullPenrose.GeneralCoframeReduction.hasDerivAt_qf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.hasDerivAt_qf
/--
info: 'NullPenrose.GeneralCoframeReduction.integrableOn_Ioi_of_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.integrableOn_Ioi_of_Icc
/--
info: 'NullPenrose.GeneralCoframeReduction.intervalIntegrable_of_integrableOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.intervalIntegrable_of_integrableOn
/--
info: 'NullPenrose.GeneralCoframeReduction.hasDerivAt_tail_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.hasDerivAt_tail_lin
/--
info: 'NullPenrose.GeneralCoframeReduction.re_conj_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.re_conj_mul_self
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_α' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_α
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.α₁_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.α₁_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_α₁_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_α₁_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_β' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_β
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_β_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_β_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_β₁_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_β₁_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_β'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_β'
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.β_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.β_T
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.α_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.α_T
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.ρ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.ρ_pos
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.α_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.α_ne
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.ρ_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.ρ_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_ρ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_ρ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.exists_bound_α' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.exists_bound_α
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.exists_bound_β' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.exists_bound_β
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_kα' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_kα
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.kβ_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.kβ_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_kβ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_kβ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_Imom_α' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_Imom_α
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.Imom_β_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.Imom_β_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.Ψα_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.Ψα_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.Ψβ_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.Ψβ_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_Ψα' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_Ψα
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_Ψβ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_Ψβ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.exists_bound_Ψα' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.exists_bound_Ψα
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.exists_bound_Ψβ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.exists_bound_Ψβ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_qα' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_qα
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_qβ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_qβ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_qα' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_qα
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_qβ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_qβ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.qα_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.qα_zero
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.qβ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.qβ_zero
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_fg_α' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_fg_α
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_qα' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_qα
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.qβ_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.qβ_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.exists_bound_qα' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.exists_bound_qα
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_gB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_gB
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_radX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_radX
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_QA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_QA
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_QB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_QB
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.QB_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.QB_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_QA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_QA
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_QB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_QB
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.radXβ_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.radXβ_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_radXβ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_radXβ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.intervalIntegrable_radXα' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.intervalIntegrable_radXα
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integral_radXα' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integral_radXα
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integral_radXβ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integral_radXβ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_ends
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_PpSeq_green' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_PpSeq_green
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.Ppoly_green' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.Ppoly_green
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Bgen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Bgen
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.P_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.P_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.Bf_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.Bf_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.Bf_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.Bf_zero
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_ββ₁' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_ββ₁
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_P
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_Bf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_Bf
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_frjI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_frjI
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Bf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Bf
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_ends_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_ends_first
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_PpSeq_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_PpSeq_first
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.Ppoly_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.Ppoly_first
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.r_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.r_pos
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.r_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.r_sq
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.r_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.r_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.r₁_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.r₁_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_r
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_r₁' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_r₁
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.ϖ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.ϖ_eq
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.ϖ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.ϖ_pos
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.ϖ_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.ϖ_le_one
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.ρ_eq_ϖ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.ρ_eq_ϖ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.μ_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.μ_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.μ₁_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.μ₁_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.ϖ_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.ϖ_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_μ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_μ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_ϖ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_ϖ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_μ₁' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_μ₁
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_μ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_μ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.normSq_μ_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.normSq_μ_lt
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Pgen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Pgen
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.second_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.second_off
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_P
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_ρ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_ρ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_r
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_r₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_r₁
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.key_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.key_shear
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.focus_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.focus_identity
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.focus_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.focus_off
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.slots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.slots
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_H0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_H0
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_H0d' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_H0d
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_H0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_H0
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_H0d' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_H0d
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integral_tail_kα' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integral_tail_kα
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.Tα_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.Tα_split
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.moment_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.moment_alpha
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.moment_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.moment_beta
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_mean_flux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_mean_flux
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Ψα_gen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Ψα_gen
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Ψβ_in' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Ψβ_in
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Φ1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Φ1
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.QMZ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.QMZ_eq
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_μq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_μq
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Φ2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Φ2
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Φ12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Φ12
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.norm_μ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.norm_μ_le
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.exists_bound_μ₁' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.exists_bound_μ₁
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.exists_bound_wm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.exists_bound_wm
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.exists_bound_wz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.exists_bound_wz
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_wm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_wm
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_wz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_wz
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.wm_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.wm_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_QMZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_QMZ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_QM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_QM
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_vhat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_vhat
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_jx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_jx
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_jx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_jx
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.cross_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.cross_core
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_vhat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_vhat
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Yc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_Yc
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.lhs_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.lhs_eq
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_pflux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_pflux
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.bulkJ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.bulkJ_eq
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.bulkJ_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.bulkJ_nonneg
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.bulkNM_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.bulkNM_nonneg
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.pflux_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.pflux_zero
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_vhat_Ioi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_vhat_Ioi
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_Yc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_Yc
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.pflux_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.pflux_eq
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_pflux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_pflux
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_pflux_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_pflux_zero
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_pflux_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.tendsto_pflux_atTop
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_QM_in' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousOn_QM_in
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.QM_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.QM_tail
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_QAM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_QAM
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.continuousAt_QAM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.continuousAt_QAM
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_primQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.hasDerivAt_primQ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.picone_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.picone_core
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_κΨβ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_κΨβ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integral_κΨβ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integral_κΨβ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integral_κ_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integral_κ_shift
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.QZ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.QZ_eq
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_QZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_QZ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_PJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.integrableOn_PJ
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.dir_Qvhat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.dir_Qvhat
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.dir_Qz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.dir_Qz
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.dir_Qv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.dir_Qv
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.green_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.green_ray
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.dir_frj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.dir_frj
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.first_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.first_ray
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.cross_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.cross_ray
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.picone_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.picone_ray
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearRay.PicBulk_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearRay.PicBulk_nonneg
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.Cm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.Cm_nonneg
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.ri_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.ri_sq
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.aC_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.aC_sq
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.mean_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.mean_u
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.int_ri2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.int_ri2
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.int_p0'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.int_p0'
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.Qvhat_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.Qvhat_eq
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.integrand_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.integrand_ray
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.first_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.first_sky
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.squaresHyp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.squaresHyp
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.thm_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.thm_squares
/--
info: 'NullPenrose.GeneralCoframeReduction.ShearCone.energy_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.ShearCone.energy_ge
/--
info: 'NullPenrose.GeneralCoframeReduction.integral_κ_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.integral_κ_one
/--
info: 'NullPenrose.GeneralCoframeReduction.wRay_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.wRay_T
/--
info: 'NullPenrose.GeneralCoframeReduction.wRay_α' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.wRay_α
/--
info: 'NullPenrose.GeneralCoframeReduction.wRay_α₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.wRay_α₁
/--
info: 'NullPenrose.GeneralCoframeReduction.wRay_β' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.wRay_β
/--
info: 'NullPenrose.GeneralCoframeReduction.wRay_β₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.wRay_β₁
/--
info: 'NullPenrose.GeneralCoframeReduction.wRay_Ψβ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.wRay_Ψβ
/--
info: 'NullPenrose.GeneralCoframeReduction.wRay_μ₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.wRay_μ₁
/--
info: 'NullPenrose.GeneralCoframeReduction.wRay_Tβ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.wRay_Tβ
/--
info: 'NullPenrose.GeneralCoframeReduction.wRay_QB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.wRay_QB
/--
info: 'NullPenrose.GeneralCoframeReduction.wRay_Qz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.wRay_Qz
/--
info: 'NullPenrose.GeneralCoframeReduction.wRay_ρ0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.wRay_ρ0
/--
info: 'NullPenrose.GeneralCoframeReduction.wCone_aC_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.wCone_aC_sq
/--
info: 'NullPenrose.GeneralCoframeReduction.wCone_Estar2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.wCone_Estar2
/--
info: 'NullPenrose.GeneralCoframeReduction.exists_shearCone_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.GeneralCoframeReduction.exists_shearCone_strict
/-! ### `NullPenrose/Green.lean` -/

/--
info: 'NullPenrose.Green.g_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.g_pos
/--
info: 'NullPenrose.Green.hasDerivAt_V' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.hasDerivAt_V
/--
info: 'NullPenrose.Green.hasDerivAt_V_div_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.hasDerivAt_V_div_g
/--
info: 'NullPenrose.Green.hasDerivAt_V₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.hasDerivAt_V₁
/--
info: 'NullPenrose.Green.D2_V' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.D2_V
/--
info: 'NullPenrose.Green.flux_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.flux_eq
/--
info: 'NullPenrose.Green.hasDerivAt_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.hasDerivAt_flux
/--
info: 'NullPenrose.Green.Q_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.Q_orthogonal
/--
info: 'NullPenrose.Green.hasDerivAt_H0_div_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.hasDerivAt_H0_div_g
/--
info: 'NullPenrose.Green.Q_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.Q_capacity
/--
info: 'NullPenrose.Green.kernel_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.kernel_symm
/--
info: 'NullPenrose.Green.kernel_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.kernel_zero_left
/--
info: 'NullPenrose.Green.kernel_L_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.kernel_L_left
/--
info: 'NullPenrose.Green.kernel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.kernel_nonneg
/--
info: 'NullPenrose.Green.greenSol_eq_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.greenSol_eq_split
/--
info: 'NullPenrose.Green.hasDerivAt_greenSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.hasDerivAt_greenSplit
/--
info: 'NullPenrose.Green.hasDerivAt_greenDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.hasDerivAt_greenDeriv
/--
info: 'NullPenrose.Green.greenSplit_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Green.greenSplit_boundary
/-! ### `NullPenrose/Lemma10Uniformity.lean` -/

/--
info: 'NullPenrose.Lemma10Uniformity.ΔZ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.ΔZ_pos
/--
info: 'NullPenrose.Lemma10Uniformity.delta_max_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.delta_max_ge
/--
info: 'NullPenrose.Lemma10Uniformity.Δc_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.Δc_anti
/--
info: 'NullPenrose.Lemma10Uniformity.ubar_le_of_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.ubar_le_of_fit
/--
info: 'NullPenrose.Lemma10Uniformity.a_le_amax_of_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.a_le_amax_of_fit
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.zeta_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.zeta_le
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.ubar_le_a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.ubar_le_a
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.a_le_amax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.a_le_amax
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.Δ_max_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.Δ_max_ge
/--
info: 'NullPenrose.Lemma10Uniformity.RawFitData.confinement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.RawFitData.confinement
/--
info: 'NullPenrose.Lemma10Uniformity.Astar_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.Astar_pos
/--
info: 'NullPenrose.Lemma10Uniformity.Zstar_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.Zstar_pos
/--
info: 'NullPenrose.Lemma10Uniformity.deltaStar_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.deltaStar_pos
/--
info: 'NullPenrose.Lemma10Uniformity.fixed_point_apriori_of_crit2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.fixed_point_apriori_of_crit2
/--
info: 'NullPenrose.Lemma10Uniformity.fixed_point_apriori_from_raw_crit2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.fixed_point_apriori_from_raw_crit2
/--
info: 'NullPenrose.Lemma10Uniformity.fixed_point_apriori_from_coframe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.fixed_point_apriori_from_coframe
/--
info: 'NullPenrose.Lemma10Uniformity.fixed_point_apriori_from_coframe_M2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.fixed_point_apriori_from_coframe_M2
/--
info: 'NullPenrose.DelayAndDegree.Moment.continuousOn_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.Moment.continuousOn_k
/--
info: 'NullPenrose.DelayAndDegree.Moment.continuousOn_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.Moment.continuousOn_D
/--
info: 'NullPenrose.DelayAndDegree.Moment.continuousOn_travel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.Moment.continuousOn_travel
/--
info: 'NullPenrose.DelayAndDegree.Moment.continuousOn_Kker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.DelayAndDegree.Moment.continuousOn_Kker
/--
info: 'NullPenrose.Lemma10Uniformity.crit2_moment_bounds_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.crit2_moment_bounds_measurable
/--
info: 'NullPenrose.Lemma10Uniformity.crit2_moment_bounds_measurable_M2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Lemma10Uniformity.crit2_moment_bounds_measurable_M2
/-! ### `NullPenrose/Matrix2x2.lean` -/

/--
info: 'NullPenrose.Matrix2x2.frob_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.frob_apply
/--
info: 'NullPenrose.Matrix2x2.toC_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.toC_mulVec
/--
info: 'NullPenrose.Matrix2x2.det_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.det_eq
/--
info: 'NullPenrose.Matrix2x2.plus_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.plus_mul
/--
info: 'NullPenrose.Matrix2x2.minus_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.minus_mul
/--
info: 'NullPenrose.Matrix2x2.plus_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.plus_smul
/--
info: 'NullPenrose.Matrix2x2.minus_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.minus_smul
/--
info: 'NullPenrose.Matrix2x2.plus_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.plus_add
/--
info: 'NullPenrose.Matrix2x2.minus_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.minus_add
/--
info: 'NullPenrose.Matrix2x2.plus_conj_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.plus_conj_rot
/--
info: 'NullPenrose.Matrix2x2.cof_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.cof_add
/--
info: 'NullPenrose.Matrix2x2.cof_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.cof_smul
/--
info: 'NullPenrose.Matrix2x2.frob_cof_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.frob_cof_self
/--
info: 'NullPenrose.Matrix2x2.frob_cof_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.frob_cof_comm
/--
info: 'NullPenrose.Matrix2x2.cof_mul_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.cof_mul_transpose
/--
info: 'NullPenrose.Matrix2x2.hasDerivAt_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.hasDerivAt_det
/--
info: 'NullPenrose.Matrix2x2.hasDerivAt_det_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.hasDerivAt_det_second
/--
info: 'NullPenrose.Matrix2x2.J_mul_mul_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.J_mul_mul_J
/--
info: 'NullPenrose.Matrix2x2.plus_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.plus_eq_zero
/--
info: 'NullPenrose.Matrix2x2.SymTF.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.SymTF.smul
/--
info: 'NullPenrose.Matrix2x2.seam_jump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.seam_jump
/--
info: 'NullPenrose.Matrix2x2.seam_jump_general' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.seam_jump_general
/--
info: 'NullPenrose.Matrix2x2.no_atom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.no_atom
/--
info: 'NullPenrose.Matrix2x2.plus_symTF_mul_conformal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.plus_symTF_mul_conformal
/--
info: 'NullPenrose.Matrix2x2.plus_of_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.plus_of_symm
/--
info: 'NullPenrose.Matrix2x2.slots_A0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.slots_A0
/--
info: 'NullPenrose.Matrix2x2.shearSq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.shearSq_eq
/--
info: 'NullPenrose.Matrix2x2.slots_sigma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.slots_sigma
/--
info: 'NullPenrose.Matrix2x2.hasDerivAt_mu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Matrix2x2.hasDerivAt_mu
/-! ### `NullPenrose/NonzeroImpactAndBalance.lean` -/

/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_travel_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_travel_comp
/--
info: 'NullPenrose.NonzeroImpactAndBalance.travel_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.travel_comp
/--
info: 'NullPenrose.NonzeroImpactAndBalance.sqrtΔ_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.sqrtΔ_mul_le
/--
info: 'NullPenrose.NonzeroImpactAndBalance.sqrtΔ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.sqrtΔ_pos
/--
info: 'NullPenrose.NonzeroImpactAndBalance.sqrtΔ_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.sqrtΔ_le_one
/--
info: 'NullPenrose.NonzeroImpactAndBalance.R_ge_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.R_ge_lin
/--
info: 'NullPenrose.NonzeroImpactAndBalance.tendsto_R_atTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.tendsto_R_atTop
/--
info: 'NullPenrose.NonzeroImpactAndBalance.tendsto_R_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.tendsto_R_sub
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_lr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_lr
/--
info: 'NullPenrose.NonzeroImpactAndBalance.lr_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.lr_zero
/--
info: 'NullPenrose.NonzeroImpactAndBalance.lr_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.lr_nonneg
/--
info: 'NullPenrose.NonzeroImpactAndBalance.lr_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.lr_le
/--
info: 'NullPenrose.NonzeroImpactAndBalance.tendsto_lr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.tendsto_lr
/--
info: 'NullPenrose.NonzeroImpactAndBalance.continuousOn_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.continuousOn_R
/--
info: 'NullPenrose.NonzeroImpactAndBalance.tendsto_inv_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.tendsto_inv_R
/--
info: 'NullPenrose.NonzeroImpactAndBalance.tendsto_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.tendsto_f
/--
info: 'NullPenrose.NonzeroImpactAndBalance.tendsto_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.tendsto_D
/--
info: 'NullPenrose.NonzeroImpactAndBalance.tendsto_s_div_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.tendsto_s_div_R
/--
info: 'NullPenrose.NonzeroImpactAndBalance.tendsto_R_mul_D_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.tendsto_R_mul_D_sub
/--
info: 'NullPenrose.NonzeroImpactAndBalance.tendsto_k_mul_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.tendsto_k_mul_s
/--
info: 'NullPenrose.NonzeroImpactAndBalance.tendsto_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.tendsto_k
/--
info: 'NullPenrose.NonzeroImpactAndBalance.tendsto_f_s_div_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.tendsto_f_s_div_g
/--
info: 'NullPenrose.NonzeroImpactAndBalance.tendsto_f_div_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.tendsto_f_div_g
/--
info: 'NullPenrose.NonzeroImpactAndBalance.tendsto_g_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.tendsto_g_sub
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_H0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_H0
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_H0d' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_H0d
/--
info: 'NullPenrose.NonzeroImpactAndBalance.H0_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.H0_zero
/--
info: 'NullPenrose.NonzeroImpactAndBalance.f_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.f_self
/--
info: 'NullPenrose.NonzeroImpactAndBalance.H0d_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.H0d_zero
/--
info: 'NullPenrose.NonzeroImpactAndBalance.continuousOn_H0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.continuousOn_H0
/--
info: 'NullPenrose.NonzeroImpactAndBalance.continuousOn_H0d' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.continuousOn_H0d
/--
info: 'NullPenrose.NonzeroImpactAndBalance.H0_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.H0_nonneg
/--
info: 'NullPenrose.NonzeroImpactAndBalance.H0_le_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.H0_le_R
/--
info: 'NullPenrose.NonzeroImpactAndBalance.bb_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.bb_apply
/--
info: 'NullPenrose.NonzeroImpactAndBalance.Lamb_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.Lamb_apply
/--
info: 'NullPenrose.NonzeroImpactAndBalance.Kmat_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.Kmat_apply
/--
info: 'NullPenrose.NonzeroImpactAndBalance.mul_apply2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.mul_apply2
/--
info: 'NullPenrose.NonzeroImpactAndBalance.kernel_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.kernel_ray
/--
info: 'NullPenrose.NonzeroImpactAndBalance.kernel_ray_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.kernel_ray_apply
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.tail_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.tail_apply
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.continuousOn_E' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.continuousOn_E
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.nA_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.nA_nonneg
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.abs_A_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.abs_A_le
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.abs_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.abs_tail_le
/--
info: 'NullPenrose.NonzeroImpactAndBalance.inv_R_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.inv_R_le
/--
info: 'NullPenrose.NonzeroImpactAndBalance.lin_le_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.lin_le_R
/--
info: 'NullPenrose.NonzeroImpactAndBalance.le_R3_majorant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.le_R3_majorant
/--
info: 'NullPenrose.NonzeroImpactAndBalance.integrableOn_of_le_R3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.integrableOn_of_le_R3
/--
info: 'NullPenrose.NonzeroImpactAndBalance.abs_b_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.abs_b_le
/--
info: 'NullPenrose.NonzeroImpactAndBalance.abs_one_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.abs_one_apply_le
/--
info: 'NullPenrose.NonzeroImpactAndBalance.abs_Lamb_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.abs_Lamb_le
/--
info: 'NullPenrose.NonzeroImpactAndBalance.abs_kpr_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.abs_kpr_le
/--
info: 'NullPenrose.NonzeroImpactAndBalance.abs_Kmat_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.abs_Kmat_le
/--
info: 'NullPenrose.NonzeroImpactAndBalance.abs_mul_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.abs_mul_apply_le
/--
info: 'NullPenrose.NonzeroImpactAndBalance.continuousOn_Lamb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.continuousOn_Lamb
/--
info: 'NullPenrose.NonzeroImpactAndBalance.continuousOn_Kmat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.continuousOn_Kmat
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.continuousOn_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.continuousOn_mul
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.integrableOn_KE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.integrableOn_KE
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.integrableOn_H0LE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.integrableOn_H0LE
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.tendsto_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.tendsto_far
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.moment_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.moment_entry
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.moment
/--
info: 'NullPenrose.NonzeroImpactAndBalance.plus_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.plus_sub
/--
info: 'NullPenrose.NonzeroImpactAndBalance.plus_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.plus_one
/--
info: 'NullPenrose.NonzeroImpactAndBalance.mean_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.mean_flux
/--
info: 'NullPenrose.NonzeroImpactAndBalance.plus_Hframe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.plus_Hframe
/--
info: 'NullPenrose.NonzeroImpactAndBalance.sky_mean_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.sky_mean_flux
/--
info: 'NullPenrose.NonzeroImpactAndBalance.continuousOn_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.continuousOn_k
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_Ix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_Ix
/--
info: 'NullPenrose.NonzeroImpactAndBalance.Ix_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.Ix_zero
/--
info: 'NullPenrose.NonzeroImpactAndBalance.Vx_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.Vx_zero
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_Vx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_Vx
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_Vx_div_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_Vx_div_g
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_fluxV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_fluxV
/--
info: 'NullPenrose.NonzeroImpactAndBalance.fluxV_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.fluxV_eq
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_Vx₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_Vx₁
/--
info: 'NullPenrose.NonzeroImpactAndBalance.D2_Vx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.D2_Vx
/--
info: 'NullPenrose.NonzeroImpactAndBalance.cont_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.cont_f
/--
info: 'NullPenrose.NonzeroImpactAndBalance.cont_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.cont_g
/--
info: 'NullPenrose.NonzeroImpactAndBalance.cont_gp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.cont_gp
/--
info: 'NullPenrose.NonzeroImpactAndBalance.cont_lr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.cont_lr
/--
info: 'NullPenrose.NonzeroImpactAndBalance.cont_kp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.cont_kp
/--
info: 'NullPenrose.NonzeroImpactAndBalance.cont_lam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.cont_lam
/--
info: 'NullPenrose.NonzeroImpactAndBalance.cont_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.cont_U
/--
info: 'NullPenrose.NonzeroImpactAndBalance.cont_Kray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.cont_Kray
/--
info: 'NullPenrose.NonzeroImpactAndBalance.cont_Ix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.cont_Ix
/--
info: 'NullPenrose.NonzeroImpactAndBalance.cont_Vx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.cont_Vx
/--
info: 'NullPenrose.NonzeroImpactAndBalance.cont_Vx₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.cont_Vx₁
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.continuousOn_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.continuousOn_row
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.row_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.row_tail
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.integrableOn_kE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.integrableOn_kE
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.Tmom_adapted_row0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.Tmom_adapted_row0
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.tendsto_Vx_div_g' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.tendsto_Vx_div_g
/--
info: 'NullPenrose.NonzeroImpactAndBalance.contOn_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.contOn_wedge
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_Bk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_Bk
/--
info: 'NullPenrose.NonzeroImpactAndBalance.cont_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.cont_pieces
/--
info: 'NullPenrose.NonzeroImpactAndBalance.piece_ibp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.piece_ibp
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_erow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_erow
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.hasDerivAt_row_in' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.hasDerivAt_row_in
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.hasDerivAt_row₁_in' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.hasDerivAt_row₁_in
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.hasDerivAt_row_out' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.hasDerivAt_row_out
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.continuousOn_row₁' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.continuousOn_row₁
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.continuousOn_row₂' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.continuousOn_row₂
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BreakPath.wedge_two_piece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BreakPath.wedge_two_piece
/--
info: 'NullPenrose.NonzeroImpactAndBalance.cofT_mul_cof_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.cofT_mul_cof_apply
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_cof_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_cof_apply
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_rho_hinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_rho_hinv
/--
info: 'NullPenrose.NonzeroImpactAndBalance.rho_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.rho_identity
/--
info: 'NullPenrose.NonzeroImpactAndBalance.rho_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.rho_transport
/--
info: 'NullPenrose.NonzeroImpactAndBalance.transport_jump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.transport_jump
/--
info: 'NullPenrose.NonzeroImpactAndBalance.etaint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.etaint
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_pdx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_pdx
/--
info: 'NullPenrose.NonzeroImpactAndBalance.continuous_pdx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.continuous_pdx
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_param' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_param
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_moving' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_moving
/--
info: 'NullPenrose.NonzeroImpactAndBalance.moving_stokes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.moving_stokes
/--
info: 'NullPenrose.NonzeroImpactAndBalance.C2.slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.C2.slice
/--
info: 'NullPenrose.NonzeroImpactAndBalance.C2.outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.C2.outer
/--
info: 'NullPenrose.NonzeroImpactAndBalance.C3.slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.C3.slice
/--
info: 'NullPenrose.NonzeroImpactAndBalance.C2_moving' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.C2_moving
/--
info: 'NullPenrose.NonzeroImpactAndBalance.C2_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.C2_add
/--
info: 'NullPenrose.NonzeroImpactAndBalance.C2_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.C2_sub
/--
info: 'NullPenrose.NonzeroImpactAndBalance.I2_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.I2_add
/--
info: 'NullPenrose.NonzeroImpactAndBalance.I2_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.I2_const_mul
/--
info: 'NullPenrose.NonzeroImpactAndBalance.I2_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.I2_sub
/--
info: 'NullPenrose.NonzeroImpactAndBalance.I2_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.I2_congr
/--
info: 'NullPenrose.NonzeroImpactAndBalance.SkyFlux.I2_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.SkyFlux.I2_zero
/--
info: 'NullPenrose.NonzeroImpactAndBalance.SkyFlux.I2_ibp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.SkyFlux.I2_ibp
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_sin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_sin
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_R1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_R1
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.R1_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.R1_ne
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_inv_R1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_inv_R1
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.moving_curvature' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.moving_curvature
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C3_r2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C3_r2
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C3_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C3_mul
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C3_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C3_add
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_Xk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_Xk
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_Yw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_Yw
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_Wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_Wf
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C3_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C3_u
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_Cc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_Cc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_at0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_at0
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.cross_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.cross_int
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.step4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.step4
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.pointwise
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_Yw'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_Yw'
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_Xk'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_Xk'
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_R1sq_wk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_R1sq_wk
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.I2_bA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.I2_bA
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_K3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_K3
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_TK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_TK
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.I2_bB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.I2_bB
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.I2_bC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.I2_bC
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_uPg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_uPg
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_gradu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_gradu
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.I2_bD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.I2_bD
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_R1div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_R1div
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_gradR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_gradR
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.I2_bE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.I2_bE
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_LHS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_LHS
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_tail
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_RHS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_RHS
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_COS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_COS
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_bA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_bA
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_bB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_bB
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_bC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_bC
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_bD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_bD
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_bE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.C2_bE
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.skyProb_I2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.skyProb_I2
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.En2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.En2_eq
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.Estar2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.Estar2_eq
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.cosmo_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.cosmo_eq
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.balance
/--
info: 'NullPenrose.NonzeroImpactAndBalance.BalanceDatum.balance_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.BalanceDatum.balance_ge
/--
info: 'NullPenrose.NonzeroImpactAndBalance.sT_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.sT_pos
/--
info: 'NullPenrose.NonzeroImpactAndBalance.sT_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.sT_add
/--
info: 'NullPenrose.NonzeroImpactAndBalance.sR_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.sR_pos
/--
info: 'NullPenrose.NonzeroImpactAndBalance.sr_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.sr_pos
/--
info: 'NullPenrose.NonzeroImpactAndBalance.sr_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.sr_of_nonneg
/--
info: 'NullPenrose.NonzeroImpactAndBalance.sk2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.sk2_eq
/--
info: 'NullPenrose.NonzeroImpactAndBalance.C2_sR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.C2_sR
/--
info: 'NullPenrose.NonzeroImpactAndBalance.C3_sr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.C3_sr
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_sR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_sR
/--
info: 'NullPenrose.NonzeroImpactAndBalance.hasDerivAt_sPg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.hasDerivAt_sPg
/--
info: 'NullPenrose.NonzeroImpactAndBalance.skyFlux_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.skyFlux_zero
/--
info: 'NullPenrose.NonzeroImpactAndBalance.skyFlux_sPg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.skyFlux_sPg
/--
info: 'NullPenrose.NonzeroImpactAndBalance.skyFlux_sL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.skyFlux_sL
/--
info: 'NullPenrose.NonzeroImpactAndBalance.balance_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.balance_witness
/--
info: 'NullPenrose.NonzeroImpactAndBalance.one_lt_dc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.one_lt_dc
/--
info: 'NullPenrose.NonzeroImpactAndBalance.exists_ray_one_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.exists_ray_one_one
/--
info: 'NullPenrose.NonzeroImpactAndBalance.continuous_wE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.continuous_wE
/--
info: 'NullPenrose.NonzeroImpactAndBalance.wb_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.wb_sq
/--
info: 'NullPenrose.NonzeroImpactAndBalance.nonzero_impact_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactAndBalance.nonzero_impact_witness
/-! ### `NullPenrose/NonzeroImpactFull.lean` -/

/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.div_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.div_eq
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.divergence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.divergence
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.int_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.int_div
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.int_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.int_c
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.squaresHyp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.squaresHyp
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.squares
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.energy_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.energy_ge
/--
info: 'NullPenrose.NonzeroImpactFull.NonzeroImpactCone.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.NonzeroImpactCone.rigidity
/--
info: 'NullPenrose.NonzeroImpactFull.contDiff_rotb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.contDiff_rotb
/--
info: 'NullPenrose.NonzeroImpactFull.rotb_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.rotb_dot
/--
info: 'NullPenrose.NonzeroImpactFull.rotb_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.rotb_sq
/--
info: 'NullPenrose.NonzeroImpactFull.rotb_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.rotb_ne_zero
/--
info: 'NullPenrose.NonzeroImpactFull.rotb_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.rotb_sub
/--
info: 'NullPenrose.NonzeroImpactFull.rotRays_integrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.rotRays_integrand
/--
info: 'NullPenrose.NonzeroImpactFull.nonzero_impact_cone_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.nonzero_impact_cone_witness
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.tr_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.tr_H
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.int_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.int_u
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.cont_cS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.cont_cS
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.cross_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.cross_pt
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.cont_crossF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.cont_crossF
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.integral_crossF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.integral_crossF
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.squaresHyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.squaresHyp
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.squares' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.squares
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.energy_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.energy_ge
/--
info: 'NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactFull.SolvedNonzeroImpactCone.rigidity
/-! ### `NullPenrose/NonzeroImpactRay.lean` -/

/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_im
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_wedge
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_ii' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_ii
/--
info: 'NullPenrose.NonzeroImpactRay.exists_bound_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.exists_bound_of_tendsto
/--
info: 'NullPenrose.NonzeroImpactRay.integral_fg2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integral_fg2
/--
info: 'NullPenrose.NonzeroImpactRay.fg2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.fg2_nonneg
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_fg2_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_fg2_mul
/--
info: 'NullPenrose.NonzeroImpactRay.R_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.R_le
/--
info: 'NullPenrose.NonzeroImpactRay.abs_R_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.abs_R_sub_le
/--
info: 'NullPenrose.NonzeroImpactRay.cont_lamg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_lamg
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_Lam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_Lam
/--
info: 'NullPenrose.NonzeroImpactRay.Lam_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Lam_zero
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Lam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Lam
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_Bb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_Bb
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Bb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Bb
/--
info: 'NullPenrose.NonzeroImpactRay.Bb_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.Bb_zero
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_ofPM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_ofPM
/--
info: 'NullPenrose.NonzeroImpactRay.continuousOn_ofPM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.continuousOn_ofPM
/--
info: 'NullPenrose.NonzeroImpactRay.path_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.path_T
/--
info: 'NullPenrose.NonzeroImpactRay.hbv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hbv
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_row
/--
info: 'NullPenrose.NonzeroImpactRay.row₁_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.row₁_tail
/--
info: 'NullPenrose.NonzeroImpactRay.row_tail'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.row_tail'
/--
info: 'NullPenrose.NonzeroImpactRay.continuousOn_row₁_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.continuousOn_row₁_in
/--
info: 'NullPenrose.NonzeroImpactRay.intervalIntegrable_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.intervalIntegrable_pieces
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_pieces
/--
info: 'NullPenrose.NonzeroImpactRay.contIx_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.contIx_Ioi
/--
info: 'NullPenrose.NonzeroImpactRay.contLam_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.contLam_Ioi
/--
info: 'NullPenrose.NonzeroImpactRay.contVx_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.contVx_Ioi
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Qd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Qd
/--
info: 'NullPenrose.NonzeroImpactRay.cont_fluxV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_fluxV
/--
info: 'NullPenrose.NonzeroImpactRay.cont_Psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_Psi
/--
info: 'NullPenrose.NonzeroImpactRay.cont_fg2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_fg2
/--
info: 'NullPenrose.NonzeroImpactRay.continuousOn_x' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.continuousOn_x
/--
info: 'NullPenrose.NonzeroImpactRay.continuousOn_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.continuousOn_y
/--
info: 'NullPenrose.NonzeroImpactRay.qd_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.qd_tail
/--
info: 'NullPenrose.NonzeroImpactRay.wf_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.wf_tail
/--
info: 'NullPenrose.NonzeroImpactRay.hasDerivAt_bb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hasDerivAt_bb
/--
info: 'NullPenrose.NonzeroImpactRay.hT_Ici' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hT_Ici
/--
info: 'NullPenrose.NonzeroImpactRay.hT_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.hT_Ioi
/--
info: 'NullPenrose.NonzeroImpactRay.cont_qd_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_qd_in
/--
info: 'NullPenrose.NonzeroImpactRay.cont_qdT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_qdT
/--
info: 'NullPenrose.NonzeroImpactRay.cont_kc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_kc
/--
info: 'NullPenrose.NonzeroImpactRay.cont_wf_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_wf_in
/--
info: 'NullPenrose.NonzeroImpactRay.cont_wfT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.cont_wfT
/--
info: 'NullPenrose.NonzeroImpactRay.ii_qd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.ii_qd
/--
info: 'NullPenrose.NonzeroImpactRay.ii_kc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.ii_kc
/--
info: 'NullPenrose.NonzeroImpactRay.ii_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.ii_wf
/--
info: 'NullPenrose.NonzeroImpactRay.integral_qd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integral_qd
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_wedge
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_gp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_gp
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_far_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_far_count
/--
info: 'NullPenrose.NonzeroImpactRay.integrableOn_lamgy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.integrableOn_lamgy
/--
info: 'NullPenrose.NonzeroImpactRay.tendsto_Lam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.NonzeroImpactRay.tendsto_Lam
