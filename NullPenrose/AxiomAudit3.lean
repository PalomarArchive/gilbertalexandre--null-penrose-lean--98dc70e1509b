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
# Complete axiom audit (NullPenrose, shard 3/3)

Every exported `theorem` and `lemma` in this library is checked with `#guard_msgs in #print axioms`
to ensure it depends only on a subset of Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero custom axioms).
-/

public section

/-! ### `NullPenrose/SkyTransport.lean` -/

/--
info: 'NullPenrose.SkyTransport.integral_divZ_skyProb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.integral_divZ_skyProb
/--
info: 'NullPenrose.SkyTransport.ae_skyDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.ae_skyDomain
/--
info: 'NullPenrose.SkyTransport.integrable_prod_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.integrable_prod_of_bound
/--
info: 'NullPenrose.SkyTransport.sky_radial_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.sky_radial_swap
/--
info: 'NullPenrose.SkyTransport.exists_bound_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.exists_bound_sky
/--
info: 'NullPenrose.SkyTransport.skyDomain_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.skyDomain_nonempty
/--
info: 'NullPenrose.SkyTransport.exists_lower_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.exists_lower_sky
/--
info: 'NullPenrose.SkyTransport.exists_upper_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.exists_upper_sky
/--
info: 'NullPenrose.SkyTransport.integrand_ray_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.integrand_ray_eq
/--
info: 'NullPenrose.SkyTransport.int_integrand_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.int_integrand_of
/--
info: 'NullPenrose.SkyTransport.gradS_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.gradS_dot
/--
info: 'NullPenrose.SkyTransport.continuous_gradS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.continuous_gradS
/--
info: 'NullPenrose.SkyTransport.skyRay_isRound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.skyRay_isRound
/--
info: 'NullPenrose.SkyTransport.skyRay_a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.skyRay_a
/--
info: 'NullPenrose.SkyTransport.skyRay_d' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.skyRay_d
/--
info: 'NullPenrose.SkyTransport.skyRay_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.skyRay_R
/--
info: 'NullPenrose.SkyTransport.skyRay_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.skyRay_u
/--
info: 'NullPenrose.SkyTransport.skyRay_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.skyRay_H
/--
info: 'NullPenrose.SkyTransport.skyRay_r0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.skyRay_r0
/--
info: 'NullPenrose.SkyTransport.trace_Hadapt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.trace_Hadapt
/--
info: 'NullPenrose.SkyTransport.lin_integrand_skyRay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.lin_integrand_skyRay
/--
info: 'NullPenrose.SkyTransport.lin_skyRay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.lin_skyRay
/--
info: 'NullPenrose.SkyTransport.integrableOn_lin_skyRay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.integrableOn_lin_skyRay
/--
info: 'NullPenrose.SkyTransport.pairing_skyRay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.pairing_skyRay
/--
info: 'NullPenrose.SkyTransport.integrableOn_inv_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.integrableOn_inv_sq
/--
info: 'NullPenrose.SkyTransport.divZ_bound_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.divZ_bound_aux
/--
info: 'NullPenrose.SkyTransport.continuous_βS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.continuous_βS
/--
info: 'NullPenrose.SkyTransport.continuous_divZc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.continuous_divZc
/--
info: 'NullPenrose.SkyTransport.exists_divZ_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.exists_divZ_bound
/--
info: 'NullPenrose.SkyTransport.sky_pairing_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.sky_pairing_zero
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.hb1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.hb1
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.cont_un' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.cont_un
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.cont_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.cont_u
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.continuous_wv2c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.continuous_wv2c
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.int_Cflat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.int_Cflat
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.pairing
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.sky
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.int_Cmix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.int_Cmix
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.transport
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.int_ri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.int_ri
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.int_p0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.int_p0
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.energy_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.energy_ge
/--
info: 'NullPenrose.SkyTransport.RoundSkyCone.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SkyTransport.RoundSkyCone.rigidity
/-! ### `NullPenrose/SphereCalculus.lean` -/

/--
info: 'NullPenrose.SphereCalculus.dot3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.dot3
/--
info: 'NullPenrose.SphereCalculus.dot_self_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.dot_self_nonneg'
/--
info: 'NullPenrose.SphereCalculus.eq_zero_of_dot_self_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.eq_zero_of_dot_self_le
/--
info: 'NullPenrose.SphereCalculus.triple_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.triple_apply
/--
info: 'NullPenrose.SphereCalculus.triple_swap12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.triple_swap12
/--
info: 'NullPenrose.SphereCalculus.triple_swap23' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.triple_swap23
/--
info: 'NullPenrose.SphereCalculus.triple_swap13' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.triple_swap13
/--
info: 'NullPenrose.SphereCalculus.cramer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.cramer
/--
info: 'NullPenrose.SphereCalculus.triple_eq_zero_of_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.triple_eq_zero_of_orth
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_dot
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_triple
/--
info: 'NullPenrose.SphereCalculus.clm_apply3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.clm_apply3
/--
info: 'NullPenrose.SphereCalculus.clm_dot3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.clm_dot3
/--
info: 'NullPenrose.SphereCalculus.triple_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.triple_smul_left
/--
info: 'NullPenrose.SphereCalculus.triple_smul_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.triple_smul_mid
/--
info: 'NullPenrose.SphereCalculus.triple_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.triple_smul_right
/--
info: 'NullPenrose.SphereCalculus.triple_add_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.triple_add_mid
/--
info: 'NullPenrose.SphereCalculus.triple_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.triple_add_right
/--
info: 'NullPenrose.SphereCalculus.triple_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.triple_zero_right
/--
info: 'NullPenrose.SphereCalculus.cont_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.cont_triple
/--
info: 'NullPenrose.SphereCalculus.cross_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.cross_outer
/--
info: 'NullPenrose.SphereCalculus.Frame.hux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.hux
/--
info: 'NullPenrose.SphereCalculus.Frame.hvx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.hvx
/--
info: 'NullPenrose.SphereCalculus.Frame.hxx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.hxx
/--
info: 'NullPenrose.SphereCalculus.Frame.triple_uvx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.triple_uvx
/--
info: 'NullPenrose.SphereCalculus.Frame.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.complete
/--
info: 'NullPenrose.SphereCalculus.Frame.decomp_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.decomp_apply
/--
info: 'NullPenrose.SphereCalculus.Frame.decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.decomp
/--
info: 'NullPenrose.SphereCalculus.Frame.dot_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.dot_eq
/--
info: 'NullPenrose.SphereCalculus.Frame.triple_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.triple_eq
/--
info: 'NullPenrose.SphereCalculus.nVec_dot_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.nVec_dot_self
/--
info: 'NullPenrose.SphereCalculus.eθ_dot_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.eθ_dot_self
/--
info: 'NullPenrose.SphereCalculus.eφ_dot_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.eφ_dot_self
/--
info: 'NullPenrose.SphereCalculus.nVec_dot_eθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.nVec_dot_eθ
/--
info: 'NullPenrose.SphereCalculus.nVec_dot_eφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.nVec_dot_eφ
/--
info: 'NullPenrose.SphereCalculus.eθ_dot_eφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.eθ_dot_eφ
/--
info: 'NullPenrose.SphereCalculus.eθ_cross_eφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.eθ_cross_eφ
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_nVec_θ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_nVec_θ
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_nVec_φ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_nVec_φ
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_eθ_θ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_eθ_θ
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_eθ_φ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_eθ_φ
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_eφ_θ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_eφ_θ
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_eφ_φ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_eφ_φ
/--
info: 'NullPenrose.SphereCalculus.nVec_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.nVec_periodic
/--
info: 'NullPenrose.SphereCalculus.eθ_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.eθ_periodic
/--
info: 'NullPenrose.SphereCalculus.eφ_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.eφ_periodic
/--
info: 'NullPenrose.SphereCalculus.continuous_nVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_nVec
/--
info: 'NullPenrose.SphereCalculus.continuous_eθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_eθ
/--
info: 'NullPenrose.SphereCalculus.continuous_eφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_eφ
/--
info: 'NullPenrose.SphereCalculus.frameS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.frameS
/--
info: 'NullPenrose.SphereCalculus.exists_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.exists_frame
/--
info: 'NullPenrose.SphereCalculus.isCompact_skyDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.isCompact_skyDomain
/--
info: 'NullPenrose.SphereCalculus.measurableSet_skyDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.measurableSet_skyDomain
/--
info: 'NullPenrose.SphereCalculus.measurable_skyDens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.measurable_skyDens
/--
info: 'NullPenrose.SphereCalculus.skyDens_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.skyDens_coe
/--
info: 'NullPenrose.SphereCalculus.setIntegral_skyDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.setIntegral_skyDomain
/--
info: 'NullPenrose.SphereCalculus.integral_skyProb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.integral_skyProb
/--
info: 'NullPenrose.SphereCalculus.integral_sin_sky' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.integral_sin_sky
/--
info: 'NullPenrose.SphereCalculus.continuous_skyDens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_skyDens
/--
info: 'NullPenrose.SphereCalculus.integrable_skyProb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.integrable_skyProb
/--
info: 'NullPenrose.SphereCalculus.integrableOn_uIoc_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.integrableOn_uIoc_prod
/--
info: 'NullPenrose.SphereCalculus.continuous_inner_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_inner_integral
/--
info: 'NullPenrose.SphereCalculus.stokes_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.stokes_coord
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_comp_θ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_comp_θ
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_comp_φ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_comp_φ
/--
info: 'NullPenrose.SphereCalculus.continuous_fderiv_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_fderiv_frame
/--
info: 'NullPenrose.SphereCalculus.continuous_comp_nVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_comp_nVec
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_flux_θ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_flux_θ
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_flux_φ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_flux_φ
/--
info: 'NullPenrose.SphereCalculus.divergence_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.divergence_formula
/--
info: 'NullPenrose.SphereCalculus.stokes_div_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.stokes_div_coord
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_curlflux_θ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_curlflux_θ
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_curlflux_φ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_curlflux_φ
/--
info: 'NullPenrose.SphereCalculus.stokes_curl_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.stokes_curl_coord
/--
info: 'NullPenrose.SphereCalculus.continuous_divS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_divS
/--
info: 'NullPenrose.SphereCalculus.continuous_curlS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_curlS
/--
info: 'NullPenrose.SphereCalculus.integral_divS_skyProb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.integral_divS_skyProb
/--
info: 'NullPenrose.SphereCalculus.integral_curlS_skyProb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.integral_curlS_skyProb
/--
info: 'NullPenrose.SphereCalculus.gc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.gc_zero
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_gc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_gc
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_gc'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_gc'
/--
info: 'NullPenrose.SphereCalculus.gc_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.gc_unit
/--
info: 'NullPenrose.SphereCalculus.tangent_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.tangent_deriv
/--
info: 'NullPenrose.SphereCalculus.detS_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.detS_eq
/--
info: 'NullPenrose.SphereCalculus.divS_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.divS_eq
/--
info: 'NullPenrose.SphereCalculus.curlS_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.curlS_eq
/--
info: 'NullPenrose.SphereCalculus.Frame.lagrange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.lagrange
/--
info: 'NullPenrose.SphereCalculus.Frame.curvature' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.curvature
/--
info: 'NullPenrose.SphereCalculus.contDiff_one_of_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.contDiff_one_of_two
/--
info: 'NullPenrose.SphereCalculus.contDiff_fderiv_of_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.contDiff_fderiv_of_two
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_fderiv_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_fderiv_comp
/--
info: 'NullPenrose.SphereCalculus.fderiv2_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.fderiv2_symm
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_bn_θ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_bn_θ
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_bn_φ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_bn_φ
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_sqS_θ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_sqS_θ
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_sqS_φ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_sqS_φ
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_Bφ_θ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_Bφ_θ
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_Bθ_φ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_Bθ_φ
/--
info: 'NullPenrose.SphereCalculus.continuous_sqS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_sqS
/--
info: 'NullPenrose.SphereCalculus.continuous_Bθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_Bθ
/--
info: 'NullPenrose.SphereCalculus.continuous_Bφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_Bφ
/--
info: 'NullPenrose.SphereCalculus.continuous_fderiv2_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_fderiv2_frame
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_bochP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_bochP
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_bochQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_bochQ
/--
info: 'NullPenrose.SphereCalculus.bochner_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.bochner_pointwise
/--
info: 'NullPenrose.SphereCalculus.continuous_bochP'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_bochP'
/--
info: 'NullPenrose.SphereCalculus.continuous_bochQ'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_bochQ'
/--
info: 'NullPenrose.SphereCalculus.bochner_integral_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.bochner_integral_weighted
/--
info: 'NullPenrose.SphereCalculus.continuous_bochner_integrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_bochner_integrand
/--
info: 'NullPenrose.SphereCalculus.bochner_skyProb_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.bochner_skyProb_weighted
/--
info: 'NullPenrose.SphereCalculus.bochner_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.bochner_integral
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_lineT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_lineT
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_lineΘ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_lineΘ
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_lineΦ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_lineΦ
/--
info: 'NullPenrose.SphereCalculus.continuous_lineT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_lineT
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_curve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_curve
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_curve_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_curve_fderiv
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_tripleCurve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_tripleCurve
/--
info: 'NullPenrose.SphereCalculus.orth_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.orth_fderiv
/--
info: 'NullPenrose.SphereCalculus.fderiv2_symm'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.fderiv2_symm'
/--
info: 'NullPenrose.SphereCalculus.homotopy_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.homotopy_pointwise
/--
info: 'NullPenrose.SphereCalculus.homotopy_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.homotopy_identity
/--
info: 'NullPenrose.SphereCalculus.continuous_tripleDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_tripleDeriv
/--
info: 'NullPenrose.SphereCalculus.continuous_areaJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.continuous_areaJ
/--
info: 'NullPenrose.SphereCalculus.fderiv_eq_of_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.fderiv_eq_of_line
/--
info: 'NullPenrose.SphereCalculus.degree_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.degree_one
/-! ### `NullPenrose/SphereGreenOperator.lean` -/

/--
info: 'NullPenrose.SphereGreenOperator.skew_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.skew_self
/--
info: 'NullPenrose.SphereGreenOperator.divS_smul_skew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.divS_smul_skew
/--
info: 'NullPenrose.SphereGreenOperator.RotFamily.mem_S2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.RotFamily.mem_S2
/--
info: 'NullPenrose.SphereGreenOperator.RotFamily.nVec_mem_S2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.RotFamily.nVec_mem_S2
/--
info: 'NullPenrose.SphereGreenOperator.RotFamily.integral_fderiv_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.RotFamily.integral_fderiv_rot
/--
info: 'NullPenrose.SphereGreenOperator.RotFamily.ae_skyDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.RotFamily.ae_skyDomain
/--
info: 'NullPenrose.SphereGreenOperator.RotFamily.integral_comp_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.RotFamily.integral_comp_rot
/--
info: 'NullPenrose.SphereGreenOperator.continuous_rotYf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.continuous_rotYf
/--
info: 'NullPenrose.SphereGreenOperator.continuous_rotZf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.continuous_rotZf
/--
info: 'NullPenrose.SphereGreenOperator.rotY_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.rotY_apply
/--
info: 'NullPenrose.SphereGreenOperator.rotZ_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.rotZ_apply
/--
info: 'NullPenrose.SphereGreenOperator.genY_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.genY_apply
/--
info: 'NullPenrose.SphereGreenOperator.genZ_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.genZ_apply
/--
info: 'NullPenrose.SphereGreenOperator.rotY_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.rotY_hasDerivAt
/--
info: 'NullPenrose.SphereGreenOperator.rotZ_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.rotZ_hasDerivAt
/--
info: 'NullPenrose.SphereGreenOperator.rotY_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.rotY_dot
/--
info: 'NullPenrose.SphereGreenOperator.rotZ_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.rotZ_dot
/--
info: 'NullPenrose.SphereGreenOperator.genY_skew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.genY_skew
/--
info: 'NullPenrose.SphereGreenOperator.genZ_skew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.genZ_skew
/--
info: 'NullPenrose.SphereGreenOperator.rotY_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.rotY_zero
/--
info: 'NullPenrose.SphereGreenOperator.rotZ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.rotZ_zero
/--
info: 'NullPenrose.SphereGreenOperator.rotY_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.rotY_inv
/--
info: 'NullPenrose.SphereGreenOperator.rotZ_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.rotZ_inv
/--
info: 'NullPenrose.SphereGreenOperator.norm_toLp_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_toLp_eq_one
/--
info: 'NullPenrose.SphereGreenOperator.ofLp_dot_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.ofLp_dot_self
/--
info: 'NullPenrose.SphereGreenOperator.sphMap_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.sphMap_coe
/--
info: 'NullPenrose.SphereGreenOperator.continuous_sphMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.continuous_sphMap
/--
info: 'NullPenrose.SphereGreenOperator.integral_skyMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.integral_skyMeasure
/--
info: 'NullPenrose.SphereGreenOperator.c1Alg_separates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.c1Alg_separates
/--
info: 'NullPenrose.SphereGreenOperator.abs_integral_sky_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.abs_integral_sky_le
/--
info: 'NullPenrose.SphereGreenOperator.RotFamily.integral_sphMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.RotFamily.integral_sphMap
/--
info: 'NullPenrose.SphereGreenOperator.RotFamily.measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.RotFamily.measurePreserving
/--
info: 'NullPenrose.SphereGreenOperator.SkyRot.continuous_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.SkyRot.continuous_map
/--
info: 'NullPenrose.SphereGreenOperator.SkyRot.measurableEmbedding_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.SkyRot.measurableEmbedding_map
/--
info: 'NullPenrose.SphereGreenOperator.SkyRot.integral_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.SkyRot.integral_comp
/--
info: 'NullPenrose.SphereGreenOperator.SkyRot.integrable_comp_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.SkyRot.integrable_comp_iff
/--
info: 'NullPenrose.SphereGreenOperator.north_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.north_coe
/--
info: 'NullPenrose.SphereGreenOperator.exists_nVec_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.exists_nVec_eq
/--
info: 'NullPenrose.SphereGreenOperator.rotZ_rotY_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.rotZ_rotY_north
/--
info: 'NullPenrose.SphereGreenOperator.exists_skyRot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.exists_skyRot
/--
info: 'NullPenrose.SphereGreenOperator.dotE_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.dotE_self
/--
info: 'NullPenrose.SphereGreenOperator.dotE_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.dotE_comm
/--
info: 'NullPenrose.SphereGreenOperator.dotE_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.dotE_sph
/--
info: 'NullPenrose.SphereGreenOperator.norm_eq_sqrt_dotE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_eq_sqrt_dotE
/--
info: 'NullPenrose.SphereGreenOperator.dotE_numer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.dotE_numer
/--
info: 'NullPenrose.SphereGreenOperator.dotE_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.dotE_smul_left
/--
info: 'NullPenrose.SphereGreenOperator.gK_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.gK_tangent
/--
info: 'NullPenrose.SphereGreenOperator.gKc_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.gKc_tangent
/--
info: 'NullPenrose.SphereGreenOperator.norm_numer_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_numer_sq
/--
info: 'NullPenrose.SphereGreenOperator.norm_gK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_gK
/--
info: 'NullPenrose.SphereGreenOperator.ofLp_liftE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.ofLp_liftE
/--
info: 'NullPenrose.SphereGreenOperator.dotE_liftE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.dotE_liftE
/--
info: 'NullPenrose.SphereGreenOperator.norm_liftE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_liftE
/--
info: 'NullPenrose.SphereGreenOperator.SkyRot.map_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.SkyRot.map_coe
/--
info: 'NullPenrose.SphereGreenOperator.gK_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.gK_equiv
/--
info: 'NullPenrose.SphereGreenOperator.gKc_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.gKc_equiv
/--
info: 'NullPenrose.SphereGreenOperator.KEquiv.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.KEquiv.sub
/--
info: 'NullPenrose.SphereGreenOperator.integrable_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.integrable_of_equiv
/--
info: 'NullPenrose.SphereGreenOperator.integral_norm_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.integral_norm_of_equiv
/--
info: 'NullPenrose.SphereGreenOperator.integrable_smul_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.integrable_smul_kernel
/--
info: 'NullPenrose.SphereGreenOperator.norm_kerFun_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_kerFun_le
/--
info: 'NullPenrose.SphereGreenOperator.kerFun_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.kerFun_map
/--
info: 'NullPenrose.SphereGreenOperator.ofLp_skyPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.ofLp_skyPt
/--
info: 'NullPenrose.SphereGreenOperator.dotE_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.dotE_north
/--
info: 'NullPenrose.SphereGreenOperator.north_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.north_unit
/--
info: 'NullPenrose.SphereGreenOperator.skyPt_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.skyPt_unit
/--
info: 'NullPenrose.SphereGreenOperator.norm_numer_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_numer_north
/--
info: 'NullPenrose.SphereGreenOperator.skyDens_coe_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.skyDens_coe_of_mem
/--
info: 'NullPenrose.SphereGreenOperator.sin_nonneg_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.sin_nonneg_of_mem
/--
info: 'NullPenrose.SphereGreenOperator.cos_lt_one_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.cos_lt_one_of_mem
/--
info: 'NullPenrose.SphereGreenOperator.sin_eq_zero_of_cos_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.sin_eq_zero_of_cos_eq_one
/--
info: 'NullPenrose.SphereGreenOperator.sin_sq_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.sin_sq_div
/--
info: 'NullPenrose.SphereGreenOperator.sin_mul_norm_gK_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.sin_mul_norm_gK_north
/--
info: 'NullPenrose.SphereGreenOperator.one_sub_cos_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.one_sub_cos_ge
/--
info: 'NullPenrose.SphereGreenOperator.cut_inactive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.cut_inactive
/--
info: 'NullPenrose.SphereGreenOperator.sin_mul_norm_diff_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.sin_mul_norm_diff_north
/--
info: 'NullPenrose.SphereGreenOperator.integral_skyProb_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.integral_skyProb_eq
/--
info: 'NullPenrose.SphereGreenOperator.volume_fst_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.volume_fst_eq_zero
/--
info: 'NullPenrose.SphereGreenOperator.integral_skyProb_of_sin_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.integral_skyProb_of_sin_mul
/--
info: 'NullPenrose.SphereGreenOperator.integrable_skyProb_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.integrable_skyProb_of_bound
/--
info: 'NullPenrose.SphereGreenOperator.measurable_gK_skyPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.measurable_gK_skyPt
/--
info: 'NullPenrose.SphereGreenOperator.measurable_gK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.measurable_gK
/--
info: 'NullPenrose.SphereGreenOperator.continuous_gKc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.continuous_gKc
/--
info: 'NullPenrose.SphereGreenOperator.integrable_gK_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.integrable_gK_north
/--
info: 'NullPenrose.SphereGreenOperator.abs_integral_skyProb_le_of_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.abs_integral_skyProb_le_of_cap
/--
info: 'NullPenrose.SphereGreenOperator.measurable_norm_skyPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.measurable_norm_skyPt
/--
info: 'NullPenrose.SphereGreenOperator.integral_norm_gK_north_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.integral_norm_gK_north_le
/--
info: 'NullPenrose.SphereGreenOperator.measurable_gKc_skyPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.measurable_gKc_skyPt
/--
info: 'NullPenrose.SphereGreenOperator.measurable_gKc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.measurable_gKc
/--
info: 'NullPenrose.SphereGreenOperator.integrable_gKc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.integrable_gKc
/--
info: 'NullPenrose.SphereGreenOperator.integral_norm_diff_north_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.integral_norm_diff_north_le
/--
info: 'NullPenrose.SphereGreenOperator.integrable_contKer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.integrable_contKer
/--
info: 'NullPenrose.SphereGreenOperator.exists_bound_contKer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.exists_bound_contKer
/--
info: 'NullPenrose.SphereGreenOperator.norm_contKer_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_contKer_le
/--
info: 'NullPenrose.SphereGreenOperator.dist_contKer_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.dist_contKer_le
/--
info: 'NullPenrose.SphereGreenOperator.isCompactOperator_of_contKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.isCompactOperator_of_contKer
/--
info: 'NullPenrose.SphereGreenOperator.integrable_gK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.integrable_gK
/--
info: 'NullPenrose.SphereGreenOperator.integral_norm_gK_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.integral_norm_gK_le
/--
info: 'NullPenrose.SphereGreenOperator.cutδ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.cutδ_pos
/--
info: 'NullPenrose.SphereGreenOperator.integrable_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.integrable_diff
/--
info: 'NullPenrose.SphereGreenOperator.integral_norm_diff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.integral_norm_diff_le
/--
info: 'NullPenrose.SphereGreenOperator.norm_greenFun_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_greenFun_le
/--
info: 'NullPenrose.SphereGreenOperator.greenFun_sub_cutFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.greenFun_sub_cutFun
/--
info: 'NullPenrose.SphereGreenOperator.norm_greenFun_sub_cutFun_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_greenFun_sub_cutFun_le
/--
info: 'NullPenrose.SphereGreenOperator.continuous_cutFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.continuous_cutFun
/--
info: 'NullPenrose.SphereGreenOperator.continuous_greenFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.continuous_greenFun
/--
info: 'NullPenrose.SphereGreenOperator.greenFun_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.greenFun_add
/--
info: 'NullPenrose.SphereGreenOperator.greenFun_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.greenFun_smul
/--
info: 'NullPenrose.SphereGreenOperator.cutFun_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.cutFun_add
/--
info: 'NullPenrose.SphereGreenOperator.cutFun_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.cutFun_smul
/--
info: 'NullPenrose.SphereGreenOperator.greenOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.greenOp_apply
/--
info: 'NullPenrose.SphereGreenOperator.norm_greenOp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_greenOp_le
/--
info: 'NullPenrose.SphereGreenOperator.cutOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.cutOp_apply
/--
info: 'NullPenrose.SphereGreenOperator.isCompactOperator_cutOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.isCompactOperator_cutOp
/--
info: 'NullPenrose.SphereGreenOperator.norm_greenOp_sub_cutOp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_greenOp_sub_cutOp_le
/--
info: 'NullPenrose.SphereGreenOperator.greenOp_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.greenOp_isCompact
/--
info: 'NullPenrose.SphereGreenOperator.greenOp_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.greenOp_tangent
/--
info: 'NullPenrose.SphereGreenOperator.linF_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.linF_apply
/--
info: 'NullPenrose.SphereGreenOperator.ofLp_gK_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.ofLp_gK_north
/--
info: 'NullPenrose.SphereGreenOperator.int_phi_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.int_phi_cos
/--
info: 'NullPenrose.SphereGreenOperator.int_phi_sin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.int_phi_sin
/--
info: 'NullPenrose.SphereGreenOperator.int_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.int_theta
/--
info: 'NullPenrose.SphereGreenOperator.dot_nVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.dot_nVec
/--
info: 'NullPenrose.SphereGreenOperator.coord_greenOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.coord_greenOp
/--
info: 'NullPenrose.SphereGreenOperator.ofLp_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.ofLp_inj
/--
info: 'NullPenrose.SphereGreenOperator.greenOp_linF_north' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.greenOp_linF_north
/--
info: 'NullPenrose.SphereGreenOperator.linF_comp_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.linF_comp_map
/--
info: 'NullPenrose.SphereGreenOperator.greenOp_linF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.greenOp_linF
/--
info: 'NullPenrose.SphereGreenOperator.hasFDerivAt_greenAmb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.hasFDerivAt_greenAmb
/--
info: 'NullPenrose.SphereGreenOperator.fderiv_greenAmb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.fderiv_greenAmb
/--
info: 'NullPenrose.SphereGreenOperator.contDiff_greenAmb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.contDiff_greenAmb
/--
info: 'NullPenrose.SphereGreenOperator.greenAmb_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.greenAmb_tangent
/--
info: 'NullPenrose.SphereGreenOperator.divS_greenAmb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.divS_greenAmb
/--
info: 'NullPenrose.SphereGreenOperator.curlS_greenAmb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.curlS_greenAmb
/--
info: 'NullPenrose.SphereGreenOperator.greenOp_linF_eq_amb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.greenOp_linF_eq_amb
/--
info: 'NullPenrose.SphereGreenOperator.continuous_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.continuous_cross
/--
info: 'NullPenrose.SphereGreenOperator.norm_crossE_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_crossE_le
/--
info: 'NullPenrose.SphereGreenOperator.continuous_rotFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.continuous_rotFun
/--
info: 'NullPenrose.SphereGreenOperator.rotOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.rotOp_apply
/--
info: 'NullPenrose.SphereGreenOperator.hodgeOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.hodgeOp_apply
/--
info: 'NullPenrose.SphereGreenOperator.hodgeOp_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.hodgeOp_isCompact
/--
info: 'NullPenrose.SphereGreenOperator.hodgeOp_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.hodgeOp_tangent
/--
info: 'NullPenrose.SphereGreenOperator.cross_greenAmb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.cross_greenAmb
/--
info: 'NullPenrose.SphereGreenOperator.hodgeOp_linF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.hodgeOp_linF
/--
info: 'NullPenrose.SphereGreenOperator.fderiv_hodgeAmb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.fderiv_hodgeAmb
/--
info: 'NullPenrose.SphereGreenOperator.triple_frame_w' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.triple_frame_w
/--
info: 'NullPenrose.SphereGreenOperator.divS_curlS_hodgeAmb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.divS_curlS_hodgeAmb
/--
info: 'NullPenrose.SphereGreenOperator.contDiff_hodgeAmb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.contDiff_hodgeAmb
/--
info: 'NullPenrose.SphereGreenOperator.hodgeAmb_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.hodgeAmb_tangent
/--
info: 'NullPenrose.SphereGreenOperator.Sc_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.Sc_zero_le
/--
info: 'NullPenrose.SphereGreenOperator.epsSmall_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.epsSmall_pos
/--
info: 'NullPenrose.SphereGreenOperator.epsSmall_le1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.epsSmall_le1
/--
info: 'NullPenrose.SphereGreenOperator.epsSmall_le2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.epsSmall_le2
/--
info: 'NullPenrose.SphereGreenOperator.epsSmall_le3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.epsSmall_le3
/--
info: 'NullPenrose.SphereGreenOperator.abs_coord_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.abs_coord_le
/--
info: 'NullPenrose.SphereGreenOperator.linF_e3v_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.linF_e3v_apply
/--
info: 'NullPenrose.SphereGreenOperator.x3_eq_linF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.x3_eq_linF
/--
info: 'NullPenrose.SphereGreenOperator.norm_linF_e3v_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_linF_e3v_le
/--
info: 'NullPenrose.SphereGreenOperator.avg_x3_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.avg_x3_sq
/--
info: 'NullPenrose.SphereGreenOperator.zonalG_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.zonalG_apply
/--
info: 'NullPenrose.SphereGreenOperator.zonalG_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.zonalG_formula
/--
info: 'NullPenrose.SphereGreenOperator.zonalG_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.zonalG_tangent
/--
info: 'NullPenrose.SphereGreenOperator.zonalG_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.zonalG_isCompact
/--
info: 'NullPenrose.SphereGreenOperator.zonalG_x3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.zonalG_x3
/--
info: 'NullPenrose.SphereGreenOperator.greenAmb_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.greenAmb_smul
/--
info: 'NullPenrose.SphereGreenOperator.norm_zonalG_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_zonalG_le
/--
info: 'NullPenrose.SphereGreenOperator.greenOp_linF_e3v_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.greenOp_linF_e3v_ne_zero
/--
info: 'NullPenrose.SphereGreenOperator.perturbed_Sc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.perturbed_Sc
/--
info: 'NullPenrose.SphereGreenOperator.perturbed_two_Sc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.perturbed_two_Sc
/--
info: 'NullPenrose.SphereGreenOperator.perturbed_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.perturbed_avg
/--
info: 'NullPenrose.SphereGreenOperator.perturbed_hA2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.perturbed_hA2
/--
info: 'NullPenrose.SphereGreenOperator.perturbed_seed_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.perturbed_seed_of_zero
/--
info: 'NullPenrose.SphereGreenOperator.norm_zonalWG_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_zonalWG_le
/--
info: 'NullPenrose.SphereGreenOperator.tangentWitness_thm_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.tangentWitness_thm_fit
/--
info: 'NullPenrose.SphereGreenOperator.norm_greenWG_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.norm_greenWG_le
/--
info: 'NullPenrose.SphereGreenOperator.greenWitness_thm_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereGreenOperator.greenWitness_thm_fit
/-! ### `NullPenrose/SphereMaximum.lean` -/

/--
info: 'NullPenrose.SphereCalculus.isCompact_S2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.isCompact_S2
/--
info: 'NullPenrose.SphereCalculus.north_mem_S2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.north_mem_S2
/--
info: 'NullPenrose.SphereCalculus.Frame.trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.trace_eq
/--
info: 'NullPenrose.SphereCalculus.curlVec_dot_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.curlVec_dot_cross
/--
info: 'NullPenrose.SphereCalculus.Frame.divA_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.divA_eq
/--
info: 'NullPenrose.SphereCalculus.Frame.curlA_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.Frame.curlA_eq
/--
info: 'NullPenrose.SphereCalculus.divS_eq_divA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.divS_eq_divA
/--
info: 'NullPenrose.SphereCalculus.curlS_eq_curlA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.curlS_eq_curlA
/--
info: 'NullPenrose.SphereCalculus.frame_of_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.frame_of_tangent
/--
info: 'NullPenrose.SphereCalculus.exists_unit_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.exists_unit_tangent
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_gc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_gc_zero
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_fderiv_gc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_fderiv_gc
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_curlVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_curlVec
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_divA_gc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_divA_gc
/--
info: 'NullPenrose.SphereCalculus.hasDerivAt_curlA_gc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.hasDerivAt_curlA_gc
/--
info: 'NullPenrose.SphereCalculus.deriv2_nonpos_of_isMax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.deriv2_nonpos_of_isMax
/--
info: 'NullPenrose.SphereCalculus.great_circle_tests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.great_circle_tests
/--
info: 'NullPenrose.SphereCalculus.bochner_at_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.bochner_at_max
/--
info: 'NullPenrose.SphereCalculus.exists_bochnerMax_of_sphere_vectorField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.exists_bochnerMax_of_sphere_vectorField
/--
info: 'NullPenrose.SphereCalculus.sphere_field_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphereCalculus.sphere_field_bound
/-! ### `NullPenrose/SphericalHarmonics.lean` -/

/--
info: 'NullPenrose.SphericalHarmonics.derivative_gP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.derivative_gP
/--
info: 'NullPenrose.SphericalHarmonics.hasDerivAt_gE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.hasDerivAt_gE
/--
info: 'NullPenrose.SphericalHarmonics.continuous_gE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.continuous_gE
/--
info: 'NullPenrose.SphericalHarmonics.gE_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.gE_zero
/--
info: 'NullPenrose.SphericalHarmonics.eq_zero_of_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.eq_zero_of_hasDerivAt
/--
info: 'NullPenrose.SphericalHarmonics.gE_one_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.gE_one_mul
/--
info: 'NullPenrose.SphericalHarmonics.rod_ode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.rod_ode
/--
info: 'NullPenrose.SphericalHarmonics.legendre_ode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.legendre_ode
/--
info: 'NullPenrose.SphericalHarmonics.rod_monic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.rod_monic
/--
info: 'NullPenrose.SphericalHarmonics.rod_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.rod_natDegree
/--
info: 'NullPenrose.SphericalHarmonics.gP_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.gP_ne_zero
/--
info: 'NullPenrose.SphericalHarmonics.pow_pred_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.pow_pred_mul
/--
info: 'NullPenrose.SphericalHarmonics.hasDerivAt_sin_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.hasDerivAt_sin_pow
/--
info: 'NullPenrose.SphericalHarmonics.hasDerivAt_gE_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.hasDerivAt_gE_cos
/--
info: 'NullPenrose.SphericalHarmonics.hasDerivAt_Th' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.hasDerivAt_Th
/--
info: 'NullPenrose.SphericalHarmonics.sin_mul_Th'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.sin_mul_Th'
/--
info: 'NullPenrose.SphericalHarmonics.hasDerivAt_Fl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.hasDerivAt_Fl
/--
info: 'NullPenrose.SphericalHarmonics.sin_mul_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.sin_mul_P
/--
info: 'NullPenrose.SphericalHarmonics.continuous_Th' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.continuous_Th
/--
info: 'NullPenrose.SphericalHarmonics.continuous_Th'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.continuous_Th'
/--
info: 'NullPenrose.SphericalHarmonics.continuous_Fl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.continuous_Fl
/--
info: 'NullPenrose.SphericalHarmonics.Fl_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.Fl_zero
/--
info: 'NullPenrose.SphericalHarmonics.Fl_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.Fl_pi
/--
info: 'NullPenrose.SphericalHarmonics.hasDerivAt_Wr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.hasDerivAt_Wr
/--
info: 'NullPenrose.SphericalHarmonics.integral_Th_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.integral_Th_orth
/--
info: 'NullPenrose.SphericalHarmonics.hasDerivAt_az' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.hasDerivAt_az
/--
info: 'NullPenrose.SphericalHarmonics.hasDerivAt_az'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.hasDerivAt_az'
/--
info: 'NullPenrose.SphericalHarmonics.continuous_az' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.continuous_az
/--
info: 'NullPenrose.SphericalHarmonics.eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.eigen
/--
info: 'NullPenrose.SphericalHarmonics.integral_cos_intMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.integral_cos_intMul
/--
info: 'NullPenrose.SphericalHarmonics.integral_sin_intMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.integral_sin_intMul
/--
info: 'NullPenrose.SphericalHarmonics.integral_cos_intMul_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.integral_cos_intMul_nonneg
/--
info: 'NullPenrose.SphericalHarmonics.contI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.contI
/--
info: 'NullPenrose.SphericalHarmonics.continuous_cos_intMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.continuous_cos_intMul
/--
info: 'NullPenrose.SphericalHarmonics.continuous_sin_intMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.continuous_sin_intMul
/--
info: 'NullPenrose.SphericalHarmonics.az_mul_az' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.az_mul_az
/--
info: 'NullPenrose.SphericalHarmonics.integral_az_mul_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.integral_az_mul_of_ne
/--
info: 'NullPenrose.SphericalHarmonics.integral_az_sq_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.integral_az_sq_pos
/--
info: 'NullPenrose.SphericalHarmonics.exists_eval_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.exists_eval_ne
/--
info: 'NullPenrose.SphericalHarmonics.integral_Th_sq_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.integral_Th_sq_pos
/--
info: 'NullPenrose.SphericalHarmonics.integral_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.integral_sep
/--
info: 'NullPenrose.SphericalHarmonics.mOf_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.mOf_le
/--
info: 'NullPenrose.SphericalHarmonics.mOf_ne_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.mOf_ne_zero
/--
info: 'NullPenrose.SphericalHarmonics.idx_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.idx_eq
/--
info: 'NullPenrose.SphericalHarmonics.nrm_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.nrm_pos
/--
info: 'NullPenrose.SphericalHarmonics.integral_yRaw_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.integral_yRaw_of_ne
/--
info: 'NullPenrose.SphericalHarmonics.Yh_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.Yh_eq
/--
info: 'NullPenrose.SphericalHarmonics.continuous_Yh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.continuous_Yh
/--
info: 'NullPenrose.SphericalHarmonics.orthonormal_Yh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.orthonormal_Yh
/--
info: 'NullPenrose.SphericalHarmonics.eigen_Yh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.eigen_Yh
/--
info: 'NullPenrose.SphericalHarmonics.lam_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.lam_eq
/--
info: 'NullPenrose.SphericalHarmonics.lam0_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.lam0_eq
/--
info: 'NullPenrose.SphericalHarmonics.lamℓ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.lamℓ_pos
/--
info: 'NullPenrose.SphericalHarmonics.pd_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.pd_split
/--
info: 'NullPenrose.SphericalHarmonics.div_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.div_mode
/--
info: 'NullPenrose.SphericalHarmonics.curl_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.curl_mode
/--
info: 'NullPenrose.SphericalHarmonics.divS_curlS_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.divS_curlS_mode
/--
info: 'NullPenrose.SphericalHarmonics.contDiff_gradZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.contDiff_gradZ
/--
info: 'NullPenrose.SphericalHarmonics.gradZ_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.gradZ_apply
/--
info: 'NullPenrose.SphericalHarmonics.gradZ_tan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.gradZ_tan
/--
info: 'NullPenrose.SphericalHarmonics.gE_one_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.gE_one_one
/--
info: 'NullPenrose.SphericalHarmonics.gE_one_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.gE_one_two
/--
info: 'NullPenrose.SphericalHarmonics.Th_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.Th_one_zero
/--
info: 'NullPenrose.SphericalHarmonics.Th'_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.Th'_one_zero
/--
info: 'NullPenrose.SphericalHarmonics.lamℓ_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.lamℓ_one
/--
info: 'NullPenrose.SphericalHarmonics.Xθ_gradZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.Xθ_gradZ
/--
info: 'NullPenrose.SphericalHarmonics.Xφ_gradZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.Xφ_gradZ
/--
info: 'NullPenrose.SphericalHarmonics.gradZ_eθ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.gradZ_eθ
/--
info: 'NullPenrose.SphericalHarmonics.gradZ_eφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.gradZ_eφ
/--
info: 'NullPenrose.SphericalHarmonics.divS_gradZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHarmonics.divS_gradZ
/-! ### `NullPenrose/SphericalHodge.lean` -/

/--
info: 'NullPenrose.SphericalHodge.two_ne_zero_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.two_ne_zero_ennreal
/--
info: 'NullPenrose.SphericalHodge.diagFun_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.diagFun_apply
/--
info: 'NullPenrose.SphericalHodge.norm_diagFun_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.norm_diagFun_le
/--
info: 'NullPenrose.SphericalHodge.diag_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.diag_apply
/--
info: 'NullPenrose.SphericalHodge.opNorm_diag_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.opNorm_diag_le
/--
info: 'NullPenrose.SphericalHodge.opNorm_le_of_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.opNorm_le_of_coeff
/--
info: 'NullPenrose.SphericalHodge.extend_restr_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.extend_restr_apply
/--
info: 'NullPenrose.SphericalHodge.isCompactOperator_of_finite_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.isCompactOperator_of_finite_support
/--
info: 'NullPenrose.SphericalHodge.lam_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.lam_nonneg
/--
info: 'NullPenrose.SphericalHodge.one_add_lam_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.one_add_lam_pos
/--
info: 'NullPenrose.SphericalHodge.one_le_one_add_lam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.one_le_one_add_lam
/--
info: 'NullPenrose.SphericalHodge.rpow_mul_rpow_neg_half_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.rpow_mul_rpow_neg_half_sq
/--
info: 'NullPenrose.SphericalHodge.norm_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.norm_sq_eq
/--
info: 'NullPenrose.SphericalHodge.inclMul_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.inclMul_nonneg
/--
info: 'NullPenrose.SphericalHodge.abs_inclMul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.abs_inclMul_le
/--
info: 'NullPenrose.SphericalHodge.coeff_incl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.coeff_incl
/--
info: 'NullPenrose.SphericalHodge.norm_incl_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.norm_incl_le
/--
info: 'NullPenrose.SphericalHodge.mem_lowIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.mem_lowIdx
/--
info: 'NullPenrose.SphericalHodge.abs_truncMul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.abs_truncMul_le
/--
info: 'NullPenrose.SphericalHodge.isCompactOperator_trunc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.isCompactOperator_trunc
/--
info: 'NullPenrose.SphericalHodge.norm_incl_sub_trunc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.norm_incl_sub_trunc_le
/--
info: 'NullPenrose.SphericalHodge.tendsto_tailRate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.tendsto_tailRate
/--
info: 'NullPenrose.SphericalHodge.tendsto_trunc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.tendsto_trunc
/--
info: 'NullPenrose.SphericalHodge.compact_embedding_Hs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.compact_embedding_Hs
/--
info: 'NullPenrose.SphericalHodge.two_le_lam0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.two_le_lam0
/--
info: 'NullPenrose.SphericalHodge.lam0_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.lam0_pos
/--
info: 'NullPenrose.SphericalHodge.one_add_lam0_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.one_add_lam0_pos
/--
info: 'NullPenrose.SphericalHodge.ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.ratio_le
/--
info: 'NullPenrose.SphericalHodge.abs_hodgeMul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.abs_hodgeMul_le
/--
info: 'NullPenrose.SphericalHodge.abs_divMul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.abs_divMul_le
/--
info: 'NullPenrose.SphericalHodge.hodgeMul_mul_divMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.hodgeMul_mul_divMul
/--
info: 'NullPenrose.SphericalHodge.divCurl_hodgeInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.divCurl_hodgeInv
/--
info: 'NullPenrose.SphericalHodge.hodgeInv_divCurl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.hodgeInv_divCurl
/--
info: 'NullPenrose.SphericalHodge.norm_hodgeInv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.norm_hodgeInv_le
/--
info: 'NullPenrose.SphericalHodge.norm_hodgeInv_symm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.norm_hodgeInv_symm_le
/--
info: 'NullPenrose.SphericalHodge.sqrt_lam0_mul_hodge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.sqrt_lam0_mul_hodge
/--
info: 'NullPenrose.SphericalHodge.div_hodgeInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.div_hodgeInv
/--
info: 'NullPenrose.SphericalHodge.curl_hodgeInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.curl_hodgeInv
/--
info: 'NullPenrose.SphericalHodge.eq_hodgeInv_of_div_curl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.eq_hodgeInv_of_div_curl
/--
info: 'NullPenrose.SphericalHodge.summable_shift_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.summable_shift_rpow
/--
info: 'NullPenrose.SphericalHodge.fiber_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.fiber_le
/--
info: 'NullPenrose.SphericalHodge.summable_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.summable_weight
/--
info: 'NullPenrose.SphericalHodge.norm_evalWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.norm_evalWeight_le
/--
info: 'NullPenrose.SphericalHodge.evalCLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.evalCLM_apply
/--
info: 'NullPenrose.SphericalHodge.sobolev_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.SphericalHodge.sobolev_eval
/-! ### `NullPenrose/Squares.lean` -/

/--
info: 'NullPenrose.Squares.cone_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.cone_nonneg
/--
info: 'NullPenrose.Squares.C_integrand_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.C_integrand_nonneg
/--
info: 'NullPenrose.Squares.matter_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.matter_square
/--
info: 'NullPenrose.Squares.Q_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.Q_shift
/--
info: 'NullPenrose.Squares.thm_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.thm_squares
/--
info: 'NullPenrose.Squares.energy_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.energy_ge
/--
info: 'NullPenrose.Squares.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Squares.rigidity
/-! ### `NullPenrose/Theorem12Fit.lean` -/

/--
info: 'NullPenrose.Theorem12Fit.thm_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.thm_fit
/--
info: 'NullPenrose.Theorem12Fit.ut_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.ut_one
/--
info: 'NullPenrose.Theorem12Fit.thm_fit_eqs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.thm_fit_eqs
/--
info: 'NullPenrose.Theorem12Fit.dot_ofLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.dot_ofLp
/--
info: 'NullPenrose.Theorem12Fit.norm_sq_toLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.norm_sq_toLp
/--
info: 'NullPenrose.Theorem12Fit.avg_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.avg_pos
/--
info: 'NullPenrose.Theorem12Fit.RoundDatum.uS_skyPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.RoundDatum.uS_skyPt
/--
info: 'NullPenrose.Theorem12Fit.RoundDatum.uS_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.RoundDatum.uS_pos
/--
info: 'NullPenrose.Theorem12Fit.RoundDatum.hupos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.RoundDatum.hupos
/--
info: 'NullPenrose.Theorem12Fit.RoundDatum.avg_uS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.RoundDatum.avg_uS
/--
info: 'NullPenrose.Theorem12Fit.exists_fittedCone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.exists_fittedCone
/--
info: 'NullPenrose.Theorem12Fit.thm_abstract_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.thm_abstract_complete
/--
info: 'NullPenrose.Theorem12Fit.thm_finite_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.thm_finite_complete
/--
info: 'NullPenrose.Theorem12Fit.roundDatum_ub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.roundDatum_ub
/--
info: 'NullPenrose.Theorem12Fit.fixed_zero_G' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.fixed_zero_G
/--
info: 'NullPenrose.Theorem12Fit.roundWitness_thm_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.roundWitness_thm_fit
/--
info: 'NullPenrose.Theorem12Fit.roundWitness_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.roundWitness_energy
/--
info: 'NullPenrose.Theorem12Fit.rankOne_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.rankOne_apply
/--
info: 'NullPenrose.Theorem12Fit.isCompactOperator_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.isCompactOperator_rankOne
/--
info: 'NullPenrose.Theorem12Fit.msOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.msOf_spec
/--
info: 'NullPenrose.Theorem12Fit.κsOf_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.κsOf_pos
/--
info: 'NullPenrose.Theorem12Fit.κsOf_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.κsOf_lt
/--
info: 'NullPenrose.Theorem12Fit.κsOf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.κsOf_le
/--
info: 'NullPenrose.Theorem12Fit.epsOf_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.epsOf_pos
/--
info: 'NullPenrose.Theorem12Fit.norm_Vof_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.norm_Vof_le
/--
info: 'NullPenrose.Theorem12Fit.Vof_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.Vof_ne_zero
/--
info: 'NullPenrose.Theorem12Fit.norm_Gpert_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.norm_Gpert_le
/--
info: 'NullPenrose.Theorem12Fit.Sc_zero_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.Sc_zero_const
/--
info: 'NullPenrose.Theorem12Fit.fst_eq_of_fixed_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.fst_eq_of_fixed_zero
/--
info: 'NullPenrose.Theorem12Fit.integral_sin_mul_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.integral_sin_mul_cos
/--
info: 'NullPenrose.Theorem12Fit.integral_sin_mul_cos_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.integral_sin_mul_cos_sq
/--
info: 'NullPenrose.Theorem12Fit.integral_skyProb_θ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.integral_skyProb_θ
/--
info: 'NullPenrose.Theorem12Fit.integral_u_pert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.integral_u_pert
/--
info: 'NullPenrose.Theorem12Fit.perturbed_ub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.perturbed_ub
/--
info: 'NullPenrose.Theorem12Fit.perturbed_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.perturbed_u
/--
info: 'NullPenrose.Theorem12Fit.perturbed_u_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.perturbed_u_ne
/--
info: 'NullPenrose.Theorem12Fit.x3_skyPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.x3_skyPt
/--
info: 'NullPenrose.Theorem12Fit.perturbed_Hom_one_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.perturbed_Hom_one_seed
/--
info: 'NullPenrose.Theorem12Fit.perturbedWitness_thm_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Theorem12Fit.perturbedWitness_thm_fit
/-! ### `NullPenrose/Uniformization/BondiAndAdSLimits.lean` -/

/--
info: 'NullPenrose.Uniformization.LuminosityEnd.tendsto_Ez' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.LuminosityEnd.tendsto_Ez
/--
info: 'NullPenrose.Uniformization.LuminosityEnd.tendsto_Dz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.LuminosityEnd.tendsto_Dz
/--
info: 'NullPenrose.Uniformization.LuminosityEnd.tendsto_En' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.LuminosityEnd.tendsto_En
/--
info: 'NullPenrose.Uniformization.LuminosityEnd.tendsto_Dv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.LuminosityEnd.tendsto_Dv
/--
info: 'NullPenrose.Uniformization.LuminosityEnd.bondi_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.LuminosityEnd.bondi_bound
/--
info: 'NullPenrose.Uniformization.ChargedLuminosityEnd.charged_bondi_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedLuminosityEnd.charged_bondi_bound
/--
info: 'NullPenrose.Uniformization.bondi_mass_aspect_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.bondi_mass_aspect_identity
/--
info: 'NullPenrose.Uniformization.tendsto_r_one_sub_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.tendsto_r_one_sub_Q
/--
info: 'NullPenrose.Uniformization.mass_aspect_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.mass_aspect_moments
/--
info: 'NullPenrose.Uniformization.exists_luminosityEnd_schwarzschild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.exists_luminosityEnd_schwarzschild
/--
info: 'NullPenrose.Uniformization.integrableOn_coulomb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.integrableOn_coulomb
/--
info: 'NullPenrose.Uniformization.exists_chargedLuminosityEnd_RN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.exists_chargedLuminosityEnd_RN
/--
info: 'NullPenrose.Uniformization.rows_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.rows_rigidity
/--
info: 'NullPenrose.Uniformization.schwarzschild_rows_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.schwarzschild_rows_rigidity
/--
info: 'NullPenrose.Uniformization.rn_rows_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.rn_rows_rigidity
/--
info: 'NullPenrose.Uniformization.FGEnd.dens_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.dens_bound
/--
info: 'NullPenrose.Uniformization.FGEnd.integrable_dens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.integrable_dens
/--
info: 'NullPenrose.Uniformization.FGEnd.tendsto_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.tendsto_energy
/--
info: 'NullPenrose.Uniformization.FGEnd.tendsto_dipole' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.FGEnd.tendsto_dipole
/--
info: 'NullPenrose.Uniformization.ChargedFGEnd.clamp_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedFGEnd.clamp_mem
/--
info: 'NullPenrose.Uniformization.ChargedFGEnd.clamp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedFGEnd.clamp_le
/--
info: 'NullPenrose.Uniformization.ChargedFGEnd.clamp_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedFGEnd.clamp_eventually
/--
info: 'NullPenrose.Uniformization.ChargedFGEnd.tendsto_comp_clamp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedFGEnd.tendsto_comp_clamp
/--
info: 'NullPenrose.Uniformization.ChargedFGEnd.ads_charged_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ChargedFGEnd.ads_charged_bound
/--
info: 'NullPenrose.Uniformization.ads_equality_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ads_equality_affine
/--
info: 'NullPenrose.Uniformization.sadsFGEnd_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.sadsFGEnd_energy
/--
info: 'NullPenrose.Uniformization.sadsFGEnd_dipole' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.sadsFGEnd_dipole
/--
info: 'NullPenrose.Uniformization.sadsFGEnd_bdry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.sadsFGEnd_bdry
/--
info: 'NullPenrose.Uniformization.exists_fgEnd_sads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.exists_fgEnd_sads
/--
info: 'NullPenrose.Uniformization.sads_ads_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.sads_ads_equality
/-! ### `NullPenrose/Uniformization/ConformalCurvature.lean` -/

/--
info: 'NullPenrose.Uniformization.deriv_add_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.deriv_add_pt
/--
info: 'NullPenrose.Uniformization.deriv_sub_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.deriv_sub_pt
/--
info: 'NullPenrose.Uniformization.deriv_const_mul_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.deriv_const_mul_pt
/--
info: 'NullPenrose.Uniformization.deriv_add_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.deriv_add_line
/--
info: 'NullPenrose.Uniformization.deriv_sub_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.deriv_sub_line
/--
info: 'NullPenrose.Uniformization.deriv_const_mul_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.deriv_const_mul_line
/--
info: 'NullPenrose.Uniformization.lap_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.lap_add
/--
info: 'NullPenrose.Uniformization.lap_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.lap_const_mul
/--
info: 'NullPenrose.Uniformization.diff2_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.diff2_const_mul
/--
info: 'NullPenrose.Uniformization.gaussK_conformal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.gaussK_conformal
/--
info: 'NullPenrose.Uniformization.areaDensity_conformal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.areaDensity_conformal
/--
info: 'NullPenrose.Uniformization.den_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.den_pos
/--
info: 'NullPenrose.Uniformization.hasDerivAt_neg_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.hasDerivAt_neg_mul
/--
info: 'NullPenrose.Uniformization.hasDerivAt_den' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.hasDerivAt_den
/--
info: 'NullPenrose.Uniformization.hasDerivAt_sph_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.hasDerivAt_sph_line
/--
info: 'NullPenrose.Uniformization.hasDerivAt_sph_line'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.hasDerivAt_sph_line'
/--
info: 'NullPenrose.Uniformization.deriv2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.deriv2_eq
/--
info: 'NullPenrose.Uniformization.sphφ_line_x' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.sphφ_line_x
/--
info: 'NullPenrose.Uniformization.sphφ_line_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.sphφ_line_y
/--
info: 'NullPenrose.Uniformization.lap_sphφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.lap_sphφ
/--
info: 'NullPenrose.Uniformization.diff2_sphφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.diff2_sphφ
/--
info: 'NullPenrose.Uniformization.gaussK_sphφ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.gaussK_sphφ
/--
info: 'NullPenrose.Uniformization.gaussK_round_conformal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.gaussK_round_conformal
/--
info: 'NullPenrose.Uniformization.diff2_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.diff2_sub
/--
info: 'NullPenrose.Uniformization.mobius_uniformizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.mobius_uniformizes
/--
info: 'NullPenrose.Uniformization.hasDerivAt_mobius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.hasDerivAt_mobius
/--
info: 'NullPenrose.Uniformization.height_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.height_line
/--
info: 'NullPenrose.Uniformization.hasDerivAt_height_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.hasDerivAt_height_line
/--
info: 'NullPenrose.Uniformization.hasDerivAt_height_line'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.hasDerivAt_height_line'
/--
info: 'NullPenrose.Uniformization.lap_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.lap_height
/--
info: 'NullPenrose.Uniformization.gaussK_linearization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.gaussK_linearization
/-! ### `NullPenrose/Uniformization/ConformalSphere.lean` -/

/--
info: 'NullPenrose.Uniformization.local_uniformization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.local_uniformization
/--
info: 'NullPenrose.Uniformization.uniformization_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.uniformization_of_tendsto
/--
info: 'NullPenrose.Uniformization.lemma13' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.lemma13
/--
info: 'NullPenrose.Uniformization.lemma13_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.lemma13_tendsto
/--
info: 'NullPenrose.Uniformization.affine_hasStrictFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.affine_hasStrictFDerivAt
/--
info: 'NullPenrose.Uniformization.affine_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.affine_solution
/--
info: 'NullPenrose.Uniformization.quadratic_hasStrictFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.quadratic_hasStrictFDerivAt
/--
info: 'NullPenrose.Uniformization.weight_replacement_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.weight_replacement_tendsto
/-! ### `NullPenrose/Uniformization/FeffermanGraham.lean` -/

/--
info: 'NullPenrose.Uniformization.hasDerivAt_nullGraph0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.hasDerivAt_nullGraph0
/--
info: 'NullPenrose.Uniformization.nullGraph0_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.nullGraph0_null
/--
info: 'NullPenrose.Uniformization.nullGraph0_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.nullGraph0_zero
/--
info: 'NullPenrose.Uniformization.le_of_deriv_nonneg_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.le_of_deriv_nonneg_Icc
/--
info: 'NullPenrose.Uniformization.nullGraph0_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.nullGraph0_expansion
/--
info: 'NullPenrose.Uniformization.abs_le_of_deriv_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.abs_le_of_deriv_le_pow
/--
info: 'NullPenrose.Uniformization.null_graph_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.null_graph_expansion
/--
info: 'NullPenrose.Uniformization.meanCurv_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.meanCurv_expansion
/--
info: 'NullPenrose.Uniformization.abs_add7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.abs_add7
/--
info: 'NullPenrose.Uniformization.F_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.F_expansion
/--
info: 'NullPenrose.Uniformization.density_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.density_bound
/--
info: 'NullPenrose.Uniformization.boundary_charge_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.boundary_charge_tendsto
/--
info: 'NullPenrose.Uniformization.radial_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.radial_density
/--
info: 'NullPenrose.Uniformization.sads_boundary_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.sads_boundary_value
/--
info: 'NullPenrose.Uniformization.sads_cut_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.sads_cut_hypotheses
/--
info: 'NullPenrose.Uniformization.ibp_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ibp_profile
/--
info: 'NullPenrose.Uniformization.vpp_eq_zero_of_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.vpp_eq_zero_of_integral
/--
info: 'NullPenrose.Uniformization.vpp_eq_zero_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.vpp_eq_zero_of_tendsto
/--
info: 'NullPenrose.Uniformization.affine_of_vpp_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.affine_of_vpp_zero
/-! ### `NullPenrose/Uniformization/SpectralConformal.lean` -/

/--
info: 'NullPenrose.Uniformization.rpow_mul_rpow_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.rpow_mul_rpow_neg
/--
info: 'NullPenrose.Uniformization.rpow_neg_half_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.rpow_neg_half_succ
/--
info: 'NullPenrose.Uniformization.lam_eq_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.lam_eq_two_iff
/--
info: 'NullPenrose.Uniformization.six_le_lam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.six_le_lam
/--
info: 'NullPenrose.Uniformization.abs_curvLinMul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.abs_curvLinMul_le
/--
info: 'NullPenrose.Uniformization.curvLin_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.curvLin_apply
/--
info: 'NullPenrose.Uniformization.coeff_curvLin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.coeff_curvLin
/--
info: 'NullPenrose.Uniformization.abs_greenMul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.abs_greenMul_le
/--
info: 'NullPenrose.Uniformization.abs_off1Mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.abs_off1Mul_le
/--
info: 'NullPenrose.Uniformization.curvLinMul_mul_greenMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.curvLinMul_mul_greenMul
/--
info: 'NullPenrose.Uniformization.curvLin_curvGreen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.curvLin_curvGreen
/--
info: 'NullPenrose.Uniformization.curvGreen_curvLin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.curvGreen_curvLin
/--
info: 'NullPenrose.Uniformization.norm_curvGreen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.norm_curvGreen_le
/--
info: 'NullPenrose.Uniformization.curvLin_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.curvLin_eq_zero_iff
/--
info: 'NullPenrose.Uniformization.mem_range_curvLin_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.mem_range_curvLin_iff
/--
info: 'NullPenrose.Uniformization.eq_curvGreen_of_curvLin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.eq_curvGreen_of_curvLin
/--
info: 'NullPenrose.Uniformization.extend_rpow_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.extend_rpow_eq
/--
info: 'NullPenrose.Uniformization.extend_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.extend_add_eq
/--
info: 'NullPenrose.Uniformization.extend_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.extend_smul_eq
/--
info: 'NullPenrose.Uniformization.memℓp_extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.memℓp_extend
/--
info: 'NullPenrose.Uniformization.extendL2_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.extendL2_apply
/--
info: 'NullPenrose.Uniformization.extendL2_apply_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.extendL2_apply_image
/--
info: 'NullPenrose.Uniformization.extendL2_apply_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.extendL2_apply_of_notMem
/--
info: 'NullPenrose.Uniformization.norm_extendL2_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.norm_extendL2_le
/--
info: 'NullPenrose.Uniformization.up2_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.up2_injective
/--
info: 'NullPenrose.Uniformization.up2_fst' does not depend on any axioms
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.up2_fst
/--
info: 'NullPenrose.Uniformization.exists_up2_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.exists_up2_iff
/--
info: 'NullPenrose.Uniformization.lam_up2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.lam_up2
/--
info: 'NullPenrose.Uniformization.six_le_lam2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.six_le_lam2
/--
info: 'NullPenrose.Uniformization.lam2_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.lam2_pos
/--
info: 'NullPenrose.Uniformization.ck_norm_sq_of_bochner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ck_norm_sq_of_bochner
/--
info: 'NullPenrose.Uniformization.ckMulFull_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ckMulFull_eq_zero_iff
/--
info: 'NullPenrose.Uniformization.abs_ckMul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.abs_ckMul_le
/--
info: 'NullPenrose.Uniformization.abs_ckInvMul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.abs_ckInvMul_le
/--
info: 'NullPenrose.Uniformization.ckMul_mul_ckInvMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ckMul_mul_ckInvMul
/--
info: 'NullPenrose.Uniformization.ckInv_ckOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ckInv_ckOp
/--
info: 'NullPenrose.Uniformization.ckOp_ckInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ckOp_ckInv
/--
info: 'NullPenrose.Uniformization.norm_prodMap_diag_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.norm_prodMap_diag_le
/--
info: 'NullPenrose.Uniformization.norm_ckInv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.norm_ckInv_le
/--
info: 'NullPenrose.Uniformization.norm_ckOp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.norm_ckOp_le
/--
info: 'NullPenrose.Uniformization.abs_div2Mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.abs_div2Mul_le
/--
info: 'NullPenrose.Uniformization.norm_divW_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.norm_divW_le
/--
info: 'NullPenrose.Uniformization.confLin_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.confLin_apply
/--
info: 'NullPenrose.Uniformization.confLinInv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.confLinInv_apply
/--
info: 'NullPenrose.Uniformization.confLinInv_confLin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.confLinInv_confLin
/--
info: 'NullPenrose.Uniformization.confLin_confLinInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.confLin_confLinInv
/--
info: 'NullPenrose.Uniformization.confLinEquiv_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.confLinEquiv_coe
/--
info: 'NullPenrose.Uniformization.confLinEquiv_symm_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.confLinEquiv_symm_coe
/--
info: 'NullPenrose.Uniformization.norm_confLinInv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.norm_confLinInv_le
/--
info: 'NullPenrose.Uniformization.dualPair_eq_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.dualPair_eq_inner
/--
info: 'NullPenrose.Uniformization.abs_dualPair_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.abs_dualPair_le
/--
info: 'NullPenrose.Uniformization.dualPair_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.dualPair_sub_left
/--
info: 'NullPenrose.Uniformization.dualPair_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.dualPair_smul_left
/--
info: 'NullPenrose.Uniformization.dualPair_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.dualPair_sub_right
/--
info: 'NullPenrose.Uniformization.norm_div_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.norm_div_le
/--
info: 'NullPenrose.Uniformization.abs_ddivMul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.abs_ddivMul_le
/--
info: 'NullPenrose.Uniformization.dualPair_ddiv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.dualPair_ddiv_eq_zero
/--
info: 'NullPenrose.Uniformization.first_moment_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.first_moment_bound
/-! ### `NullPenrose/Uniformization/TailContraction.lean` -/

/--
info: 'NullPenrose.Uniformization.integrableOn_const_div_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.integrableOn_const_div_pow
/--
info: 'NullPenrose.Uniformization.tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.tail_bound
/--
info: 'NullPenrose.Uniformization.exists_bound_of_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.exists_bound_of_tendsto_zero
/--
info: 'NullPenrose.Uniformization.tail_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.tail_step
/--
info: 'NullPenrose.Uniformization.tail_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.tail_vanish
/--
info: 'NullPenrose.Uniformization.backward_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.backward_unique
/--
info: 'NullPenrose.Uniformization.jacobi_tail_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.jacobi_tail_unique
/--
info: 'NullPenrose.Uniformization.rows_eq_of_jacobi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.rows_eq_of_jacobi
/--
info: 'NullPenrose.Uniformization.ray_coefficient_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.NullPenrose.Uniformization.ray_coefficient_le
