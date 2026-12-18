module

public import NullPenrose.Schwarzschild
public import NullPenrose.Matrix2x2
public import NullPenrose.Green
public import NullPenrose.Picone
public import NullPenrose.Squares
public import NullPenrose.BochnerFit
public import NullPenrose.FiniteInequality

/-!
# Axiom audit

Every exported theorem must depend only on `propext`, `Classical.choice` and `Quot.sound`
(no `sorryAx`, no `Lean.ofReduceBool`, no custom axioms). Each check is wrapped in
`#guard_msgs`, so `lake build` fails if the axiom set of any listed theorem ever changes.
-/

@[expose] public section

/-! ## Layer 0: Schwarzschild ray calculus and photon-sphere delay -/

/-- info: 'NullPenrose.Schwarzschild.photon_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.photon_sphere
/-- info: 'NullPenrose.Schwarzschild.photon_sphere_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.photon_sphere_attained
/-- info: 'NullPenrose.Schwarzschild.subcritical_positivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.subcritical_positivity
/-- info: 'NullPenrose.Schwarzschild.comparison_ray_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.comparison_ray_exists
/-- info: 'NullPenrose.Schwarzschild.IsRay.hasDerivAt_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.IsRay.hasDerivAt_f
/-- info: 'NullPenrose.Schwarzschild.IsRay.hasDerivAt_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.IsRay.hasDerivAt_g
/-- info: 'NullPenrose.Schwarzschild.IsRay.deriv2_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.IsRay.deriv2_g
/-- info: 'NullPenrose.Schwarzschild.IsRay.d_sq_deriv_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.IsRay.d_sq_deriv_k
/-- info: 'NullPenrose.Schwarzschild.IsRay.deriv2_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.IsRay.deriv2_f
/-- info: 'NullPenrose.Schwarzschild.Subcrit.intercept_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.Subcrit.intercept_le
/-- info: 'NullPenrose.Schwarzschild.intercept_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.intercept_zero
/-- info: 'NullPenrose.Schwarzschild.Subcrit.delay_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.Subcrit.delay_quadratic
/-- info: 'NullPenrose.Schwarzschild.Subcrit.travel_two_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.Subcrit.travel_two_log
/-- info: 'NullPenrose.Schwarzschild.Subcrit.delay_ratio_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.Subcrit.delay_ratio_log
/-- info: 'NullPenrose.Schwarzschild.Subcrit.Lker_ge_crit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.Subcrit.Lker_ge_crit
/-- info: 'NullPenrose.Schwarzschild.Subcrit.Lker_le_two_lker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.Subcrit.Lker_le_two_lker
/-- info: 'NullPenrose.Schwarzschild.Subcrit.momentK_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.Subcrit.momentK_ge
/-- info: 'NullPenrose.Schwarzschild.Subcrit.momentK_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Schwarzschild.Subcrit.momentK_unbounded

/-! ## Layer 1: 2×2 conformal algebra -/

/-- info: 'NullPenrose.Matrix2x2.det_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Matrix2x2.det_eq
/-- info: 'NullPenrose.Matrix2x2.toC_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Matrix2x2.toC_mulVec
/-- info: 'NullPenrose.Matrix2x2.J_mul_mul_J' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Matrix2x2.J_mul_mul_J
/-- info: 'NullPenrose.Matrix2x2.plus_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Matrix2x2.plus_eq_zero
/-- info: 'NullPenrose.Matrix2x2.seam_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Matrix2x2.seam_jump
/-- info: 'NullPenrose.Matrix2x2.seam_jump_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Matrix2x2.seam_jump_general
/-- info: 'NullPenrose.Matrix2x2.no_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Matrix2x2.no_atom
/-- info: 'NullPenrose.Matrix2x2.hasDerivAt_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Matrix2x2.hasDerivAt_det
/-- info: 'NullPenrose.Matrix2x2.hasDerivAt_det_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Matrix2x2.hasDerivAt_det_second
/-- info: 'NullPenrose.Matrix2x2.slots_A0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Matrix2x2.slots_A0
/-- info: 'NullPenrose.Matrix2x2.slots_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Matrix2x2.slots_sigma

/-! ## Layer 2: Green primitive, Dirichlet kernel, Picone identity -/

/-- info: 'NullPenrose.Green.hasDerivAt_V_div_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Green.hasDerivAt_V_div_g
/-- info: 'NullPenrose.Green.hasDerivAt_V₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Green.hasDerivAt_V₁
/-- info: 'NullPenrose.Green.D2_V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Green.D2_V
/-- info: 'NullPenrose.Green.hasDerivAt_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Green.hasDerivAt_flux
/-- info: 'NullPenrose.Green.Q_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Green.Q_orthogonal
/-- info: 'NullPenrose.Green.Q_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Green.Q_capacity
/-- info: 'NullPenrose.Green.greenSol_eq_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Green.greenSol_eq_split
/-- info: 'NullPenrose.Green.hasDerivAt_greenDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Green.hasDerivAt_greenDeriv
/-- info: 'NullPenrose.Picone.picone_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Picone.picone_pointwise
/-- info: 'NullPenrose.Picone.picone_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Picone.picone_total
/-- info: 'NullPenrose.Picone.picone_integrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Picone.picone_integrated
/-- info: 'NullPenrose.Picone.flux_tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Picone.flux_tendsto_atTop
/-- info: 'NullPenrose.Picone.flux_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Picone.flux_tendsto_zero

/-! ## Layer 3: sum of squares -/

/-- info: 'NullPenrose.Squares.cone_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Squares.cone_nonneg
/-- info: 'NullPenrose.Squares.matter_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Squares.matter_square
/-- info: 'NullPenrose.Squares.Q_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Squares.Q_shift
/-- info: 'NullPenrose.Squares.thm_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Squares.thm_squares
/-- info: 'NullPenrose.Squares.energy_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Squares.energy_ge
/-- info: 'NullPenrose.Squares.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.Squares.rigidity

/-! ## A priori half of `thm:fit` -/

/-- info: 'NullPenrose.BochnerFit.bochner_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.BochnerFit.bochner_max
/-- info: 'NullPenrose.BochnerFit.FitData.bochner_apriori_confinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.BochnerFit.FitData.bochner_apriori_confinement
/-- info: 'NullPenrose.BochnerFit.Lker_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.BochnerFit.Lker_zero
/-- info: 'NullPenrose.BochnerFit.round_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.BochnerFit.round_moment
/-- info: 'NullPenrose.BochnerFit.round_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.BochnerFit.round_seed

/-! ## Layer 4: tail, balance, Lorentz boost, sharpness -/

/-- info: 'NullPenrose.FiniteInequality.tail_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.FiniteInequality.tail_integral
/-- info: 'NullPenrose.FiniteInequality.terminal_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.FiniteInequality.terminal_cost
/-- info: 'NullPenrose.FiniteInequality.terminal_cost_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.FiniteInequality.terminal_cost_ge
/-- info: 'NullPenrose.FiniteInequality.power_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.FiniteInequality.power_mean
/-- info: 'NullPenrose.FiniteInequality.cosmological_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.FiniteInequality.cosmological_identity
/-- info: 'NullPenrose.FiniteInequality.balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.FiniteInequality.balance
/-- info: 'NullPenrose.FiniteInequality.lorentz_invariant_mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.FiniteInequality.lorentz_invariant_mass_bound
/-- info: 'NullPenrose.FiniteInequality.thm_finite_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.FiniteInequality.thm_finite_inequality
/-- info: 'NullPenrose.FiniteInequality.quartic_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.FiniteInequality.quartic_excess
/-- info: 'NullPenrose.FiniteInequality.tau_one_third_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NullPenrose.FiniteInequality.tau_one_third_sharp
