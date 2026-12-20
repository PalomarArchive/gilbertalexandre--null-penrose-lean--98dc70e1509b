# NullPenrose

Lean 4 and Mathlib v4.36.0 companion to [A Penrose inequality on a single null hypersurface](https://doi.org/10.5281/zenodo.25190377)
([Hexagon 2612.03266](https://hexagonmath.org/abs/2612.03266)).

[Gilbert Alexandre](https://orcid.org/0009-0000-3969-6226) · [Metadata](formalization.yaml) · [Palomar submission portal](https://submit.palomar-registry.org/)

## What the two cuts measure

On an expanding null cylinder, let the first cut have area `4πa²` and
nonnegative transverse expansion. Uniformize the last cut, writing its
metric as `R²γ` with γ the round metric. In that sky define

```
F = R³ (K + θp/2 + div Z + |Z|²/3 + ν)
E = ⟨F⟩/2,    D = ⟨n F⟩/2,    mν(a) = (a + ν a³)/2.
```

Here `⟨·⟩` denotes the normalized round area integral, n the unit direction
and `−3ν ≤ 0` the cosmological constant. For a terminal graph s = T(x),
the affine normalization gives θ = 2/R. The graph changes both transverse
expansion p and normal connection Z. Write W and pₛ for their level
values at s = T and q′ for the affine derivative of the level metric.
In round components, with Π the tangent projection and k = ∇T,

```
p = pₛ + (ΔT + 2⟨k,W⟩ − |k|²/R)/R²,
Z = ΠW − Π(q′(·,k))/(2R²) + ∇R/R.
```

The Hessian and q′ terms account for differentiating along the tilted
cut. The last term of Z comes from normalizing the null generator.
In F, the divergence and squared norm use the cut metric R²γ.

The first conclusion of
[`sheared_cone_penrose`](Challenge.lean) gives

```
|D| < E,    √(|D|² + mν(a)²) ≤ E.
```

Equality holds precisely when one boost brings the constrained fields on
the entire cylinder into the radial Schwarzschild or Schwarzschild–AdS
form. `FiniteCut.Sheet.Rest` spells out those fields in the original affine
coordinate, including the angular drift of the transverse expansion.
The result allows arbitrary shear between the cuts. It uses only the
dominant energy condition in the generating null direction.

The common technical issue in null Penrose arguments is how to relate a
finite area to an energy in a chosen sky. [Ludvigsen and Vickers](https://doi.org/10.1088/0305-4470/16/14/025)
take an affine parameter constant on the trapped cut, remove the inverse
square term in its optical expansion and normalize the limiting area.
[Bergqvist](https://doi.org/10.1088/0264-9381/14/9/013), equations (3.3) and
(4.7), recovers the area comparison without auxiliary spinors.
[Mars and Soria](https://arxiv.org/abs/1203.2872), §1, point out an
implicit restriction in the earlier argument. Here the normalization
takes place on the final cut and the first cut may have a different
affine distance on each generator.

[Mars and Soria](https://arxiv.org/abs/1511.06242)
compare the initial area with a Hawking energy limit along a distinguished
class of geodesic foliations. [Roesch](https://arxiv.org/abs/1609.02875)
introduces the geometric flux in Definition 1.4. After converting normalizations
this is the expression inside the parentheses above without the quadratic
connection or cosmological term. His variation argument uses a convexity
condition on the foliation (Theorem 1.1 and Definition 1.5).
[Sauter's thesis](https://doi.org/10.3929/ethz-a-005713669), §4.8,
equations (4.81)–(4.85), already gives the coefficient one third in a
shear-free vacuum exterior. Here the observation can be made at a finite
graph. The proof compares generators with different impact parameters,
so it works without a monotone mass along an interpolating foliation.

[Mars and Soria, §1, equation (1)](https://arxiv.org/abs/1511.06242)
state the null Penrose inequality for a weakly outer trapped cut S₀
as E_B ≥ √(|S₀|/(16π)). Their Theorems 1 and 3 bound the area by a
limiting Hawking energy. Identifying that limit with the energy of a
Bondi observer requires a further argument, for instance when the
distinguished geodesic foliation approaches large round spheres.

Here the asymptotically flat clauses give this inequality for a specific
class of expanding sheets. Orient the generators outwards to the past.
Then −n is future outward, so nonnegative initial p means nonpositive
future outward expansion. For |S₀| = 4πa² the bound
E ≥ √(|D|² + a²/4) implies E ≥ a/2 for the chosen observer.
The sheet must admit regular spherical cuts out to infinity, with a
strictly increasing luminosity radius and no caustic in this region.
The smooth theorem requires the radial profiles described below. The integral
theorem instead uses a weighted flux bound and angular convergence.
The identification with E_B uses the Bondi–Sachs equations, normalization
and limit hypotheses stated in the respective clauses. The results
do not assert that every asymptotically flat null hypersurface admits
such coordinates or obeys either set of asymptotic estimates.

## Reading the finite theorem

[Challenge](Challenge.lean) defines the geometry using Mathlib alone.
[Solution](Solution.lean) connects those definitions to the library. To
read the finite argument, start at `FiniteCut.Penrose` and its proof
`FiniteCut.penrose`. The next two conjuncts treat the asymptotic ends. The last ones test
explicit examples of the fit.

1. `Sheet` specifies a positive level metric q, an affine terminal graph T
   and its scale R. The terminal expansion equals `2/R`. Angular derivatives
   use the round connection on the tangent plane. Only a regular ambient
   extension of each field is used to take derivatives. Positivity of the
   metric is required on the closed sheet.
2. `Sheet.optics` computes the shape, null focusing and mixed Codazzi
   contractions. `Dominant` tests these against the normal connection W and
   transverse energy e. `Cross` is the differential equation for the weighted
   expansion p. The initial inequality is `p ≥ 0`. See
   [MetricCodazzi](NullPenrose/ShearedComplete/MetricCodazzi.lean) and
   [IntrinsicGauss](NullPenrose/ShearedComplete/IntrinsicGauss.lean).
3. [MetricParallel](NullPenrose/ShearedComplete/MetricParallel.lean)
   constructs a parallel coframe. Extending each ray beyond its last cut
   introduces a break term. The comparison proof keeps that term in the
   kernel identity. The first two selected theorems treat subcritical
   Schwarzschild rays, their logarithmic delay at the photon sphere and the
   Picone identity. The next three supply the global angular estimate,
   the Leray–Schauder argument and the round-generator case for delays
   of any amplitude. Continuation uses a continuous compact homotopy
   without boundary fixed points on a bounded open set star-convex about
   the seed. That seed is the unique initial fixed point in the set,
   and the derivative of the initial residual there is the identity.
   `SkyContinuation` gives the untruncated map for finitely many moving
   seams in a C² coframe. It proves existence for each parameter, a
   uniform gap from the critical impact and equivalence with the
   classical divergence and curl equations.
4. [PhysicalFit](NullPenrose/ShearedComplete/PhysicalFit.lean) proves
   `squares_for` at a fit and `squares` with the fit constructed internally.
   Its nonnegative terms control the area mismatch, the constant part of
   the fitting equation, initial pressure, matter and shear. Neither a fit
   nor moment integrability is a premise of `FiniteCut.Penrose`.
5. [MetricInvariant](NullPenrose/ShearedComplete/MetricInvariant.lean)
   uses every boost to obtain the invariant bound. The proof also gives
   integrability of the area, energy and dipole. The last step,
   [MetricRigidity](NullPenrose/ShearedComplete/MetricRigidity.lean),
   recovers all the fields in the given coordinates. The geometric
   [SpinScreen](NullPenrose/Characteristic/SpinScreen.lean) version uses a
   four-dimensional collar and computes the null curvature contractions,
   expansion and normal connection there. See also
   [GaugeAdmissible](NullPenrose/Characteristic/GaugeAdmissible.lean) for
   the change of generator clock and the energy and expansion conditions
   induced by the spacetime metric.

A guide to the coordinate formulas in `FiniteCut` follows. The same
letters are local to their definitions.

| Definition | Geometric reading |
| --- | --- |
| `area`, `div`, `J`, `jet` | The square root of the tangential determinant relative to round area, the round divergence, the area density times the raised normal connection, and the first angular derivatives of the screen metric in a round frame. |
| `Sheet.Cross`, `Sheet.Z`, `Sheet.pg` | Transport of the area density times p, the normalized normal connection on the graph, and its transverse expansion. In `Cross`, e is the mixed Einstein source. |
| `ℓ`, `ℓ'`, `hor`, `Γ` | The two coordinate vectors in the null plane, the angular lift and the Christoffel form with its last index lowered. |
| `AdSData` | G is the Fefferman–Graham metric, A the graph determined by φ, X the change to the Gaussian metric M, q its screen metric, T the affine graph parameter and W and Y the Maxwell form and dual. The boundary coefficients tt, ta and aa are read at z = 0. |
| `adsQ`, `radiation`, `polar`, `density`, `chargeOf` | Initial charge magnitude, contraction of the two-form with the generator, angular flux, flux per area on a tilted section and its integral. The derivative of the cut height accounts for the tilt. |
| `Bondi`, `IntegralBondi` | h is the angular metric divided by r², w the connection, J the angular source, j and e the scalar sources and p the transverse expansion. In the smooth equations z = r²p + r. The limiting pair consists of an energy and a three-vector. |
| `Resolution` | E is twice the observed energy before adding terminal Coulomb energy. N fixes the angular moments. Each Boolean value selects a class of constrained sheets, and both have the same unattained supremum a. |

## Further results and boundaries

**Uniformization.** `ClassicalUniformization` proves Lemma 13 for small
non-zonal Hölder perturbations of the round sphere in every specified
order and exponent. It fixes the six conformal Killing modes and gives
existence, local uniqueness and estimates for the diffeomorphism.
[SobolevUniformization](NullPenrose/Uniformization/SobolevUniformization.lean)
contains the Sobolev result. The separate [global theorem](NullPenrose/Uniformization/GlobalUniformization.lean)
applies to every positive symmetric tangent metric on the two-sphere.
For k ≥ 1, a C^(k+5) metric admits a C^(k+2) conformal relabeling.
Its statement appears in the third comparison as `GlobalUniformization`.

[CutUniformized](NullPenrose/Characteristic/CutUniformized.lean) uses this
result with k = 4. From a spacetime segment in adapted coordinates with
a C⁹ terminal metric, `Segment.finite` constructs the sky and gives the
invariant bound and equality criterion. The generators may have a
nonaffine parameter. Construction of an open spacetime development from
characteristic data is a further problem.

**Complete generators.** [D3Inequality](NullPenrose/ShearedComplete/D3Inequality.lean)
proves the uncharged estimate and its equality criterion for smooth
coframes and finite families of moving layers. The hypotheses include
continuous momentum across each break, the energy condition and
integrability of the cost. The fit and square integrability follow.
The equality conclusion imposes matching at every break on almost every ray.

[MaximalTrace](NullPenrose/MaximalTrace.lean) uses the upper estimate
on the divergence at maxima of the fitted one-form. The trace correction
can vary from one maximum point to another.

**Sharpness and charge.** `tau_one_third_sharpness` verifies the equations
of the deformed axisymmetric cuts, failure for every smaller coefficient
and monotonicity in the future cone. [AffineSharpness](NullPenrose/ShearedComplete/AffineSharpness.lean)
realizes the counterexamples in the same screen metric as the finite theorem.
The induced connection, Gaussian curvature and pressure give the measured
density, including the polar values. Its integral falls below the proposed
bound at τ < 1/3 and exceeds it at 1/3 on the same sheet.

The first clause of `charged_threshold_and_resolution`,
`FiniteCut.Charged`, takes arbitrary shear, the two Maxwell closure laws and
the dominant energy condition for the remaining matter. It integrates the
two fluxes on the tilted graph. [RNFlatprice](NullPenrose/ShearedComplete/RNFlatprice.lean)
and [ChargedSharp](NullPenrose/Restart/ChargedSharp.lean) give the price and
restart estimates. [MaxwellInvariant](NullPenrose/ShearedComplete/MaxwellInvariant.lean)
passes to the total charge and invariant mass. Equality requires the area
radius to be at least the extremal radius. [MaxwellFields](NullPenrose/ShearedComplete/MaxwellFields.lean)
characterizes it by the dyonic Reissner–Nordström fields in a single rest
frame, including the drift and Coulomb terms in the original affine pressure.
This leaves the transverse Maxwell data free.
[MaxwellOptimal](NullPenrose/Characteristic/MaxwellOptimal.lean)
and [MaxwellReturn](NullPenrose/Characteristic/MaxwellReturn.lean)
apply the estimate and equality criterion to a spacetime two-form and
its Hodge dual. The transverse components cancel in the relevant stress
contractions.
[LayerRealized](NullPenrose/Restart/LayerRealized.lean) supplies the second
clause, with smooth examples approaching the threshold at every fixed
positive affine duration and attaining it precisely in the allowed range.

The third clause, `FiniteCut.Resolution`, gives the same unattained
supremum in two classes for every finite number of measured modes.
[ResolutionUpper](NullPenrose/ShearedComplete/ResolutionUpper.lean)
uses just the two monopoles for the strict bound once the terminal
geometry is fixed. For ν ≥ 0 and 0 < Q < a₀ < R, both classes prescribe
a round terminal cut of radius R, curvature 1/R², zero normal connection
and divergence, and metric derivative 2R times the unit sphere metric.
This fixes the terminal shear to zero. The larger class admits interior
shear and flux subject to the uncharged energy condition, nonnegative
initial pressure, cross-focusing and the terminal electric energy bound.
Equality would force a zero electric monopole.
[ResolutionSupremum](NullPenrose/ShearedComplete/ResolutionSupremum.lean)
constructs smooth purely electric sheets approaching that bound, with
zero initial pressure. Their pressure solves cross-focusing throughout
the cylinder. The graph readings are the measured electric component
and transverse expansion, tested against every polynomial up to degree N.
The resulting uncorrected density is R₀ + R₀²p + νR₀³. Propagation
contributes G²(1/u − 1/R₀). These are constraint results. A smooth
electrovacuum development in an open neighborhood and the transverse
shear at the corner require additional geometric work.

For comparison, [Khuri, Weinstein and Yamada](https://doi.org/10.4310/jdg/1500084023),
Theorem 1.1, bound the ADM mass of asymptotically flat Riemannian data
with an outermost minimal boundary, source-free Maxwell constraints
and area radius at least the absolute charge. In the case ν = 0, the
same expression (a + Q²/a)/2 occurs here on that branch. Below |Q|
the null threshold stays at |Q|. The branch matters even for initial
data, as [Weinstein and Yamada](https://doi.org/10.1007/s00220-005-1355-0),
Theorem 1, show by a counterexample to the unrestricted formula.
The null theorem concerns a finite observation and a single initial
sphere. This comparison leaves priority among charged null bounds open.

The remaining clauses of `charged_threshold_and_resolution` locate the
outer photon sphere of a subextremal or extremal Reissner–Nordström
metric, identify the unique minimizing radius, prove the bound on
`RadialEMCone` and exhibit an attaining radial cone. A separate
shear-free graph estimate uses `cutDensity`. Here each ray has unit
radial speed, r²P and r²B are conserved along each generator,
r²W obeys the mixed equation and e ≥ P² + B². These restrictions
give the stronger bound E ≥ √(|D|² + ((a + νa³ + Q²/a)/2)²) even
below the extremal radius. Equality for the minimized bound requires
a radius at or above extremality and the stated boosted radial data.

**Limits.** [BondiPenrose](NullPenrose/Uniformization/BondiPenrose.lean)
passes from finite estimates to the limiting charge under the luminosity
evolution and cut-identification hypotheses. For the negative cosmological
constant, [FGFinite](NullPenrose/Uniformization/FGFinite.lean) relates the
finite observations to the Fefferman–Graham boundary charge using a null
graph and consistent finite segments. The geometric identifications,
regularity and asymptotic assumptions of these results matter.
The second clause of `sheared_cone_penrose`, `FiniteCut.AdS`, starts
from smooth Fefferman–Graham coefficients with the boundary trace
condition and a null graph. It uses local metric-preserving transitions
to a Gaussian null sheet with nonnegative initial pressure. The Maxwell
field and its dual extend to the boundary. The residual stress satisfies
the energy condition. The zero field gives the uncharged case.
[FGMaxwellBoost](NullPenrose/Uniformization/FGMaxwellBoost.lean)
proves the charged mass bound in the specified boosted coordinates.
[FGRestSchwarzschild](NullPenrose/Uniformization/FGRestSchwarzschild.lean)
identifies equality in the invariant bound with the extremality
restriction and the radial constrained fields in a rest sky.
The proof recovers the initial affine speed, constructs the cuts
and proves convergence of the four-momentum for every coefficient τ.
[FGWarpedChargedWitness](NullPenrose/Uniformization/FGWarpedChargedWitness.lean)
realizes every boundary energy at or above (a + a³/L² + Q²/a)/2 for
a given initial radius a and charge magnitude Q, with zero dipole.

The third clause, `FiniteCut.Bondi`, begins with the luminosity equations
on one smooth sheet, a graph of nonnegative pressure, and smooth profiles
in the inverse radius. The angular metric perturbation and connection
are of order 1/r, both scalar fluxes of order 1/r⁴, and the renormalized
pressure is bounded. [BondiSmoothEnd](NullPenrose/Uniformization/BondiSmoothEnd.lean)
derives integrable variation of the projected charge, constructs aligned
conformal skies and proves the timelike mass bound and the common limit
for all fixed weights. With Bondi–Sachs variables satisfying their radial
equations and normalization at infinity, the mass aspect has that same
four-momentum whenever it converges in L¹. [BondiObservation](NullPenrose/Uniformization/BondiObservation.lean)
characterizes equality. The graph pressure and exterior flux vanish,
and the metric and normal connection agree with a Schwarzschild
exterior after passing to the rest frame.
[BondiCoulombReading](NullPenrose/Uniformization/BondiCoulombReading.lean)
adds the dyonic bound and its equality criterion. This compares the
metric, connection and Maxwell readings with a Reissner–Nordström
exterior after a constant duality rotation. Equality forces the charge
magnitude to be at most the initial area radius.

The last comparator statement includes `FiniteCut.IntegralBondi`.
[SachsCylinderEnd](NullPenrose/Uniformization/SachsCylinderEnd.lean)
uses weak convergence of the angular metric, one weighted radial
integral and the luminosity equations. It proves finite variation
of the four-momentum, agreement with conformal measurements and the
normalized Bondi–Sachs limit, and both mass bounds for a matching
Gaussian sheet. The reconstruction derives the focusing, connection and
transverse equations from the metric and the outgoing Einstein row.
The charged bound uses the fluxes of a two-form and
its Hodge dual on the initial cut. This argument does not require
smooth profiles at infinity.

## Reproducing the checks

From this directory with the pinned toolchain and Comparator installed, run

```fish
lake exe cache get
lake build --wfail
lake build Challenge
lake comparator --paranoid
```

The default build checks the library, Solution and the guarded axiom prints.
The separate Mathlib-only [Challenge](Challenge.lean) contains eight statement
placeholders as permitted by Palomar Policy v10. It is never imported by the
proofs. [Comparator](comparator.json) compares each statement to its proof in
[Solution](Solution.lean) and permits only `propext`, `Classical.choice` and
`Quot.sound`. The sharded `AxiomAudit` modules check library exports. Solution
checks its own exports. In the full source checkout, run
`python3 -B ../../audit_lean_exports.py` after building to compare the guarded
names with the Lean environment.

Lean 4.36 follows the constants used by each statement and compares their
definitions recursively (`Lake.Check.Compare.loop`). The comparator's
`definition_names` field lists definition holes. It is empty because the
statement file supplies all its definitions.

Sandboxed Comparator needs Linux namespaces. For local six-kernel checks,
the supplied preflight harness adds Nanoda and Con-Ron to its temporary
configuration and runs without OS sandboxing. Only use that mode on trusted
inputs.
