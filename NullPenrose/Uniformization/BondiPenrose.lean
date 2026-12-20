module

public import NullPenrose.Uniformization.BondiArea
public import NullPenrose.Characteristic.ShearedInvariant

/-!
# The invariant finite inequality on luminosity cuts

The finite sheared sheet is expressed in a round terminal sky. Its
generator map takes the physical area distribution to the fixed
generator distribution. The pressure rescales with the affine
normalization. These identifications give the measured integrands and
transfer the invariant finite inequality to the Bondi limit.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi


open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

variable {α : Exponent} [S : FunctionScale α]

open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance

variable {r : ℝ} {e : E} {F : AngularData}

/-- A terminal cut of a finite physical sheet, expressed in the
generator labels of the luminosity end. The finite affine frame has
expansion `2 / R`, where `R = r ρ` is the radius in its round sky. -/
structure CutRepresentation (r : ℝ) (e : E) (F : AngularData) where
  sheet : Physical
  generator : ℝ × ℝ → Sph
  direction : ∀ ω : ℝ × ℝ, changeSky e (pt (generator ω)) = nVec ω.1 ω.2
  radial : ∀ᵐ ω ∂skyProb, sheet.fitted.R (nVec ω.1 ω.2) = r * radius e (generator ω)
  curvature : ∀ᵐ ω ∂skyProb, r ^ 2 * sheet.fitted.Kg ω.1 ω.2 = 1 + F.k (generator ω)
  pressure : ∀ᵐ ω ∂skyProb, r ^ 2 * sheet.fitted.pg 0 ω.1 ω.2 =
    radius e (generator ω) * (F.z (generator ω) - r)
  divergence : ∀ᵐ ω ∂skyProb, divS sheet.fitted.Z ω.1 ω.2 =
    radius e (generator ω) ^ 2 * F.div (generator ω)
  square : ∀ᵐ ω ∂skyProb, sheet.fitted.Z (nVec ω.1 ω.2) ⬝ᵥ sheet.fitted.Z (nVec ω.1 ω.2) =
    radius e (generator ω) ^ 2 * F.sq (generator ω)

namespace CutRepresentation

variable (X : CutRepresentation r e F) {A : M}

/-- The area conversion follows from the luminosity determinant and
the sky diffeomorphism. The generator map is the inverse sky action. -/
lemma area (hA : UnitArea A) (he : Uniformizes A e) (hd : PositiveDiffeo (changeSky e)) :
    MeasurePreserving X.generator
      (skyProb.withDensity fun ω => ENNReal.ofReal ((radius e (X.generator ω)) ^ 2))
      skyMeasure := by
  obtain ⟨φ,_,_,hφ,_⟩ := hd.inverse
  have hx : X.generator = φ.symm ∘ skyPt := by
    funext ω
    apply φ.injective
    rw [Function.comp_apply, φ.apply_symm_apply]
    exact sph_ext ((hφ _).trans (X.direction ω))
  rw [hx]
  exact generator_area hA he hφ

lemma area_integral (hA : UnitArea A) (he : Uniformizes A e) (hd : PositiveDiffeo (changeSky e))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Sph → Y} (hf : Integrable f skyMeasure) :
    (∫ x, f x ∂skyMeasure) =
      ∫ ω, radius e (X.generator ω) ^ 2 • f (X.generator ω) ∂skyProb := by
  have hm : Measurable (fun ω => ENNReal.ofReal ((radius e (X.generator ω)) ^ 2)) :=
    (((radius e).sf.continuous.measurable.comp (X.area hA he hd).measurable).pow_const 2).ennreal_ofReal
  have hg := hf.aestronglyMeasurable
  rw [← (X.area hA he hd).map_eq] at hg ⊢
  rw [integral_map (X.area hA he hd).measurable.aemeasurable hg,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

lemma density_identity :
    ∀ᵐ ω ∂skyProb, X.sheet.fitted.measured 0 ω.1 ω.2 =
      radius e (X.generator ω) ^ 3 * F.aspect r (1/3) (X.generator ω) := by
  filter_upwards [X.radial, X.curvature, X.pressure, X.divergence, X.square]
    with ω hr hk hp hd hs
  simp only [Momentum.FittedMomentumCone.measured, hr, hd, hs, AngularData.aspect]
  linear_combination r * radius e (X.generator ω) ^ 3 * hk +
    radius e (X.generator ω) ^ 2 * hp

theorem observation (hA : UnitArea A) (hu : Uniformizes A e) (hd : PositiveDiffeo (changeSky e))
    {Q : ℝ × Fit.E3}
    (h : IsCharge (fun x => Real.exp (e.1 x)) (fun x => CK.lift (changeSky e (pt x)))
      (F.aspect r (1/3)) Q) :
    X.sheet.fitted.fixedEnergy 0 = Q.1 ∧ X.sheet.dipole 0 = Q.2 := by
  have he := (X.area_integral hA hu hd h.time.int).symm.trans h.time.eq
  have hv := (X.area_integral hA hu hd h.space.int).symm.trans h.space.eq
  constructor
  · have ht : (∫ ω : ℝ × ℝ, X.sheet.fitted.measured 0 ω.1 ω.2 ∂skyProb) = 2 * Q.1 := by
      refine (integral_congr_ae ?_).trans he
      filter_upwards [X.density_identity] with ω hω
      rw [hω, smul_eq_mul, radius_apply]
      ring
    rw [Momentum.FittedMomentumCone.fixedEnergy, ht]
    ring
  have ht : (∫ ω : ℝ × ℝ, X.sheet.fitted.measured 0 ω.1 ω.2 •
      (WithLp.toLp 2 (nVec ω.1 ω.2) : Fit.E3) ∂skyProb) = (2:ℝ) • Q.2 := by
    refine (integral_congr_ae ?_).trans hv
    filter_upwards [X.density_identity] with ω hω
    have hn := X.direction ω
    simp only [hω, hn, radius_apply, smul_smul]
    congr 1
    ring
  rw [Physical.dipole, SkyMomentum.dipole, ht, smul_smul]
  norm_num

theorem bound (hA : UnitArea A) (hu : Uniformizes A e) (hd : PositiveDiffeo (changeSky e))
    {Q : ℝ × Fit.E3}
    (h : IsCharge (fun x => Real.exp (e.1 x)) (fun x => CK.lift (changeSky e (pt x)))
      (F.aspect r (1/3)) Q) :
    Real.sqrt (‖Q.2‖ ^ 2 + (X.sheet.aC / 2) ^ 2) ≤ Q.1 := by
  have hh := X.sheet.thm_invariant (le_refl (0:ℝ))
  rw [(X.observation hA hu hd h).1, (X.observation hA hu hd h).2] at hh
  simpa only [FiniteInequality.mν, zero_mul, add_zero] using hh

end CutRepresentation

namespace Evolution

/-- Finite sheets ending at the exterior cuts in each nearby aligned
uniformization. Only terminal metric and null fields are matched. -/
def TerminalSheets (X : Evolution) (aC : ℝ → ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ᶠ r in atTop, ∀ e : E, Uniformizes (X.A r) e →
    PositiveDiffeo (changeSky e) → ‖e‖ ≤ K * X.H r → Aligned e (K * X.H r) →
    ∃ C : CutRepresentation r e (X.F r), C.sheet.aC = aC r

variable {X : Evolution} {a : ℝ}

/-- Invariant inequality at infinity with a converging initial area
radius. Each finite bound is produced by the sheared-sheet theorem. -/
theorem Solves.bondi_bound_of_tendsto (h : X.Solves a) {aC : ℝ → ℝ} {m : ℝ}
    (hs : X.TerminalSheets aC) (hl : Tendsto aC atTop (𝓝 m)) :
    Real.sqrt (‖X.dipole‖ ^ 2 + (m / 2) ^ 2) ≤ X.energy := by
  obtain ⟨K,hK,e,Y,hE,hD,hc,he,_⟩ := h.luminosity_end (1/3)
  have hb : ∀ᶠ r in atTop, Real.sqrt (‖Y.Dv r‖ ^ 2 + (aC r / 2) ^ 2) ≤ Y.En r := by
    filter_upwards [hs K hK, he, eventually_gt_atTop a] with r hr ht ha
    obtain ⟨C,hC⟩ := hr (e r) ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
    have hi := C.bound (Q := (Y.En r, Y.Dv r))
      (h.section_geom r ha).determinant ht.1 ht.2.1 (hc r)
    rw [hC] at hi
    exact hi
  have hv := Y.bondi_bound hl hb
  unfold LuminosityEnd.DB LuminosityEnd.EB at hv
  rw [hE,hD] at hv
  exact hv

/-- Theorem 14 with a fixed source sphere. -/
theorem Solves.bondi_bound (h : X.Solves a) {aC : ℝ}
    (hs : X.TerminalSheets (fun _ => aC)) :
    Real.sqrt (‖X.dipole‖ ^ 2 + aC ^ 2 / 4) ≤ X.energy := by
  rw [show aC ^ 2 / 4 = (aC / 2) ^ 2 by ring]
  exact h.bondi_bound_of_tendsto hs tendsto_const_nhds

end Evolution

end NullPenrose.Uniformization.Bondi
