module

public import NullPenrose.Uniformization.SobolevEvolution
public import NullPenrose.Uniformization.SobolevUniformization

/-!
# The common Bondi limit

Every aligned family works simultaneously for all fixed values of
the coefficient of the connection square. The normalized moments
and the measured four-vectors are actual integrals on generator
space. Their integrability and all asymptotic estimates follow
from the classical luminosity hypotheses.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff


/-- The four translation integrals with the normalization of Theorem 14. -/
def integralCharge (ρ : Sph → ℝ) (F : Sph → Fit.E3) (z : Sph → ℝ) : ℝ × Fit.E3 :=
  ((∫ x, ρ x * z x ∂skyMeasure) / 2,
    (2:ℝ)⁻¹ • (∫ x, (ρ x * z x) • F x ∂skyMeasure))

lemma integralCharge_eq {ρ : Sph → ℝ} {F : Sph → Fit.E3} {z : Sph → ℝ} {P : ℝ × Fit.E3}
    (h : IsCharge ρ F z P) : integralCharge ρ F z = P := by
  unfold integralCharge
  rw [h.time.eq, h.space.eq, inv_smul_smul₀ (two_ne_zero' ℝ), mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]

section Limit

variable {α : Exponent} [S : FunctionScale α] {B : Evolution} {b : ℝ}

/-- The gauge choice can be made once, independently of τ. -/
theorem measured_tendsto (h : B.Solves b) (e : ℝ → E) {K : ℝ} (hK : 0 < K)
    (he : ∀ᶠ r in atTop, Aligned (e r) (K * B.H r)) (τ : ℝ) :
    Tendsto (fun r => (B.F r).measured r τ (e r)) atTop (𝓝 (B.energy, B.dipole)) := by
  obtain ⟨R,hR,hs⟩ := h.exterior
  have hrate := h.rates hR hs
  let C := (1 + |τ|) * B.D.sectionCost
  have hz := chargeError_tendsto (chargeFactor * K * C) (chargeFactor * C)
    hrate.metric hrate.connection hrate.aspect hrate.projection
  have ht : Tendsto (fun r => (B.F r).measured r τ (e r) - B.normalized r) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun r => norm_nonneg _) ?_ hz
    filter_upwards [he, eventually_gt_atTop R] with r hr hr'
    have hd := (h.section_geom r (hR.trans hr')).estimates (hs r hr')
    rw [Evolution.normalized, translation_apply]
    exact hd.error B.D.sectionCost_pos (norm_nonneg _)
      (hrate.positive.trans hr').le hK.le hr
  simpa only [sub_add_cancel, zero_add] using ht.add h.normalized_tendsto

end Limit

abbrev GaugeAt (p : Ex) := @Sky.E (Sobolev.alpha p) (Sobolev.scale p)

def radiusAt {p : Ex} (e : GaugeAt p) : Sph → ℝ :=
  fun x => Real.exp (Sobolev.values e.1 x)

def skyAt {p : Ex} (e : GaugeAt p) : V3 → V3 :=
  @changeSky (Sobolev.alpha p) (Sobolev.scale p) e

namespace Fields

variable (X : Fields)

def normalized (r : ℝ) := integralCharge (fun _ => 1) (fun x => (x:Fit.E3)) (X.z.atPoint r)

def physical (ρ : ℝ → Sph → ℝ) (F : ℝ → V3 → V3) (τ r : ℝ) :=
  integralCharge (ρ r) (fun x => CK.lift (F r (pt x))) (X.aspect τ r)

def size (p : Ex) (r : ℝ) := ‖X.g.sky p r - sphereAt p‖

/-- An aligned choice on the exterior, with one constant for the
radius, angular map, angular derivative and spatial weights. -/
def AlignedFamily (p : Ex) (e : ℝ → GaugeAt p) : Prop :=
  let _s := Sobolev.scale p
  ∃ K > 0, ∀ᶠ r in atTop, Uniformizes (X.g.sky p r) (e r) ∧
    PositiveDiffeo (changeSky (e r)) ∧ ‖e r‖ ≤ K * X.size p r ∧
    Aligned (e r) (K * X.size p r)

lemma normalized_eq {r : ℝ} {F : ℝ → AngularData} (p : Ex)
    (hF : X.Represents r (F r)) :
    let _s := Sobolev.scale p
    X.normalized r = (X.endData p F).normalized r := by
  let s := Sobolev.scale p
  have he : (X.endData p F).F r = F r := rfl
  dsimp only
  unfold normalized
  rw [← funext hF.z, ← he]
  exact integralCharge_eq ((X.endData p F).normalized_charge r)

lemma physical_eq {r : ℝ} {F : ℝ → AngularData} {p : Ex} (e : ℝ → GaugeAt p)
    (hF : X.Represents r (F r)) (τ : ℝ) :
    let _s := Sobolev.scale p
    X.physical (fun t => radiusAt (e t)) (fun t => skyAt (e t)) τ r =
      (F r).measured r τ (e r) := by
  let s := Sobolev.scale p
  dsimp only
  unfold physical
  rw [← hF.aspect]
  exact integralCharge_eq ((F r).isCharge r τ (e r))


/-- The normalized moments have integrable densities on every cut. -/
lemma normalized_integrals (r : ℝ) :
    IsCharge (fun _ => 1) (fun x => (x : Fit.E3)) (X.z.atPoint r) (X.normalized r) := by
  constructor
  · simp only [normalized, integralCharge, one_mul]
    exact (Avg.of_int (X.z.integrable r)).congr (fun _ => rfl) (by ring)
  simp only [normalized, integralCharge, one_mul, smul_inv_smul₀ (two_ne_zero' ℝ)]
  exact Avg.of_int (integrable_of_cont ((X.z.point_cont r).smul continuous_subtype_val))

/-- A conformal sky directly in terms of the smooth metric coefficients. -/
structure AlignedCut (p : Ex) (d r : ℝ) (ρ : Sph → ℝ) (F : V3 → V3) : Prop where
  positive : ∀ x, 0 < ρ x
  diffeo : PositiveDiffeo F
  pullback : ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
    (∑ i, (∑ j, (X.g j i).atPoint r x * u j) * v i) =
      ρ x ^ 2 * (fderiv ℝ F (pt x) u ⬝ᵥ fderiv ℝ F (pt x) v)
  radius : Sobolev.WBound p d (fun x => ρ x - 1)
  direction : ∀ i, Sobolev.WBound2 p d (fun x => F (pt x) i - pt x i)
  spatial : ∀ i, Sobolev.WBound p d (fun x => ρ x * F (pt x) i - pt x i)

lemma aligned_cut {p : Ex} {d r : ℝ} {e : GaugeAt p}
    (hu : @Uniformizes (Sobolev.alpha p) (Sobolev.scale p) (X.g.sky p r) e)
    (hd : PositiveDiffeo (skyAt e))
    (ha : @Aligned (Sobolev.alpha p) (Sobolev.scale p) e d) :
    X.AlignedCut p d r (radiusAt e) (skyAt e) := by
  let s := Sobolev.scale p
  refine ⟨fun _ => Real.exp_pos _, hd, fun x u v h₁ h₂ => ?_, ?_,
    Sobolev.angle_bound ha, fun i => ?_⟩
  · have he := hu x u v h₁ h₂
    simp only [dotProduct, mat_apply, ← (X.g.sky_extends p r).eq, two_mul, Real.exp_add] at he
    rw [sq]
    exact he
  · have hv := Sobolev.WBound.of_norm ha.1
    change Sobolev.WBound p d (fun x => (radius e - 1) x) at hv
    simp only [Scalar.sub_apply, radius_apply, Scalar.one_apply] at hv
    exact hv
  have hv := Sobolev.WBound.of_norm ((norm_le_pi_norm _ i).trans ha.2.2.2)
  change Sobolev.WBound p d (fun x => (spatial e - direction) i x) at hv
  simp only [Pi.sub_apply, Scalar.sub_apply, spatial_apply, direction_apply] at hv
  exact hv

namespace Solves

variable {X} {p : Ex} {a : ℝ} (h : X.Solves p a)

include h

theorem choose_aligned : ∃ e, X.AlignedFamily p e := by
  let s := Sobolev.scale p
  obtain ⟨R, hR, hs⟩ := h.exterior
  have hb := h.evolution hR hs
  obtain ⟨K,hK,e,_,_,_,_,he,_⟩ := hb.luminosity_end 0
  exact ⟨e,K,hK,he⟩

theorem common_limit :
    ∃ P : ℝ × Fit.E3, Tendsto X.normalized atTop (𝓝 P) ∧
      ∀ e, X.AlignedFamily p e → ∀ τ,
        Tendsto (X.physical (fun t => radiusAt (e t)) (fun t => skyAt (e t)) τ)
          atTop (𝓝 P) := by
  let s := Sobolev.scale p
  obtain ⟨R, hR, hs⟩ := h.exterior
  let F := h.cuts hR hs
  let B := X.endData p F
  have hb : B.Solves R := h.evolution hR hs
  refine ⟨(B.energy,B.dipole),hb.normalized_tendsto.congr' ?_, fun e he τ => ?_⟩
  · filter_upwards [eventually_ge_atTop R] with r hr
    exact (X.normalized_eq (F := F) p (h.represents_cuts hR hs hr)).symm
  obtain ⟨K,hK,he⟩ := he
  refine (measured_tendsto hb e hK (he.mono fun _ hx => hx.2.2.2) τ).congr' ?_
  filter_upwards [eventually_ge_atTop R] with r hr
  exact (X.physical_eq (F := F) e (h.represents_cuts hR hs hr) τ).symm

theorem size_rate : Tendsto (fun r => Real.sqrt r * X.size p r) atTop (𝓝 0) := by
  let s := Sobolev.scale p
  exact (h.distributional.estimates h.positive (fun r _ => X.g.sky_deriv p r)
    h.metric_bound).2.2.2.2.2

theorem physical_integrals (e : ℝ → GaugeAt p) :
    ∀ᶠ r in atTop, ∀ τ, IsCharge (radiusAt (e r)) (fun x => CK.lift (skyAt (e r) (pt x)))
      (X.aspect τ r) (X.physical (fun t => radiusAt (e t)) (fun t => skyAt (e t)) τ r) := by
  let s := Sobolev.scale p
  obtain ⟨R, hR, hs⟩ := h.exterior
  filter_upwards [eventually_ge_atTop R] with r hr
  intro τ
  have hF := h.represents_cuts hR hs hr
  rw [X.physical_eq (F := h.cuts hR hs) e hF, ← hF.aspect]
  exact (h.cuts hR hs r).isCharge r τ (e r)

/-- The limit in Theorem 14 from classical luminosity data. The
angular maps converge in W²,p and the radii in W¹,p with a common
little-oh rate. Both moments on each side have integrable densities. -/
theorem bondi_limit :
    ∃ (P : ℝ × Fit.E3) (ρ : ℝ → Sph → ℝ) (F : ℝ → V3 → V3) (d : ℝ → ℝ),
      Tendsto X.normalized atTop (𝓝 P) ∧
      Tendsto (fun r => Real.sqrt r * d r) atTop (𝓝 0) ∧
      (∀ᶠ r in atTop, X.AlignedCut p (d r) r (ρ r) (F r) ∧
        ∀ τ, IsCharge (ρ r) (fun x => CK.lift (F r (pt x)))
          (X.aspect τ r) (X.physical ρ F τ r)) ∧
      ∀ τ, Tendsto (X.physical ρ F τ) atTop (𝓝 P) := by
  obtain ⟨P,hP,hall⟩ := h.common_limit
  obtain ⟨e,he⟩ := h.choose_aligned
  have ht := hall e he
  obtain ⟨K,_,hk⟩ := he
  refine ⟨P,fun t => radiusAt (e t),fun t => skyAt (e t),fun t => K * X.size p t,
    hP,?_,?_,ht⟩
  · simpa only [mul_left_comm K, mul_zero] using h.size_rate.const_mul K
  filter_upwards [hk, h.physical_integrals e] with r hr hi
  exact ⟨X.aligned_cut hr.1 hr.2.1 hr.2.2.2,hi⟩

end Solves

end Fields

end

end NullPenrose.Uniformization.Bondi.Luminosity
