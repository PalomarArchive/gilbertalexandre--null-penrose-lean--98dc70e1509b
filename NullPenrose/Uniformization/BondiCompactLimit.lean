module

public import NullPenrose.Uniformization.BondiCompactOrders
public import NullPenrose.Uniformization.BondiRestCut
public import NullPenrose.Uniformization.SobolevSachs

/-!
# Translation integrals at smooth null infinity

The area-weighted radial derivative of the normalized moment has
a finite limit, hence integrable variation. The same four-vector is
obtained from Bondi–Sachs coordinates and from one family of oriented
conformal skies for every coefficient of the connection square.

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

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine

open NullPenrose.ShearedFit
open scoped ContDiff

namespace Compact

open Luminosity Ambient NullPenrose.Potential.Schauder

namespace Profiles

variable {X : Fields} (P : Profiles X) {p : Ex} {a : ℝ}

lemma z_derivative : Profile 2 X.z.dot.val (fun z => -fderiv ℝ P.M z (1,0)) := by
  refine ⟨X.z.dot.smooth,((P.pressure.regular.fderiv_right
    (by simp)).clm_apply contDiff_const).neg,?_⟩
  filter_upwards [P.pressure.derivative_r.tail] with r hr
  intro x
  change fderiv ℝ X.z.val (r,x) (1,0) = _
  rw [hr x]
  have he : (-r⁻¹,(0:V3)) = (-r⁻¹) • ((1:ℝ),(0:V3)) := by simp
  simp only [Profile.radialPart,Nat.cast_zero,he,map_smul,smul_eq_mul]
  ring

def moments : C(Sph,ℝ) →L[ℝ] Four := (2:ℝ)⁻¹ • Smooth.momentumL

lemma moment_eq (X : Fields) : X.normalized = moments ∘ X.z.continuousMap := by
  funext r
  change _ = (2:ℝ)⁻¹ • Smooth.momentumL (X.z.continuousMap r)
  rw [Smooth.normalized_momentum (m := X.z.continuousMap r) (X.normalized_integrals r),
    inv_smul_smul₀ (two_ne_zero' ℝ)]

lemma moment_derivative (X : Fields) (r : ℝ) :
    HasDerivAt X.normalized (moments (X.z.dot.continuousMap r)) r := by
  rw [moment_eq]
  exact moments.hasFDerivAt.comp_hasDerivAt r (X.z.continuousMap_deriv r)

lemma derivative_limit :
    Tendsto (fun r : ℝ => r^2 • deriv X.normalized r) atTop
      (𝓝 (moments (Sobolev.Smooth.atRadius P.z_derivative.regular 0).sf)) := by
  refine ((moments.continuous.tendsto _).comp P.z_derivative.map_limit).congr fun r => ?_
  rw [Function.comp_apply,map_smul,(moment_derivative X r).deriv]
  rfl

include P in
theorem variation (a : ℝ) : IntegrableOn (deriv X.normalized) (Ioi a) := by
  have hc : Continuous (deriv X.normalized) := by
    rw [show deriv X.normalized = moments ∘ X.z.dot.continuousMap from
      funext fun r => (moment_derivative X r).deriv]
    exact moments.continuous.comp X.z.dot.continuousMap_cont
  exact (Power.primitive (n := 1) zero_lt_one hc.continuousOn
    (P.derivative_limit.isBigO_one ℝ)).1

theorem normalized : Tendsto X.normalized atTop (𝓝 (momentum P.mass)) := by
  rw [moment_eq]
  have ht := (moments.continuous.tendsto _).comp P.renormalized
  rw [map_smul,moments,smul_apply,smul_inv_smul₀ (two_ne_zero' ℝ)] at ht
  exact ht

theorem sachs (s : X.Solves p a) {B : Sachs} (h : B.Coordinates X a) (hn : B.Normalized) :
    Tendsto B.moments atTop (𝓝 (momentum P.mass)) :=
  h.identification hn s P.normalized

open Sobolev in
lemma uniform {r : ℝ} {f : Sph → ℝ} (h : WBound p r f) (x : Sph) :
    |f x| ≤ (1 + 2 * morreyCost p) * r := by
  obtain ⟨g,d,hg,hd,hb⟩ := h
  rw [← hg x,← Real.norm_eq_abs]
  exact ((g.norm_coe_le_norm x).trans (le_add_of_nonneg_right (norm_nonneg d))).trans
    ((graph_iff_lp.mpr hd).norm_bound.trans (mul_le_mul_of_nonneg_left hb (graphCost_pos p).le))

lemma uniform_derivative {r : ℝ} {f : V3 → ℝ} (h : Sobolev.WBound2 p r (fun x => f (pt x)))
    (x : Sph) (hd : DifferentiableAt ℝ f (pt x)) (i : Idx) :
    |Sobolev.tangentD i f (pt x)| ≤ (1 + 2 * Sobolev.morreyCost p) * r := by
  have he : Angular.extend (fun x => f (pt x)) ∘ CK.lift = f ∘ CK.radial := rfl
  have hf := (h.2.1.contDiffAt (isOpen_ne_zero.mem_nhds (sph_ne_zero x))).differentiableAt
    one_ne_zero
  have hr := (radial_smooth (v := pt x) (sph_ne_zero x)).differentiableAt one_ne_zero
  have hu := congrArg (fun g : V3 → ℝ => fderiv ℝ g (pt x)) he
  rw [fderiv_comp _ (by rw [lift_pt];exact hf) CK.lift.differentiable.differentiableAt,
    fderiv_comp _ (by rw [radial_pt];exact hd) hr,
    fderiv_radial_pt,radial_pt,CK.lift.fderiv,lift_pt] at hu
  change |(fderiv ℝ f (pt x)).comp (project (pt x)) (basis i)| ≤ _
  rw [← hu]
  exact uniform (h.2.2 i) x

def Close (r : ℝ) (ρ : Sph → ℝ) (F : V3 → V3) :=
  (∀ x, |ρ x - 1| ≤ r) ∧
    ∀ i x, |F (pt x) i - pt x i| ≤ r ∧
      ∀ k, |Sobolev.tangentD k (fun y => F y i - y i) (pt x)| ≤ r

lemma aligned {d r : ℝ} {ρ : Sph → ℝ} {F : V3 → V3}
    (h : X.AlignedCut p d r ρ F) : Close ((1+2*Sobolev.morreyCost p)*d) ρ F := by
  refine ⟨fun x => uniform h.radius x, fun i x => ⟨uniform (h.direction i).1 x,fun k => ?_⟩⟩
  have hd := (h.diffeo.smooth x).differentiableAt one_ne_zero
  exact uniform_derivative (f := fun y => F y i - y i) (h.direction i) x
    (((coord i).differentiableAt.comp _ hd).sub (coord i).differentiableAt) k

theorem physical (s : X.Solves p a) :
    ∃ (ρ : ℝ → Sph → ℝ) (F : ℝ → V3 → V3) (d : ℝ → ℝ),
      Tendsto (fun r => Real.sqrt r * d r) atTop (𝓝 0) ∧
      (∀ᶠ r in atTop, Close (d r) (ρ r) (F r) ∧
        (∀ x, 0 < ρ r x) ∧ PositiveDiffeo (F r) ∧
        (∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
          (∑ i, (∑ j, (X.g j i).atPoint r x * u j) * v i) =
          ρ r x ^ 2 * (fderiv ℝ (F r) (pt x) u ⬝ᵥ fderiv ℝ (F r) (pt x) v)) ∧
        ∀ τ, IsCharge (ρ r) (fun x => CK.lift (F r (pt x)))
          (X.aspect τ r) (X.physical ρ F τ r)) ∧
      ∀ τ, Tendsto (X.physical ρ F τ) atTop (𝓝 (momentum P.mass)) := by
  obtain ⟨M,ρ,F,d,hM,hd,hc,ht⟩ := s.bondi_limit
  obtain rfl : M = momentum P.mass := tendsto_nhds_unique hM P.normalized
  refine ⟨ρ,F,fun r => (1 + 2 * Sobolev.morreyCost p) * d r,?_,?_,ht⟩
  · simpa only [mul_zero,mul_left_comm (1 + 2 * Sobolev.morreyCost p)]
      using hd.const_mul (1 + 2 * Sobolev.morreyCost p)
  filter_upwards [hc] with r hr
  exact ⟨aligned hr.1,hr.1.positive,hr.1.diffeo,hr.1.pullback,hr.2⟩

end Profiles

end Compact

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
