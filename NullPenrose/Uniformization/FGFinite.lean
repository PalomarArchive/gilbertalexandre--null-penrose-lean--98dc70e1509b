module

public import NullPenrose.Uniformization.FGTransportForm
public import NullPenrose.Uniformization.FGClassicalAtlas

public import NullPenrose.Characteristic.ShearedInvariant
public import NullPenrose.ShearedComplete.FiniteSheet

/-!
# Comparison of physical and characteristic cut measurements

The endpoint of the characteristic development is identified by the
metric radius, the normal connection one-form and the two null expansions
in a common normalization. Naturality supplies curvature, norm and
divergence. Consequently the observed density, energy and dipole of
the finite inequality are those of the physical graph.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

/-- The round-coordinate metric of a fitted endpoint. -/
def fittedMetric (S : Physical) : RoundMetric where
  R := S.fitted.R
  H := S.fitted.Hg
  cR := S.fitted_smooth.R_C2
  cH := S.fitted_smooth.Hg_C1
  positive := fun _ => S.fitted.R_pos _
  tangent := fun x => (dotProduct_comm _ _).trans (S.fitted.Hg_tan (pt_dot_self x))
  derivative := by
    intro x v hv
    obtain ⟨θ,φ,hx⟩ := exists_nVec_eq (pt_dot_self x)
    have hg := S.fitted_smooth.Hg_eq θ φ
    rw [hx] at hg
    rw [hg,tgrad_dot_tan ((dotProduct_comm v _).trans hv)]
    have hr := S.fitted.R_pos (pt x)
    have hd := S.fitted_smooth.R_C1.differentiable one_ne_zero (pt x)
    rw [(hd.hasFDerivAt.log hr.ne').fderiv,smul_apply,smul_eq_mul]
    field_simp

namespace Data

def nu (A : Data) : ℝ := 1 / A.L ^ 2

lemma nu_pos (A : Data) : 0 < A.nu := one_div_pos.mpr (sq_pos_of_pos A.length)

namespace Atlas
variable {A : Data} {B : A.Atlas} {z : ℝ} {S : Physical}

/-- Agreement at a geometric endpoint. The expansion product and
the connection in expansion gauge are unchanged by reciprocal boosts. -/
structure SameCut (C : B.Coordinates z) (S : Physical) : Prop where
  radius : ∀ x : Sph, S.fitted.R (pt x) = B.radius z x
  connection : ∀ x v, pt x ⬝ᵥ v = 0 →
    A.Z (cut z x) ⬝ᵥ v = S.fitted.Z (pt (B.angle z x)) ⬝ᵥ fderiv ℝ C.F (pt x) v
  pressure : ∀ θ φ, let p := B.point z (skyPt (θ,φ))
    S.fitted.pg A.nu θ φ = B.radius z (skyPt (θ,φ)) *
      (A.mean A.ell p * A.mean A.inward p / 2)

namespace SameCut
variable {C : B.Coordinates z} (h : SameCut C S)

lemma form : (C.chart (fittedMetric S) h.radius).Form S.fitted.Z where
  smooth := FittedMomentumCone.Z_C1 S.fitted_smooth
  tangent := fun x => (dotProduct_comm _ _).trans (S.fitted.Z_tan (pt_dot_self x))
  pullback := h.connection

include h

theorem density (θ φ : ℝ) :
    B.density (1/3) z (skyPt (θ,φ)) = S.fitted.measured A.nu θ φ := by
  let y := skyPt (θ,φ)
  let x := (B.angle z).symm y
  let p := cut z x
  let D := C.chart (fittedMetric S) h.radius
  have hm : D.y p = nVec θ φ := by
    rw [Chart.y_eq]
    change pt (B.angle z ((B.angle z).symm y)) = _
    rw [Homeomorph.apply_symm_apply,pt_skyPt]
  have hR : S.fitted.R (nVec θ φ) = B.radius z y :=
    (congrArg S.fitted.R (pt_skyPt (θ,φ))).symm.trans (h.radius y)
  have hk : contract A.qInv A.Ric p / 2 = S.fitted.Kg θ φ := D.gauss_target hm
  have hd : A.divergence (fun q => A.qInv q *ᵥ A.Z q) p =
      divS S.fitted.Z θ φ / S.fitted.R (nVec θ φ) ^ 2 := h.form.div_target hm
  have hn : A.Z p ⬝ᵥ A.qInv p *ᵥ A.Z p =
      (S.fitted.Z (nVec θ φ) ⬝ᵥ S.fitted.Z (nVec θ φ)) / S.fitted.R (nVec θ φ) ^ 2 := by
    have he := h.form.norm_target x
    dsimp only [Chart.r] at he
    rw [show D.y (cut z x) = _ from hm] at he
    exact he
  have hr := S.fitted.R_pos (nVec θ φ)
  unfold Atlas.density Data.flux FittedMomentumCone.measured
  dsimp only
  change (B.radius z y) ^ 3 *
    (contract A.qInv A.Ric p / 2 + A.mean A.ell p * A.mean A.inward p / 2 +
      A.divergence (fun q => A.qInv q *ᵥ A.Z q) p + 1 / 3 * (A.Z p ⬝ᵥ A.qInv p *ᵥ A.Z p) +
      1 / A.L ^ 2) = _
  rw [hk,hd,hn,h.pressure]
  change _ = S.fitted.R (nVec θ φ) ^ 3 * S.fitted.Kg θ φ +
    S.fitted.R (nVec θ φ) ^ 2 * (B.radius z y * (A.mean A.ell p * A.mean A.inward p / 2)) + _
      + _ + _
  rw [← hR,nu]
  field_simp

theorem energy (hc : Continuous (B.density (1/3) z)) :
    B.energy (1/3) z = S.fitted.fixedEnergy A.nu := by
  rw [Atlas.energy,integral_skyMeasure hc.aestronglyMeasurable,FittedMomentumCone.fixedEnergy]
  simp_rw [h.density]
  ring

theorem dipole (hc : Continuous (B.density (1/3) z)) :
    B.dipole (1/3) z = S.dipole A.nu := by
  rw [Atlas.dipole,integral_skyMeasure
    (f := fun x => B.density (1/3) z x • (x : Fit.E3)) (hc.smul continuous_subtype_val).aestronglyMeasurable,
    Physical.dipole,SkyMomentum.dipole]
  simp_rw [h.density,skyPt_coe]

theorem invariant (hc : Continuous (B.density (1/3) z)) :
    Real.sqrt (‖B.dipole (1/3) z‖ ^ 2 + mν A.nu S.aC ^ 2) ≤ B.energy (1/3) z := by
  rw [h.energy hc,h.dipole hc]
  exact S.thm_invariant A.nu_pos.le

end SameCut

/-- A family of segments with a common initial area and the specified
graph endpoints. The fields may have shear on any interior interval. -/
def Segments (B : A.Atlas) (a : ℝ) : Prop :=
  ∀ᶠ z in 𝓝[>] (0:ℝ), ∃ C : B.Coordinates z, ∃ S : Physical, S.aC = a ∧ SameCut C S

/-- Boundary inequality from actual shear-compatible finite segments. -/
theorem boundary_penrose {a : ℝ} (hn : A.IsNull) (h : B.Segments a) :
    Real.sqrt (‖A.boundaryDipole‖ ^ 2 + mν A.nu a ^ 2) ≤ A.boundaryEnergy := by
  obtain ⟨he,hd⟩ := B.boundary_charge hn (1/3)
  apply le_of_tendsto_of_tendsto ((hd.norm.pow 2).add_const _).sqrt he
  filter_upwards [h,B.continuous_density hn] with z hz hc
  obtain ⟨C,S,ha,hs⟩ := hz
  rw [← ha]
  exact hs.invariant (hc _)

/-- The same inequality with the normalized coframe and dominant energy
inequality of the finite characteristic construction. -/
theorem boundary_penrose_finite {a : ℝ} (hn : A.IsNull)
    (h : ∀ᶠ z in 𝓝[>] (0:ℝ), ∃ C : B.Coordinates z, ∃ S : FiniteSheet,
      S.aC = a ∧ SameCut C S.physical) :
    Real.sqrt (‖A.boundaryDipole‖ ^ 2 + mν A.nu a ^ 2) ≤ A.boundaryEnergy := by
  apply B.boundary_penrose hn
  filter_upwards [h] with z hz
  obtain ⟨C,S,ha,hs⟩ := hz
  exact ⟨C,S.physical,S.physical_area.trans ha,hs⟩

theorem future_timelike {a : ℝ} (hn : A.IsNull) (h : B.Segments a) (ha : 0 < a) :
    ‖A.boundaryDipole‖ < A.boundaryEnergy := by
  have hν := A.nu_pos
  have hm : 0 < mν A.nu a := by unfold mν; positivity
  exact lt_of_lt_of_le
    (Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (sq_pos_of_pos hm))) (B.boundary_penrose hn h)

end Atlas

end Data

end NullPenrose.Uniformization.FG
end
