module

public import NullPenrose.Uniformization.SobolevMatchedForm
public import NullPenrose.Uniformization.BondiPenrose
public import NullPenrose.Uniformization.FGFinite

/-!
# Luminosity ends of finite physical sheets

A sheet is matched to a luminosity cut using the terminal radius,
opposite null expansion and connection one-form. The inverse sky map
parametrizes the terminal measurements. Curvature, divergence and
norm follow by transport. The resulting finite inequality passes to
the common Bondi limit.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient


open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance

namespace Fields

variable {X : Fields} {a r R : ℝ} {p : Ex} {e : GaugeAt p} {S : Physical}

/-- Agreement of the endpoint fields, with pressure written in the
terminal affine frame and the connection in expansion gauge. -/
structure SameCut (X : Fields) (r : ℝ) {p : Ex} (e : GaugeAt p) (S : Physical) : Prop where
  radius : ∀ x, S.fitted.R (skyAt e (pt x)) = r * radiusAt e x
  pressure : ∀ x θ φ, skyAt e (pt x) = nVec θ φ →
    S.fitted.pg 0 θ φ = radiusAt e x * X.pressure.atPoint r x
  connection : ∀ x v, pt x ⬝ᵥ v = 0 →
    (fun i => (X.w i).atPoint r x) ⬝ᵥ v =
      S.fitted.Z (skyAt e (pt x)) ⬝ᵥ fderiv ℝ (skyAt e) (pt x) v

/-- A finite sheet is available at each sufficiently large cut
for each aligned choice of terminal sky. -/
def Terminal (X : Fields) (p : Ex) (aC : ℝ → ℝ) : Prop :=
  let _s := Sobolev.scale p
  ∀ K : ℝ, 0 < K → ∀ᶠ r in atTop, ∀ e : GaugeAt p,
    Uniformizes (X.g.sky p r) e → PositiveDiffeo (skyAt e) →
      ‖e‖ ≤ K * X.size p r → Aligned e (K * X.size p r) →
      ∃ S : Physical, S.aC = aC r ∧ X.SameCut r e S

namespace SameCut

variable (m : X.SameCut r e S) (h : X.Solves p a)

include m h

theorem represents {A : AngularData} (hr : a < r)
    (hu : @Uniformizes (Sobolev.alpha p) (Sobolev.scale p) (X.g.sky p r) e)
    (hd : PositiveDiffeo (skyAt e)) (hA : X.Represents r A) :
    let _s := Sobolev.scale p
    ∃ D : CutRepresentation r e A, D.sheet = S := by
  let s := Sobolev.scale p
  obtain ⟨φ,I,hI,hφ,hi⟩ := hd.inverse
  let C : SkyChart p := ⟨X.g.sky p r, X.g.atRadius r, e, r, FG.fittedMetric S,
    h.positive.trans hr, h.covariant hr, h.unit_area hr, X.g.sky_extends p r, hu,
    φ, I, hI, hφ, hi, fun x => by rw [hφ]; exact m.radius x⟩
  have hform : C.Form (X.w.atRadius r) S.fitted.Z := by
    refine ⟨h.w_tangent hr, Momentum.FittedMomentumCone.Z_C1 S.fitted_smooth,
      fun x => (dotProduct_comm _ _).trans (S.fitted.Z_tan (C.y_unit x)), ?_⟩
    intro x v hv
    rw [C.push_apply x hv, SkyChart.F,ambient_tangent C.e hv,SkyChart.y,C.map]
    exact m.connection x v hv
  let g : ℝ × ℝ → Sph := φ.symm ∘ skyPt
  have hy (ω : ℝ × ℝ) : C.y (g ω) = nVec ω.1 ω.2 := by
    change pt (φ (φ.symm (skyPt ω))) = _
    rw [φ.apply_symm_apply,pt_skyPt]
  have hf (ω : ℝ × ℝ) : skyAt e (pt (g ω)) = nVec ω.1 ω.2 := (hφ _).symm.trans (hy ω)
  have hρ (x : Sph) : Sky.radius e x = C.scale x := by rw [radius_apply]; rfl
  have hR (ω : ℝ × ℝ) : S.fitted.R (nVec ω.1 ω.2) = r * Sky.radius e (g ω) := by
    rw [hρ]
    exact (congrArg S.fitted.R (hf ω).symm).trans (m.radius (g ω))
  refine ⟨⟨S,g,hf,.of_forall hR,.of_forall fun ω => ?_,.of_forall fun ω => ?_,
    .of_forall fun ω => ?_,.of_forall fun ω => ?_⟩, rfl⟩
  · have hg : X.curvature r (g ω) = (1 - divS S.fitted.Hg ω.1 ω.2) / C.scale (g ω) ^ 2 :=
      C.gauss_target (hy ω)
    rw [Momentum.GraphCoframe.Kg,hR,hρ,hA.k,hg]
    have hpos := h.positive.trans hr
    have hρpos := C.scale_pos (g ω)
    field_simp
    ring
  · rw [m.pressure _ _ _ (hf ω),hA.z,hρ]
    change r ^ 2 * (radiusAt e (g ω) * X.pressure.atPoint r (g ω)) =
      radiusAt e (g ω) * (r ^ 2 * X.pressure.atPoint r (g ω) + r - r)
    ring
  · rw [hρ,hA.div]
    exact hform.div_target (hy ω)
  rw [hρ,hA.square]
  have hsq := hform.square (g ω)
  rw [hy] at hsq
  exact hsq

end SameCut

namespace Solves

variable (h : X.Solves p a)

include h

theorem terminal_sheets (hR : a < R) (hs : ∀ t ≥ R, ‖X.g.sky p t - sphereAt p‖ ≤ 1/24)
    {aC : ℝ → ℝ} (ht : X.Terminal p aC) :
    let _s := Sobolev.scale p
    (X.endData p (h.cuts hR hs)).TerminalSheets aC := by
  let s := Sobolev.scale p
  dsimp only
  intro K hK
  filter_upwards [ht K hK, eventually_ge_atTop R] with r hr hr'
  intro e hu hd he ha
  obtain ⟨S,hS,hm⟩ := hr e hu hd he ha
  obtain ⟨D,hD⟩ := hm.represents h (hR.trans_le hr') hu hd (h.represents_cuts hR hs hr')
  exact ⟨D, (congrArg Physical.aC hD).trans hS⟩

/-- The invariant inequality for a converging sequence of initial
area radii. The limiting vector is given by the luminosity moments. -/
theorem bondi_penrose_of_tendsto {aC : ℝ → ℝ} {m : ℝ} {P : ℝ × Fit.E3}
    (ht : X.Terminal p aC) (hm : Tendsto aC atTop (𝓝 m))
    (hP : Tendsto X.normalized atTop (𝓝 P)) :
    Real.sqrt (‖P.2‖ ^ 2 + (m / 2) ^ 2) ≤ P.1 := by
  let s := Sobolev.scale p
  obtain ⟨R,hR,hs⟩ := h.exterior
  let F := h.cuts hR hs
  let B := X.endData p F
  have hb : B.Solves R := h.evolution hR hs
  have he : P = (B.energy,B.dipole) := by
    refine tendsto_nhds_unique hP (hb.normalized_tendsto.congr' ?_)
    filter_upwards [eventually_ge_atTop R] with r hr
    exact (X.normalized_eq (F := F) p (h.represents_cuts hR hs hr)).symm
  rw [he]
  exact hb.bondi_bound_of_tendsto (h.terminal_sheets hR hs ht) hm

/-- The asymptotic bound with the fixed area radius of the initial cut.
Every aligned family gives the same four-vector for every fixed τ. -/
theorem bondi_penrose {aC : ℝ} (ht : X.Terminal p (fun _ => aC)) :
    ∃ P : ℝ × Fit.E3, Real.sqrt (‖P.2‖ ^ 2 + aC ^ 2 / 4) ≤ P.1 ∧
      Tendsto X.normalized atTop (𝓝 P) ∧
      (∃ e, X.AlignedFamily p e) ∧
      ∀ e, X.AlignedFamily p e → ∀ τ,
        Tendsto (X.physical (fun t => radiusAt (e t)) (fun t => skyAt (e t)) τ)
          atTop (𝓝 P) := by
  obtain ⟨P,hP,he⟩ := h.common_limit
  refine ⟨P, ?_, hP, h.choose_aligned, he⟩
  rw [show aC ^ 2 / 4 = (aC / 2) ^ 2 by ring]
  exact h.bondi_penrose_of_tendsto ht tendsto_const_nhds hP

end Solves
end Fields
end

end NullPenrose.Uniformization.Bondi.Luminosity
