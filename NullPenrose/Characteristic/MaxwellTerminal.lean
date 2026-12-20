module

public import NullPenrose.Characteristic.MaxwellGraph

/-!
# Spacetime graph measurements in an arbitrary terminal sky

An orthonormal tetrad on the cut reads both surface fluxes. The
electric and magnetic normals are evaluated on the physical graph
before affine reparametrization.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Affine

namespace Sky

variable {G : Geometry} (S : Sky G)

open EM

def field (W : TwoForm) := (W.pull S.input.map).field S.normalized.S

def normalField (W : TwoForm) (x : V3) := W.F (S.cut x) (S.outgoing x) (S.normal x)

def charged (W U : TwoForm) (ν θ φ : ℝ) :=
  let x := nVec θ φ
  S.aspect (1/3) ν θ φ + S.R x ^ 3 * (S.normalField W x ^ 2 + S.normalField U x ^ 2)

lemma graphFlux (W : TwoForm) (θ φ : ℝ) :
    let x := nVec θ φ
    (W.pull S.input.map).graphFlux S.normalized.S.T θ φ =
      S.R x ^ 2 * W.F (S.cut x) (S.unitVector x (eθ θ φ)) (S.unitVector x (eφ θ φ)) := by
  let x := nVec θ φ
  change (W.pull S.input.map).F (S.target x) (S.dir x (eθ θ φ)) (S.dir x (eφ θ φ)) = _
  rw [W.pull_eq,S.target_eq,S.push_dir (frameS θ φ).hux,S.push_dir (frameS θ φ).hvx]
  simp only [unitVector,map_smul,smul_apply,smul_eq_mul,x]
  field_simp [(S.R_pos (nVec θ φ)).ne']

variable {W U : TwoForm} (h : SourceFree W U G.M G.T)
include h

theorem field_potential (θ φ : ℝ) :
    let x := nVec θ φ
    S.normalized.S.potential (S.field W) x =
      S.R x ^ 3 * (S.normalField W x ^ 2 + S.normalField U x ^ 2) := by
  let x := nVec θ φ
  have hm : (G.T (S.φ x),S.φ x) ∈ tube G.T :=
    ⟨S.sky (nVec_dot_self _ _),(G.frame.pos _ (S.sky (nVec_dot_self _ _))).le,le_rfl⟩
  obtain ⟨σ,hh⟩ := (h.hodge _ hm).complement (S.cutFrame_valid (frameS θ φ))
  have he : U.F (S.cut x) (S.unitVector x (eθ θ φ)) (S.unitVector x (eφ θ φ)) =
      -σ * S.normalField W x := hh.uv
  have hb : S.normalField U x = σ *
      W.F (S.cut x) (S.unitVector x (eθ θ φ)) (S.unitVector x (eφ θ φ)) := hh.ln
  dsimp only [field]
  have hp : Paired (W.pull S.input.map) (U.pull S.input.map) S.normalized.M S.normalized.S.T :=
    paired_input S.input h.paired
  rw [hp.potential,S.graphFlux,S.graphFlux,he,hb,
    show S.normalized.S.R (nVec θ φ) = S.R x from rfl]
  simp only [mul_pow,neg_sq,hh.unit,one_mul,x]
  field_simp [(S.R_pos (nVec θ φ)).ne']

lemma charged_eq {ν : ℝ} (H : S.normalized.Admissible ν) :
    S.charged W U ν = S.normalized.S.chargedAspect S.normalized.M.torsion
        (S.normalized.data H.dominant.convergence).p (S.field W) ν := by
  funext θ φ
  dsimp only [charged,ScreenMetric.chargedAspect]
  rw [S.aspect_eq,S.measured_eq H,S.normalized.measured_eq H.dominant.convergence,
    S.field_potential h]

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
