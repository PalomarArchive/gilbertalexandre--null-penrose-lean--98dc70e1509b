module

public import NullPenrose.Characteristic.GaussianBrioschi

/-!
# Equality of the curvature in the finite theorem with Brioschi curvature

The calculation compares four ordinary metric derivatives and lower
Christoffel symbols in the actual hemisphere chart. The two excluded
normal terms are exactly the two second fundamental forms.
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

namespace Chart

variable (C : Chart)

def brioschi (z : Base) (u v : V3) :=
  Coordinates.brioschi (C.M.pull (atH z)) (C.B z u) (C.B z v)

variable (h : C.S.NullConvergence)
local notation "D" => C.data h

section Physical
variable {z : Base} (hz : z ∈ tube C.S.T)
include hz

lemma lower_ell {a b : V3} (ha : a ⬝ᵥ z.2 = 0) (hb : b ⬝ᵥ z.2 = 0) :
    Coordinates.lower (C.M.pull (atH z)) (C.B z a) (C.B z b) ell =
      -((D).shape z a ⬝ᵥ b) := by
  rw [C.M.lower_eq (y := atH z) hz.1,
    C.koszul h hz (C.B_tan hz.1 _) (C.B_tan hz.1 _) (ell_tan _),
    C.B_eq h hz ha, C.B_eq h hz hb, Data.connection, (D).basis_lift hz hb,
    (D).lift_origin]
  simp [Data.liftJet, Data.spin, Data.F, Data.basis, proj, horizontal, ell,
    Collar.Fields.flat, (D).V_inv]

lemma lower_other {a b : V3} (ha : a ⬝ᵥ z.2 = 0) (hb : b ⬝ᵥ z.2 = 0) :
    Coordinates.lower (C.M.pull (atH z)) (C.B z a) (C.B z b) other =
      -((D).transShape z a ⬝ᵥ b) := by
  rw [C.M.lower_eq (y := atH z) hz.1,
    C.koszul h hz (C.B_tan hz.1 _) (C.B_tan hz.1 _) (other_tan _),
    C.B_eq h hz ha, C.B_eq h hz hb, Data.connection, (D).basis_lift hz hb,
    (D).lift_origin]
  simp [Data.liftJet, Data.spin, Data.G, Data.basis, proj, horizontal, other,
    Collar.Fields.flat, (D).frame_inv hz ha]

lemma normals_eq {a b c e : V3}
    (ha : a ⬝ᵥ z.2 = 0) (hb : b ⬝ᵥ z.2 = 0) (hc : c ⬝ᵥ z.2 = 0) (he : e ⬝ᵥ z.2 = 0) :
    Coordinates.normals (C.M.pull (atH z)) (C.B z a) (C.B z b) (C.B z c) (C.B z e) =
      ((D).shape z a ⬝ᵥ b) * ((D).transShape z c ⬝ᵥ e) +
      ((D).transShape z a ⬝ᵥ b) * ((D).shape z c ⬝ᵥ e) := by
  rw [Coordinates.normals, C.lower_ell h hz ha hb, C.lower_other h hz hc he,
    C.lower_other h hz ha hb, C.lower_ell h hz hc he]
  ring

lemma sectional_eq {u v : V3} (F : Frame u v z.2) :
    Coordinates.R (C.M.pull (atH z)) (C.B z u) (C.B z v)
      (C.B z u) (C.B z v) (C.B z v) (C.B z u) = (D).sectional z u v := by
  have ht := C.B_tan (z := z) hz.1
  rw [C.coordinates hz _ _ (ht _) (ht _) (ht _) (ht _),
    C.curvature_entry h hz F (ht _) (ht _) (ht _) rfl rfl F.hux,
    C.B_eq h hz F.hux, C.B_eq h hz F.hvx, Data.sectionV, (D).basis_lift hz F.hvx]
  rfl

theorem gauss {u v : V3} (F : Frame u v z.2) : C.brioschi z u v = (D).intrinsic z := by
  have he := C.sectional_eq h hz F
  rw [Coordinates.split, C.normals_eq h hz F.hvx F.hvx F.hux F.hux,
    C.normals_eq h hz F.hux F.hvx F.hvx F.hux, (D).gauss hz F, (D).mixedTrace_eq F,
    Data.theta, Data.p, Screen.tr_eq F, Screen.tr_eq F] at he
  unfold brioschi
  linarith only [he]

end Physical

lemma intrinsic_eq {s θ φ : ℝ} (hs : s ∈ Ico 0 (C.S.T (nVec θ φ))) :
    (D).intrinsic (s,nVec θ φ) = C.S.intrinsicGauss s θ φ := by
  have hc : s ∈ Icc 0 (C.S.T (nVec θ φ)) := ⟨hs.1,hs.2.le⟩
  have hz : (s,nVec θ φ) ∈ tube C.S.T := ⟨nVec_dot_self _ _,hc⟩
  have hg := C.S.rawFlux_near hz
  change (1 - skyDiv (C.S.coframe h).polar.fittedOptics.H (s,nVec θ φ)) /
    (C.S.coframe h).polar.fittedOptics.q (s,nVec θ φ) = _
  rw [skyDiv_polar, C.S.q_volume h (θ,φ) hc, C.S.polar_div h s θ φ hs]
  simp only [ScreenMetric.intrinsicGauss,jdiv,hg.fderiv_eq]

include h in
theorem brioschi_eq {s θ φ : ℝ} (hs : s ∈ Ico 0 (C.S.T (nVec θ φ))) :
    C.brioschi (s,nVec θ φ) (eθ θ φ) (eφ θ φ) = C.S.intrinsicGauss s θ φ :=
  (C.gauss h (z := (s,nVec θ φ)) ⟨nVec_dot_self _ _,hs.1,hs.2.le⟩
    (frameS θ φ)).trans (C.intrinsic_eq h hs)

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
