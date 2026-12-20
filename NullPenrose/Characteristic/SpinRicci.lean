module

public import NullPenrose.Characteristic.SpinJets

/-!
# Ricci components and the characteristic current

The tilted curvature contractions give the angular momentum equation in
its frame form. Its relative-spin derivative occurs with the same sign
and area weight as the coframe transport law.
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

namespace Data

variable (D : Data)

def tidal (z : Base) (u : V3) :=
  (D.curvature z ell (D.basis z u) ell).2.2 ⬝ᵥ u

def ricLL (z : Base) (u v : V3) := -(D.tidal z u + D.tidal z v)

def tilted (z : Base) (u a : V3) :=
  (D.curvature z (D.basis z u) ell (horizontal (D.frameE z a))).2.2 ⬝ᵥ u

def ricLA (z : Base) (u v a : V3) :=
  (D.curvature z ell (horizontal a) ell).1 + D.tilted z u a + D.tilted z v a

lemma ricLL_eq {z : Base} {u v : V3} (F : Frame u v z.2) :
    D.ricLL z u v = 2 * D.polar.j z := by
  have hx : z.2 ∈ S2 := F.hxx
  rw [ricLL, tidal, tidal, basis, basis,
    D.R_lal hx ((D.invE_plane hx).tangent _) F.hux,
    D.R_lal hx ((D.invE_plane hx).tangent _) F.hvx]
  change _ = 2 * (-Screen.tr z.2 ((radial D.V z).comp (D.invE z)) / 2)
  rw [Screen.tr_eq F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  ring

lemma tilted_eq {z : Base} (hx : z.2 ∈ S2) {u : V3} (hu : u ⬝ᵥ z.2 = 0) (a : V3) :
    D.tilted z u a =
      -(crossProduct z.2 (radial D.H z) ⬝ᵥ D.invE z u) *
        (crossProduct z.2 (D.frameE z a) ⬝ᵥ u) +
      (D.w z ⬝ᵥ D.frameE z a) * (D.shape z u ⬝ᵥ u) -
      (D.shape z u ⬝ᵥ D.frameE z a) * (D.w z ⬝ᵥ u) := by
  rw [tilted, basis, D.R_alt hx ((D.invE_plane hx).tangent _)
    ((D.frameE_plane hx).tangent _) hu, D.V_inv]

lemma shape_trace {z : Base} (hz : D.Tube z) {u v : V3} (F : Frame u v z.2)
    {a : V3} (ha : a ⬝ᵥ z.2 = 0) :
    (D.shape z u ⬝ᵥ D.frameE z a) * (D.w z ⬝ᵥ u) +
    (D.shape z v ⬝ᵥ D.frameE z a) * (D.w z ⬝ᵥ v) =
    D.w z ⬝ᵥ D.V z a := by
  rw [D.shape_symm hz u, D.shape_symm hz v, D.V_eq hz ha, F.dot_eq (D.w z) (D.shape z (D.frameE z a)),
    D.w_tan hz.1]
  ring

theorem ricLA_eq (ν : ℝ) {z : Base} (hz : D.Tube z) {u v : V3} (F : Frame u v z.2)
    {a : V3} (ha : a ⬝ᵥ z.2 = 0) :
    D.ricLA z u v a = (D.incoming ν).mixedRicci z ⬝ᵥ a := by
  rw [ricLA, D.R_lal_time hz.1 ha, D.tilted_eq hz.1 F.hux, D.tilted_eq hz.1 F.hvx,
    D.w_dot hz ha, D.mixedRicci_eq ν hz ha, theta, Screen.tr_eq F]
  linarith only [D.turn_trace hz F (radial D.H z) (D.frameE z a), D.shape_trace hz F ha]

end Data

end Horizon

end

end NullPenrose.ShearedFit
