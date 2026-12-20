module

public import NullPenrose.Characteristic.PrescribedTrace

/-!
# Reading an affine chart as a spacetime segment

The affine clock and round labels are already normalized, and
the original sky is the identity.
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

open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

variable (C : Chart)

lemma frame : C.M.HorizonFrame C.S.T :=
  ⟨C.S.time.continuous,C.S.hT,fun _ hz =>
    ⟨hz.1,fun a => (C.null_product hz a).1,fun a => (C.null_product hz a).2⟩⟩

lemma at_graph {x : V3} (hx : x ∈ S2) :
    tangentPart x (C.S.q (C.S.T x,x)) =
      tangentPart x (C.S.R x ^ 2 • ContinuousLinearMap.id ℝ V3) := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  have F := axes_frame (θ,φ)
  apply map_ext F (plane_project hx _) (plane_project hx _)
  rw [block_tangentPart F,block_tangentPart F,block_smul,block_identity F]
  exact C.S.graph (θ,φ)

lemma round {x u v : V3} (hx : x ∈ S2) (hu : u ⬝ᵥ x = 0) (hv : v ⬝ᵥ x = 0) :
    C.M.g (atH (C.S.T x,x)) (horizontal u) (horizontal v) =
      C.S.R x ^ 2 * (u ⬝ᵥ v) := by
  have hz : (C.S.T x,x) ∈ tube C.S.T := ⟨hx,(C.S.hT x hx).le,le_rfl⟩
  rw [C.origin _ hz]
  simp only [horizontal,zero_mul,add_zero,neg_zero,zero_add,C.at_graph hx,tangentPart_apply,
    tproj_dot_tan hu,Screen.proj_eq hv,smul_apply,ContinuousLinearMap.id_apply,smul_dotProduct,
    smul_eq_mul,dotProduct_comm v u]

variable (hg : ContDiff ℝ 6 C.M.g) (ht : ContDiff ℝ 6 C.S.T)

def segment (h : InitiallyTrapped C.M) : Segment where
  M := C.M
  T := C.S.T
  smooth := hg
  cut := ht
  frame := C.frame
  spacelike _ hz _ hu hn := C.spacelike hz hu hn
  expanding := C.expanding
  trapped := h

def sky (h : InitiallyTrapped C.M) : Sky (C.segment hg ht h).geometry where
  φ := id
  smooth := contDiff_id
  bij := bijOn_id S2
  conformal x hx := by
    refine ⟨C.S.R x,C.S.hR x hx,fun u v hu hv => ?_⟩
    rw [fderiv_id,ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply]
    exact C.round hx hu hv

variable {C} {ν : ℝ} (H : C.Admissible ν)

include H in
theorem Admissible.initial : InitiallyTrapped C.M := by
  intro x hx
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  have hz : (0,x) ∈ tube C.S.T := ⟨hx,le_rfl,(C.S.hT x hx).le⟩
  exact ⟨_,_,C.valid hz F,H.trapped x hx u v F⟩

theorem Admissible.energy :
    (C.segment hg ht H.initial).geometry.EnergyCondition ν := by
  intro z hz
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hz.1
  exact ⟨_,_,C.valid hz F,fun a ha => H.dominant z hz u v F a ha⟩

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
