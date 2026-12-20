module

public import NullPenrose.Characteristic.MaxwellReturn

/-!
# Metric and normal at the joining graph

The terminal Hodge current agrees with the tangential covector in
the conformal sky. The angular part of the graph normal is exactly
the metric gradient of the time of flight.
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

open EM

lemma graphNormal_slots (D : Data) {x : V3} (hx : x ∈ S2) :
    (D.graphNormal x).2.1 = 1 ∧
    (D.graphNormal x).2.2 = (1 / D.R x ^ 2) • tgrad D.T x := by
  have ht : (D.graphNormal x).2.2 ⬝ᵥ x = 0 :=
    D.lower_tan (y := atH (D.graph x)) hx _
  have hh := D.normal_lift hx
  rw [D.lift_origin,D.graph_frame hx ht] at hh
  have hd : D.R x • (D.graphNormal x).2.2 = (1 / D.R x) • tgrad D.T x :=
    congrArg (fun p : Spin => p.2.2) hh
  refine ⟨congrArg (fun p : Spin => p.2.1) hh,?_⟩
  rw [← inv_smul_smul₀ (D.hR _ hx).ne' (D.graphNormal x).2.2,hd,smul_smul]
  congr 1
  field_simp [(D.hR _ hx).ne']

namespace Chart

variable (C : Chart) {x : V3} (hx : x ∈ S2)
include hx

lemma end_volume : C.S.volume (C.S.T x,x) = C.S.R x ^ 2 := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  have hs := C.S.hT _ hx
  apply (sq_eq_sq₀ (C.S.volume_pos _).le (sq_nonneg _)).mp
  rw [C.S.volume_sq (θ,φ) ⟨hs.le,le_rfl⟩,C.S.graph]
  simp

lemma end_current (W : TwoForm) :
    C.S.rawJ W.radiation (C.S.T x,x) = W.radiation (C.S.T x,x) := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  let ω := (θ,φ)
  let z := (C.S.T (nVec θ φ),nVec θ φ)
  have hh : C.S.rawVolume z = C.S.R z.2 ^ 2 :=
    (C.S.rawVolume_eq ω ⟨(C.S.hT _ hx).le,le_rfl⟩).trans (C.end_volume hx)
  have ht : C.S.rawJ W.radiation z ⬝ᵥ z.2 = 0 := by
    rw [ScreenMetric.rawJ,smul_dotProduct,adj_tangent hx,smul_zero]
  refine NullPenrose.ShearedFit.tangent_ext (axes_frame ω) ht (tproj_tangent hx _) ?_
  rw [ScreenMetric.rawJ,project_smul,adj_project (axes_frame ω),hh]
  change (1 / C.S.R z.2 ^ 2) • (adj (skyBlock C.S.q ω z.1) *ᵥ
    project (axes ω) (W.radiation z)) = _
  rw [C.S.graph ω,adj_scalar,Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul,
    one_div,inv_mul_cancel₀ (pow_ne_zero _ (C.S.hR _ hx).ne'),one_smul]

lemma end_electric (W : TwoForm) (h : C.S.NullConvergence) :
    let D := C.data h
    let z := (C.S.T x,x)
    C.S.fieldTrace W.electric (C.S.rawJ W.radiation) x =
      C.S.R x ^ 2 * W.F (atH z) ell (D.graphNormal x) := by
  have hz : (C.S.T x,x) ∈ tube C.S.T := ⟨hx,(C.S.hT _ hx).le,le_rfl⟩
  have hh : C.S.rawVolume (C.S.T x,x) = C.S.R x ^ 2 :=
    (congrArg Real.sqrt (C.S.det_rep.choose_spec.2.2.1 hz).symm).trans (C.end_volume hx)
  have hv : W.radiation (C.S.T x,x) ⬝ᵥ x = 0 := tproj_tangent hx _
  have hn := graphNormal_slots (C.data h) hx
  dsimp only [ScreenMetric.fieldTrace]
  rw [C.end_current hx,hh,← tgrad_dot_tan hv,decomp ((C.data h).graphNormal x),hn.1,hn.2,
    horizontal_smul,map_add,map_add,map_smul,map_smul,map_smul,W.self,smul_zero,zero_add,one_smul]
  change _ = C.S.R x ^ 2 * (W.electric _ + (1 / C.S.R x ^ 2) •
    W.F (atH (C.S.T x,x)) ell (horizontal (tgrad C.S.T x)))
  rw [← W.radiation_dot (z := (C.S.T x,x)) (tgrad_tan _ _ hx),
    dotProduct_comm (tgrad C.S.T _),smul_eq_mul,mul_add,← mul_assoc,mul_one_div_cancel
      (pow_ne_zero _ (C.S.hR _ hx).ne'),one_mul]

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
