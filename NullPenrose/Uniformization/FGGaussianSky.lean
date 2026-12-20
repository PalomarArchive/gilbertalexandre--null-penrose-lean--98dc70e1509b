module

public import NullPenrose.Uniformization.FGGaussianOutgoing

/-!
# Derivation of the angular chart for the Gaussian strip

Compose the inverse uniformization with transport to the boundary and
the limiting observer. The isometry on the common cut proves that this
labeling is conformal for the original terminal metric, with the radius
supplied by the aligned atlas.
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

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


open SmoothSky
variable {A : Data} {B : A.Atlas} {z : ℝ}
  {S : Source} {O : Observer} {G : A.GeneratorFlow 5} {K : Source.Cut}

namespace SmoothSky.Coordinates

variable (C : Coordinates B z)

def J (x : Sph) := fderiv ℝ C.F (pt x)

lemma J_tangent (x : Sph) {u : V3} (hu : pt x ⬝ᵥ u = 0) :
    pt (B.angle z x) ⬝ᵥ C.J x u = 0 :=
  LastCut.chart_tangent C.toCoordinates x u hu

lemma J_surj (x : Sph) {u : V3} (hu : pt (B.angle z x) ⬝ᵥ u = 0) :
    ∃ v, pt x ⬝ᵥ v = 0 ∧ C.J x v = u := by
  let y := B.angle z x
  have hf : DifferentiableAt ℝ C.F (C.G (pt y)) := by
    rw [C.inv,show (B.angle z).symm y = x from Homeomorph.symm_apply_apply _ _]
    exact LastCut.chart_diff C.toCoordinates x
  have hg := C.hG.differentiable (by norm_num) (pt y)
  refine ⟨fderiv ℝ C.G (pt y) u,?_,?_⟩
  · have ht := sphere_derivative (B.angle z).symm (fun _ => C.hG.differentiable (by norm_num) _)
      C.inv y u hu
    rw [show (B.angle z).symm y = x from Homeomorph.symm_apply_apply _ _] at ht
    exact ht
  · have hh := sphere_identity y (hf.comp _ hg)
      (fun q => by rw [Function.comp_apply,C.inv,C.map,Homeomorph.apply_symm_apply]) u hu
    rw [fderiv_comp _ hf hg,C.inv,
      show (B.angle z).symm y = x from Homeomorph.symm_apply_apply _ _] at hh
    exact hh

lemma derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : X → E} {V : V3 → E} {x : Sph} {v : V3}
    (hU : DifferentiableAt ℝ U (cut z x)) (hV : DifferentiableAt ℝ V (pt (B.angle z x)))
    (he : ∀ y : Sph, U (cut z y) = V (pt (B.angle z y))) (hv : pt x ⬝ᵥ v = 0) :
    fderiv ℝ U (cut z x) (0,v) = fderiv ℝ V (pt (B.angle z x)) (C.J x v) := by
  let i : V3 → X := fun a => (z,a)
  have hi : DifferentiableAt ℝ i (pt x) := (differentiableAt_const _).prodMk differentiableAt_id
  have hV' : DifferentiableAt ℝ V (C.F (pt x)) := by rw [C.map]; exact hV
  have hf := LastCut.chart_diff C.toCoordinates x
  have hh := derivative_on_sphere (hU.comp (pt x) (f := i) hi) (hV'.comp _ hf)
    (fun y => by simp only [Function.comp_apply,C.map]; exact he y) hv
  rw [fderiv_comp (pt x) (f := i) hU hi,fderiv_comp _ hV' hf,C.map] at hh
  have hd : fderiv ℝ i (pt x) v = (0,v) := by
    have hd := (hasFDerivAt_const (𝕜 := ℝ) z (pt x)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (pt x))
    exact congrArg (fun D => D v) hd.fderiv
  rw [ContinuousLinearMap.comp_apply,hd] at hh
  exact hh

end SmoothSky.Coordinates

namespace Source.Cut

variable (K : Source.Cut)

lemma event_C6 : ContDiff ℝ 6 K.event :=
  atH_smooth.comp (K.smooth.prodMk contDiff_id)

def map (f : V3 → V3) (x : V3) : Event := K.event (f x)

def vector (f : V3 → V3) (x u : V3) :=
  fderiv ℝ (K.map f) x u

lemma vector_eq {f : V3 → V3} (hf : ContDiff ℝ 6 f) (x u : V3) :
    K.vector f x u = (fderiv ℝ (K.T ∘ f) x u,0,fderiv ℝ f x u) := by
  have ht := (K.smooth.comp hf).differentiable (by norm_num) x
  have he := ht.hasFDerivAt.prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).prodMk ((hf.differentiable (by norm_num) x).hasFDerivAt))
  exact congrArg (fun D => D u) he.fderiv

lemma angular {C : Coordinates B z} {x : V3} (h : S.M.Split (K.map (labels C O G) x)) (u v : V3) :
    S.M.g (K.map (labels C O G) x) (K.vector (labels C O G) x u)
      (K.vector (labels C O G) x v) =
    S.M.g (K.map (labels C O G) x)
      (horizontal (fderiv ℝ (labels C O G) x u)) (horizontal (fderiv ℝ (labels C O G) x v)) := by
  rw [pair_split h,K.vector_eq (labels_C6 C O G),K.vector_eq (labels_C6 C O G)]
  simp [Raw.Q]

end Source.Cut

namespace Junction

variable (P : Junction S O G K z) (C : Coordinates B z)
include P

lemma center (x : Sph) :
    P.transition.f (A.atGraph (cut z x)) = K.map (labels C O G) (pt (B.angle z x)) := by
  rw [P.on_cut,Source.Cut.map,endLabel_angle]

lemma pushed {x : Sph} (h : RegularPoint A (cut z x)) {v : V3} (hv : pt x ⬝ᵥ v = 0) :
    P.transition.D (A.atGraph (cut z x)) (A.E (cut z x) v) =
      K.vector (labels C O G) (pt (B.angle z x)) (C.J x v) := by
  have hd : DifferentiableAt ℝ (K.map (labels C O G)) (pt (B.angle z x)) :=
    (K.event_C6.comp (labels_C6 C O G)).differentiable (by norm_num) _
  have hh := C.derivative ((P.transition.diff _).comp _ h.graph) hd (P.center C) hv
  rw [fderiv_comp _ (P.transition.diff _) h.graph,ContinuousLinearMap.comp_apply,
    h.graph_velocity _ hv] at hh
  exact hh

lemma round_lift {x : Sph} (h : RegularPoint A (cut z x)) {u v : V3}
    (hu : pt x ⬝ᵥ u = 0) (hv : pt x ⬝ᵥ v = 0) :
    S.M.g (K.map (labels C O G) (pt (B.angle z x)))
        (horizontal (fderiv ℝ (labels C O G) (pt (B.angle z x)) (C.J x u)))
        (horizontal (fderiv ℝ (labels C O G) (pt (B.angle z x)) (C.J x v))) =
      B.radius z (B.angle z x) ^ 2 * (C.J x u ⬝ᵥ C.J x v) := by
  have hh := C.metric x u v hu hv
  have h₁ : Tan (A.atGraph (cut z x)).2.2 (A.E (cut z x) u) := (dotProduct_comm _ _).trans hu
  have h₂ : Tan (A.atGraph (cut z x)).2.2 (A.E (cut z x) v) := (dotProduct_comm _ _).trans hv
  rw [h.graph_velocity _ hu,h.graph_velocity _ hv,(P.local_metric x).metric h.sphere h₁ h₂,
    P.center C,P.pushed C h hu,P.pushed C h hv] at hh
  have hy : labels C O G (pt (B.angle z x)) ∈ S2 :=
    (labels_bij C O G).mapsTo (pt_dot_self _)
  have hs : S.M.Split (K.map (labels C O G) (pt (B.angle z x))) :=
    S.split _ hy (K.positive _ hy).le
  exact (K.angular hs _ _).symm.trans hh

lemma round (h : Good B z) (y : Sph) {u v : V3}
    (hu : u ⬝ᵥ pt y = 0) (hv : v ⬝ᵥ pt y = 0) :
    S.M.g (K.map (labels C O G) (pt y))
      (horizontal (fderiv ℝ (labels C O G) (pt y) u))
      (horizontal (fderiv ℝ (labels C O G) (pt y) v)) =
      B.radius z y ^ 2 * (u ⬝ᵥ v) := by
  obtain ⟨x,rfl⟩ := (B.angle z).surjective y
  obtain ⟨a,ha,ha'⟩ := C.J_surj x ((dotProduct_comm _ _).trans hu)
  obtain ⟨b,hb,hb'⟩ := C.J_surj x ((dotProduct_comm _ _).trans hv)
  rw [← ha',← hb']
  exact P.round_lift C (h.1 x) ha hb

def target {ν : ℝ} (h : Good B z) (hS : S.Hypotheses ν) (he : FinallyExpanding S.M K.T) :
    Affine.Sky (Source.segment hS K he).geometry where
  φ := labels C O G
  smooth := labels_C6 C O G
  bij := labels_bij C O G
  conformal x hx := by
    obtain ⟨y,rfl⟩ := of_sphere hx
    exact ⟨_,h.2 y,fun _ _ hu hv => P.round C h y hu hv⟩

section Target

variable {ν : ℝ} (h : Good B z) (hS : S.Hypotheses ν) (he : FinallyExpanding S.M K.T)

local notation "Y" => P.target C h hS he

lemma target_radius (x : Sph) : (Y).R (pt x) = B.radius z x := by
  obtain ⟨u,v,hf⟩ := frame_at (pt_dot_self x)
  have hh : S.M.g (K.map (labels C O G) (pt x))
      (horizontal (fderiv ℝ (labels C O G) (pt x) u))
      (horizontal (fderiv ℝ (labels C O G) (pt x) u)) = (Y).R (pt x) ^ 2 * (u ⬝ᵥ u) :=
    ((Y).q_pair ..).symm.trans ((Y).round hf.hxx hf.hux hf.hux)
  rw [P.round C h x hf.hux hf.hux,hf.hu,mul_one,mul_one] at hh
  nlinarith [(Y).R_pos (pt x),h.2 x]

lemma target_vector (x : V3) {u : V3} (hu : u ⬝ᵥ x = 0) :
    K.vector (labels C O G) x u = (Y).V x u := by
  rw [K.vector_eq (labels_C6 C O G),Affine.Sky.V,Affine.Sky.k,tgrad_dot_tan hu]
  rfl

lemma target_push {x : Sph} {v : V3} (hv : pt x ⬝ᵥ v = 0) :
    P.transition.D (A.atGraph (cut z x)) (A.E (cut z x) v) =
      (Y).V (pt (B.angle z x)) (C.J x v) := by
  rw [P.pushed C (h.1 x) hv,P.target_vector C h hS he _
    ((dotProduct_comm _ _).trans (C.J_tangent x hv))]

end Target
end Junction
end GaussianEnd

end NullPenrose.Uniformization.FG
end
