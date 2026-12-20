module

public import NullPenrose.Uniformization.FGGaussianVariation

/-!
# Expansion of the original cuts

Before constructing a normalized Gaussian chart, transfer the strictly
positive FG outgoing expansion to the original coordinates. Horizontal
unit vectors on the cut supply an actual valid frame for the old metric.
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

namespace Source

lemma frame (S : Source) (K : Cut) : S.M.HorizonFrame K.T :=
  ⟨K.smooth.continuous,K.positive,fun z hz => S.split z hz.1 hz.2.1⟩

lemma K_trace (M : Raw) (y a : Event) :
    M.K y a ell a = M.d y ell a a / 2 := by
  rw [Raw.K,M.d_symm _ a ell]
  ring

lemma K_horizontal {y : Base} (hz : y ∈ tube K.T) {a : Event} (ha : a.2.1 = 0) :
    S.M.K (atH y) a ell a = S.M.K (atH y) (horizontal a.2.2) ell (horizontal a.2.2) := by
  have h (b : Event) := (S.frame K).outgoing hz (ell_tan _) rfl b
  have he : a = a.1 • ell + horizontal a.2.2 := by
    conv_lhs => rw [decomp a]
    rw [ha,zero_smul,add_zero]
  rw [K_trace,K_trace]
  have ht (b : Event) : S.M.d (atH y) ell a b = S.M.d (atH y) ell (horizontal a.2.2) b := by
    conv_lhs => rw [he]
    rw [Raw.d,map_add,map_smul,add_apply,smul_apply]
    change a.1 • S.M.d (atH y) ell ell b + _ = _
    rw [h,smul_zero,zero_add]
    rfl
  rw [ht,S.M.d_symm _ ell _ a,ht]

def angularVector (f : V3 → V3) (x u : V3) := horizontal (fderiv ℝ f x u)

def nullForm (K : Cut) (M : Raw) (f : V3 → V3) (x v : V3) : ℝ :=
  M.K (K.map f x) (angularVector f x v) ell (angularVector f x v)

lemma terminal_mem (K : Cut) {f : V3 → V3} {x : V3} (hx : f x ∈ S2) :
    (K.T (f x), f x) ∈ tube K.T := ⟨hx,(K.positive _ hx).le,le_rfl⟩

lemma form_outgoing (S : Source) (K : Cut) {f : V3 → V3} (hf : ContDiff ℝ 6 f)
    {x : V3} (hx : f x ∈ S2) {r : V3 → ℝ} (hr : DifferentiableAt ℝ r x) (v : V3) :
    K.form S.M f (fun y => r y • ell) x v v = r x * nullForm K S.M f x v := by
  have he : fderiv ℝ (fun y => r y • ell) x v = fderiv ℝ r x v • ell :=
    congrArg (fun D => D v) (hr.hasFDerivAt.smul_const ell).fderiv
  have hv : (K.vector f x v).2.1 = 0 := by rw [K.vector_eq hf]
  have hs : S.M.Split (K.map f x) := (S.frame K).basis _ (terminal_mem K hx)
  rw [Cut.form,Cut.covariant,he,map_smul,smul_apply,hs.hl,hv,neg_zero,smul_zero,zero_add,
    Tetrad.k_smul']
  change r x * S.M.K (atH (K.T (f x),f x)) _ _ _ = _
  rw [K_horizontal (S := S) (terminal_mem K hx) hv,K.vector_eq hf]
  rfl

end Source

namespace Junction

variable (P : Junction S O G K z) (C : Coordinates B z) (h : Good B z)

def boostFactor (y : V3) := P.amount (z,C.G y)

lemma boostFactor_eq (x : Sph) :
    P.boostFactor C (pt (B.angle z x)) = P.amount (cut z x) := by
  rw [boostFactor,C.inv,Homeomorph.symm_apply_apply]
  rfl

include h

lemma boostFactor_diff (x : Sph) :
    DifferentiableAt ℝ (P.boostFactor C) (pt (B.angle z x)) := by
  have hd : DifferentiableAt ℝ P.amount (z,C.G (pt (B.angle z x))) := by
    rw [C.inv,Homeomorph.symm_apply_apply]
    exact P.amount_diff x (h.1 x)
  exact hd.comp _ (f := fun u => (z,C.G u))
    ((differentiableAt_const _).prodMk (C.hG.differentiable (by norm_num) _))

lemma realized_ell (x : Sph) :
    P.transition.push A A.ell (cut z x) = P.boostFactor C (pt (B.angle z x)) • ell := by
  rw [P.boostFactor_eq]
  exact P.push_ell x (h.1 x)

theorem expansion_identity (x : Sph) {a b : V3} (F : Frame a b (pt (B.angle z x))) :
    B.radius z (B.angle z x)^2 * A.mean A.ell (cut z x) =
      P.amount (cut z x) *
        (Source.nullForm K S.M (labels C O G) (pt (B.angle z x)) a +
          Source.nullForm K S.M (labels C O G) (pt (B.angle z x)) b) := by
  have h₁ := P.boostFactor_diff C h x
  have h₂ : DifferentiableAt ℝ (fun y => P.boostFactor C y • ell) (pt (B.angle z x)) :=
    h₁.smul_const _
  have hx := (labels_bij C O G).mapsTo (pt_dot_self (B.angle z x))
  rw [P.mean C h F (h.1 x).diff_ell (fun q => (h.1 q).tan_ell) h₂ (P.realized_ell C h),
    Source.form_outgoing S K (labels_C6 C O G) hx h₁,
    Source.form_outgoing S K (labels_C6 C O G) hx h₁,P.boostFactor_eq,mul_add]

include P in
theorem expansion_pos (y : Sph) {a b : V3} (F : Frame a b (pt y)) :
    0 < Source.nullForm K S.M (labels C O G) (pt y) a +
      Source.nullForm K S.M (labels C O G) (pt y) b := by
  obtain ⟨x,rfl⟩ := (B.angle z).surjective y
  have hp := mul_pos (sq_pos_of_pos (h.2 (B.angle z x))) (h.1 x).expanding
  rw [P.expansion_identity C h x F] at hp
  exact pos_of_mul_pos_right hp (P.amount_pos x).le

def unitAngular (C : Coordinates B z) (O : Observer) (G : A.GeneratorFlow 5)
    (y : Sph) (u : V3) :=
  (B.radius z y)⁻¹ • Source.angularVector (labels C O G) (pt y) u

include P in
lemma unit_pair (y : Sph) {u v : V3} (hu : u ⬝ᵥ pt y = 0) (hv : v ⬝ᵥ pt y = 0) :
    S.M.g (K.map (labels C O G) (pt y)) (unitAngular C O G y u) (unitAngular C O G y v) =
      u ⬝ᵥ v := by
  rw [unitAngular,unitAngular,Source.angularVector,Source.angularVector,map_smul,map_smul,
    smul_apply,smul_eq_mul,smul_eq_mul,P.round C h y hu hv]
  field_simp [(h.2 y).ne']

omit h in
lemma unit_tan (y : Sph) {u : V3} (hu : u ⬝ᵥ pt y = 0) :
    Tan (labels C O G (pt y)) (unitAngular C O G y u) := by
  have ht := map_tangent ((labels_C6 C O G).of_le (by norm_num))
    (labels_bij C O G).mapsTo (pt_dot_self _) hu
  change (B.radius z y)⁻¹ • fderiv ℝ (labels C O G) (pt y) u ⬝ᵥ labels C O G (pt y) = 0
  rw [smul_dotProduct,ht,smul_zero]

include P in
lemma unit_valid (y : Sph) {a b : V3} (F : Frame a b (pt y)) :
    (Tetrad.standard (unitAngular C O G y a) (unitAngular C O G y b)).Valid
      S.M (K.map (labels C O G) (pt y)) := by
  have hx := (labels_bij C O G).mapsTo (pt_dot_self y)
  have hs : S.M.Split (K.map (labels C O G) (pt y)) :=
    (S.frame K).basis _ (Source.terminal_mem K hx)
  have hl (v : V3) : S.M.g (K.map (labels C O G) (pt y)) ell (unitAngular C O G y v) = 0 := by
    rw [hs.hl]
    simp [unitAngular,Source.angularVector,horizontal]
  have hn (v : V3) : S.M.g (K.map (labels C O G) (pt y)) other (unitAngular C O G y v) = 0 := by
    rw [hs.hn]
    simp [unitAngular,Source.angularVector,horizontal]
  exact ⟨hx,ell_tan _,other_tan _,unit_tan C y F.hux,unit_tan C y F.hvx,
    (hs.hl ell).trans neg_zero,hs.hl other,hl _,hl _,(hs.hn other).trans neg_zero,
    hn _,hn _,(P.unit_pair C h y F.hux F.hux).trans F.hu,
    (P.unit_pair C h y F.hux F.hvx).trans F.huv,(P.unit_pair C h y F.hvx F.hvx).trans F.hv⟩

omit h in
lemma unit_K (C : Coordinates B z) (O : Observer) (G : A.GeneratorFlow 5)
    (K : Source.Cut) (M : Raw) (y : Sph) (a : V3) :
    M.K (K.map (labels C O G) (pt y)) (unitAngular C O G y a) ell (unitAngular C O G y a) =
    (B.radius z y)⁻¹ ^ 2 * Source.nullForm K M (labels C O G) (pt y) a := by
  rw [unitAngular,Tetrad.k_smul]
  change _ * M.lowerForm _ _ _ (_ • _) = _
  rw [map_smul,smul_eq_mul,sq,mul_assoc]
  rfl

include P C in
theorem expanding : FinallyExpanding S.M K.T := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := (labels_bij C O G).surjOn hx
  obtain ⟨y,rfl⟩ := of_sphere hq
  obtain ⟨a,b,F⟩ := frame_at (pt_dot_self y)
  refine ⟨_,_,P.unit_valid C h y F,?_⟩
  change 0 < S.M.K (K.map (labels C O G) (pt y)) _ _ _ +
    S.M.K (K.map (labels C O G) (pt y)) _ _ _
  rw [unit_K,unit_K,← mul_add]
  exact mul_pos (sq_pos_of_pos (inv_pos.mpr (h.2 y))) (P.expansion_pos C h y F)

end Junction
end GaussianEnd

end NullPenrose.Uniformization.FG
end
