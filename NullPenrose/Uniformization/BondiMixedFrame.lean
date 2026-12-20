module

public import NullPenrose.Uniformization.BondiMixedAlgebra

/-!
# The change of angular derivative in a boosted sky frame

Differentiating the full bilinear pairing in an orthogonal lift along a
great circle gives both connection terms of the pulled-back derivative.
The conformal factor contributes the trace term that makes the resulting
change of Christoffel symbols symmetric.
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
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian

namespace Mixed

variable (O : Observer)

def offset (x d z : V3) := (O.b x ⬝ᵥ d) • z - O.Q x d z

def change (U : Fin 2 → V3) (x : V3) : Momentum.Jet := fun i => Matrix.of fun j k =>
  offset O x (U i) (U k) ⬝ᵥ U j

lemma offset_symm (x d z : V3) : offset O x d z = offset O x z d := by
  rw [offset,offset,Observer.Q,Observer.Q,dotProduct_comm d z]
  module

lemma offset_tan {x d z : V3} (hx : x ⬝ᵥ x = 1)
    (hd : d ⬝ᵥ x = 0) (hz : z ⬝ᵥ x = 0) : offset O x d z ⬝ᵥ x = 0 := by
  simp only [offset,Observer.Q,sub_dotProduct,smul_dotProduct,O.btan hx,hz,hd,
    smul_zero,sub_zero]

lemma change_symm (U : Fin 2 → V3) (x : V3) :
    Parallel.torsionFree (change O U x) := by
  intro i j k
  simp only [change,Matrix.of_apply]
  rw [offset_symm]

lemma change_left {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x) (M : End3)
    (i j k : Fin 2) :
    ((change O U x i)ᵀ * block U M) j k = M (U k) ⬝ᵥ offset O x (U i) (U j) := by
  rw [F.dot_eq (M (U k)),offset_tan O F.hxx (Screen.tangent F i) (Screen.tangent F j)]
  simp only [Matrix.mul_apply,change,Matrix.transpose_apply,block,Matrix.of_apply,Fin.sum_univ_two]
  ring

lemma change_right {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x) (M : End3)
    (i j k : Fin 2) :
    (block U M * change O U x i) j k = M (offset O x (U i) (U k)) ⬝ᵥ U j :=
  (congrFun (block_apply F M (offset_tan O F.hxx (Screen.tangent F i) (Screen.tangent F k))) j).symm

def Pairing (H F : V3 → End3) :=
  ∀ x : Sph, ∀ z w : V3, H (O.y (pt x)) (O.U (pt x) z) ⬝ᵥ O.U (pt x) w =
    O.f (pt x) ^ 2 * (F (pt x) z ⬝ᵥ w)

variable {O} {H F : V3 → End3} {x : Sph}

lemma Pairing.split (h : Pairing O H F)
    (hs : Angular.Split (pt x) (F (pt x))) :
    Angular.Split (O.y (pt x)) (H (O.y (pt x))) := by
  have hu : Function.Surjective (O.U (pt x)) := by
    apply LinearMap.surjective_of_injective (f := (O.U (pt x)).toLinearMap)
    intro a b he
    exact (O.dual_action (pt_dot_self x) a).symm.trans
      ((congrArg (dual (O.U (pt x))) he).trans (O.dual_action (pt_dot_self x) b))
  have ht (u : V3) (hu : O.U (pt x) u ⬝ᵥ O.y (pt x) = 0) : u ⬝ᵥ pt x = 0 := by
    rwa [← O.normal (pt_dot_self x),O.orthogonal (pt_dot_self x)] at hu
  constructor
  · intro v hv
    obtain ⟨u,rfl⟩ := hu v
    simpa only [O.normal (pt_dot_self x), hs.normal u (ht u hv),mul_zero] using h x (pt x) u
  · intro v hv
    obtain ⟨u,rfl⟩ := hu v
    simpa only [O.normal (pt_dot_self x), hs.tangent u (ht u hv),mul_zero] using h x u (pt x)

lemma Pairing.derivative (h : Pairing O H F)
    (hH : ContDiff ℝ 1 H) (hF : DifferentiableAt ℝ F (pt x))
    {d : V3} (hd : d ⬝ᵥ pt x = 0) (hdd : d ⬝ᵥ d = 1) (z w : V3) :
    let y := pt x
    ((O.f y)⁻¹ • (fderiv ℝ H (O.y y) (O.U y d) (O.U y z)) +
        H (O.y y) (O.dU y d z)) ⬝ᵥ O.U y w +
        H (O.y y) (O.U y z) ⬝ᵥ O.dU y d w =
      2 * O.f y ^ 2 * (O.b y ⬝ᵥ d) * (F y z ⬝ᵥ w) +
        O.f y ^ 2 * (fderiv ℝ F y d z ⬝ᵥ w) := by
  have hx := pt_dot_self x
  have h₁ := (hH.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
    0 (O.direction_gc hx hd)
  have h₂ := hasDerivAt_dot
    (h₁.clm_apply (Observer.differentiate_gc (O.applied_C1 z) (pt x) d))
    (Observer.differentiate_gc (O.applied_C1 w) (pt x) d)
  have h₃ := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hasDerivAt_gc_zero (pt x) d) (gc_zero _ _).symm
  have h₄ := ((O.scale_gc hx hd).pow 2).mul
    (hasDerivAt_dot (h₃.clm_apply (hasDerivAt_const (0:ℝ) z)) (hasDerivAt_const (0:ℝ) w))
  have he := h₂.unique (h₄.congr_of_eventuallyEq (Eventually.of_forall (fun t => by
    obtain ⟨p,hp⟩ := point_of_unit (gc_unit hx hdd ((dotProduct_comm _ _).trans hd) t)
    simpa only [hp,Pi.pow_apply,Pi.mul_apply,Function.comp_apply] using h p z w)))
  dsimp only
  simp only [Pi.pow_apply,Function.comp_apply,gc_zero,map_smul,smul_apply,map_zero,dotProduct_zero,
    add_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one] at he
  rw [Observer.dU,Observer.dU,he]
  ring

lemma Pairing.pull_derivative (h : Pairing O H F)
    (hH : ContDiff ℝ 1 H) (hF : DifferentiableAt ℝ F (pt x))
    (hs : Angular.Split (pt x) (F (pt x)))
    {d : V3} (hd : d ⬝ᵥ pt x = 0) (hdd : d ⬝ᵥ d = 1)
    {z w : V3} (hz : z ⬝ᵥ pt x = 0) (hw : w ⬝ᵥ pt x = 0) :
    let y := pt x
    fderiv ℝ H (O.y y) (O.U y d) (O.U y z) ⬝ᵥ O.U y w =
      O.f y ^ 3 * (fderiv ℝ F y d z ⬝ᵥ w +
        F y z ⬝ᵥ offset O y d w + F y (offset O y d z) ⬝ᵥ w) := by
  have hx := pt_dot_self x
  have h₁ : H (O.y (pt x)) (O.y (pt x)) ⬝ᵥ O.U (pt x) w = 0 := by
    simpa only [O.normal hx,hs.normal w hw,mul_zero] using h x (pt x) w
  have h₂ : H (O.y (pt x)) (O.U (pt x) z) ⬝ᵥ O.y (pt x) = 0 := by
    simpa only [O.normal hx,hs.tangent z hz,mul_zero] using h x z (pt x)
  have he := h.derivative hH hF hd hdd z w
  dsimp only at he ⊢
  rw [O.derivative_eq hx hd hz,O.derivative_eq hx hd hw] at he
  simp only [map_add,map_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,h₁,h₂,mul_zero,add_zero,h x] at he
  simp only [offset,map_sub,map_smul,dotProduct_sub,sub_dotProduct,smul_dotProduct,dotProduct_smul,
    smul_eq_mul]
  field_simp [(O.fpos _).ne'] at he
  linarith only [he]

def rawJet (U : Fin 2 → V3) (F : V3 → End3) (x : V3) : Momentum.Jet :=
  fun i => block U (fderiv ℝ F x (U i))

lemma Pairing.sky_block {M : Base3 → End3} {s : ℝ} (ω : RN.Angle)
    (h : Pairing O (fun y => M (s,y)) F) :
    skyBlock M ω s =
      factor O (sourceAt O ω) ^ 2 • block (frameAt O ω) (F (pt (sourceAt O ω))) := by
  ext j k
  have he := h (sourceAt O ω) (frameAt O ω k) (frameAt O ω j)
  rw [sent,← axes_sent,← axes_sent] at he
  exact he

lemma Pairing.sky_jet {M : Base3 → End3} {s : ℝ} (ω : RN.Angle)
    (h : Pairing O (fun y => M (s,y)) F) (hM : ContDiff ℝ 1 M)
    (hF : DifferentiableAt ℝ F (pt (sourceAt O ω)))
    (hs : Angular.Split (pt (sourceAt O ω)) (F (pt (sourceAt O ω)))) :
    let x := pt (sourceAt O ω)
    let U := frameAt O ω
    let C := change O U x
    let g := block U (F x)
    angularJet M ω s = fun i =>
      factor O (sourceAt O ω)^3 • (rawJet U F x i + (C i)ᵀ * g + g * C i) := by
  have hS := h.split hs
  rw [sent] at hS
  have hframe := frameAt_frame O ω
  dsimp only
  funext i
  rw [Angular.jet_raw hM ω s hS i]
  ext j k
  have hi : frameAt O ω i ⬝ᵥ frameAt O ω i = 1 := by
    fin_cases i
    · exact hframe.hu
    · exact hframe.hv
  have he := h.pull_derivative (contDiff_slice hM s) hF hs (axis_tangent hframe i)
    hi (axis_tangent hframe k) (axis_tangent hframe j)
  dsimp only at he
  rw [sent,← axes_sent,← axes_sent,← axes_sent] at he
  rw [Matrix.smul_apply,Matrix.add_apply,Matrix.add_apply,change_left O hframe,
    change_right O hframe]
  exact he

end Mixed

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
