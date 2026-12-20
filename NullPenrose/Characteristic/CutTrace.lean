module

public import NullPenrose.Characteristic.CutFlux

/-!
# Both null expansions in the original metric

The transverse trace from the acceleration calculation agrees with
the covariant derivative of the null normal. The outgoing expansion
is exactly twice the reciprocal radius by the choice of lapse.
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

def secondForm (N : V3 → Event) (x a : V3) :=
  G.M.g (S.cut x) (fderiv ℝ N x a) (S.V x a) +
    G.M.K (S.cut x) (S.V x a) (N x) (S.V x a)

def expansion (N : V3 → Event) (θ φ : ℝ) :=
  let x := nVec θ φ
  (S.secondForm N x (eθ θ φ) + S.secondForm N x (eφ θ φ)) / S.R x ^ 2

lemma normal_derivative {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : a ⬝ᵥ a = 1) :
    G.M.d (S.cut x) (S.V x a) (S.normal x) (S.V x a) +
      G.M.g (S.cut x) (fderiv ℝ S.normal x a) (S.V x a) +
      G.M.g (S.cut x) (S.normal x) (S.accel x a) = 0 := by
  have hg := (G.M.smooth.differentiable (by norm_num) (S.cut x)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (S.cut_deriv ha) (by rw [gc_zero])
  have hn := (S.normal_C1.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hasDerivAt_gc_zero x a) (gc_zero x a).symm
  have hv : HasDerivAt (S.velocity x a) (S.accel x a) 0 :=
    (S.push_accel hx ha hu).differentiableAt.hasDerivAt
  have hd := ((hg.clm_apply hn).clm_apply hv).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => S.normal_orthogonal
        (gc_unit hx hu ((dotProduct_comm _ _).trans ha) t) (tangential hx ha hu t)))
  simpa only [Function.comp_apply,gc_zero,S.velocity_zero,add_apply,Raw.d] using hd

lemma normal_form {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : a ⬝ᵥ a = 1) :
    S.secondForm S.normal x a = S.form x a := by
  have h := S.normal_derivative hx ha hu
  rw [← G.M.compatible,G.M.symm _ (S.normal x) (S.accel x a)] at h
  rw [secondForm,form]
  linarith only [h]

theorem transverse_expansion (θ φ : ℝ) :
    S.expansion S.normal θ φ = S.pressure θ φ := by
  have F := frameS θ φ
  dsimp only [expansion,pressure]
  rw [S.normal_form F.hxx F.hux F.hu,S.normal_form F.hxx F.hvx F.hv]

lemma outgoing_derivative (x a : V3) :
    fderiv ℝ S.outgoing x a = fderiv ℝ S.lapse x a • ell := by
  unfold outgoing
  rw [fderiv_smul_const (S.lapse_C5.differentiable (by norm_num) x)]
  rfl

lemma rate_angular {x : V3} (hx : x ∈ S2) (a : V3) :
    G.M.d (S.cut x) ell (S.V x a) (S.V x a) = radial S.q (S.T x,x) a ⬝ᵥ a := by
  have hz : (G.T (S.φ x),S.φ x) ∈ tube G.T :=
    ⟨S.sky hx,(G.frame.pos _ (S.sky hx)).le,le_rfl⟩
  have hd (b : Event) : G.M.d (S.cut x) ell ell b = 0 :=
    G.frame.outgoing hz (ell_tan _) rfl b
  have he : G.M.d (S.cut x) ell (S.A x a) ell = 0 := (G.M.d_symm ..).trans (hd _)
  have hh : S.V x a = (S.k x ⬝ᵥ a) • ell + S.A x a := by simp [V,ell,A,horizontal]
  rw [S.radial_q_pair,hh]
  change _ = G.M.d (S.cut x) ell (S.A x a) (S.A x a)
  unfold Raw.d at *
  simp only [map_add,map_smul,add_apply,smul_apply,hd,he,smul_zero,zero_add]

lemma outgoing_form {x : V3} (hx : x ∈ S2) (a : V3) :
    S.secondForm S.outgoing x a =
      S.lapse x * (radial S.q (S.T x,x) a ⬝ᵥ a) / 2 := by
  rw [secondForm,S.outgoing_derivative,map_smul,smul_apply,(S.cut_split hx).hl,
    show (S.V x a).2.1 = 0 from rfl,neg_zero,smul_zero,zero_add,outgoing,Tetrad.k_smul',
    Raw.K,G.M.d_symm _ (S.V x a) ell,S.rate_angular hx]
  ring

theorem outgoing_expansion (θ φ : ℝ) :
    S.expansion S.outgoing θ φ = 2 / S.R (nVec θ φ) := by
  let x := nVec θ φ
  have F := frameS θ φ
  have ht : Screen.tr x (radial S.q (S.T x,x)) =
      radial S.q (S.T x,x) (eθ θ φ) ⬝ᵥ eθ θ φ +
        radial S.q (S.T x,x) (eφ θ φ) ⬝ᵥ eφ θ φ := Screen.tr_eq F _
  have he : S.lapse x * S.slope x = 1 := by
    rw [S.lapse_eq F.hxx,inv_mul_cancel₀ (S.slope_pos F.hxx).ne']
  rw [slope,ht] at he
  dsimp only [expansion]
  rw [S.outgoing_form F.hxx,S.outgoing_form F.hxx]
  have hr := S.R_pos x
  dsimp only [x] at he hr
  field_simp at he ⊢
  linarith only [he]

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
