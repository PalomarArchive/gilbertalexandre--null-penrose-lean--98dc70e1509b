module

public import NullPenrose.Uniformization.FGMaxwellRigidity

/-!
# Hodge duality from six frame readings

An oriented null frame records the Hodge dual by six scalar equations.
These imply the tensor identity on all pairs of tangent vectors, so the
coordinate statement needs no auxiliary volume tensor or inverse metric.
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


namespace BoundaryMaxwell

open EM NullPenrose.ChargedPenrose AffineChart

namespace Components

variable {M : Raw} {T : Tetrad} {y : Event} (h : T.Valid M y)

def Oriented (W U : TwoForm) (T : Tetrad) (y : Event) : Prop :=
  U.F y T.l T.n = W.F y T.u T.v ∧ U.F y T.u T.v = -W.F y T.l T.n ∧
  U.F y T.l T.u = W.F y T.l T.v ∧ U.F y T.l T.v = -W.F y T.l T.u ∧
  U.F y T.n T.u = -W.F y T.n T.v ∧ U.F y T.n T.v = W.F y T.n T.u

include h

lemma oriented_volume : T.vol M y T.l T.n T.u T.v = 1 := by
  have he : T.rows M y T.l T.n T.u T.v = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Tetrad.rows,Tetrad.coords,h.ll,h.ln,h.lu,h.lv,h.nl,h.nn,h.nu,h.nv,
        h.ul,h.un,h.uu,h.uv,h.vl,h.vn,h.vu,h.vv]
  rw [Tetrad.vol,he,Matrix.det_one]

variable (W : TwoForm)

lemma flip (a b : Event) : W.dual T M y a b = -W.dual T M y b a := by
  rw [W.minors a b h h,W.minors b a h h]
  simp only [T.swap12 M y a b]
  ring

lemma linear (a : Event) : IsLinearMap ℝ (fun b => W.dual T M y b a) := by
  constructor
  · intro b c
    simp only [fun d => W.minors d a h h,T.swap13 M y (b+c) a,T.swap13 M y b a,
      T.swap13 M y c a,(T.vol_before ..).map_add]
    ring
  · intro r b
    simp only [fun d => W.minors d a h h,T.swap13 M y (r • b) a,T.swap13 M y b a,
      (T.vol_before ..).map_smul,smul_eq_mul]
    ring

variable (U : TwoForm)

lemma values (a b : Event) :
    U.F y a b = W.dual T M y a b ↔ U.F y b a = W.dual T M y b a := by
  rw [U.skew y a b,flip h W a b,neg_inj]

lemma leg (a : Event)
    (hl : U.F y T.l a = W.dual T M y T.l a) (hn : U.F y T.n a = W.dual T M y T.n a)
    (hu : U.F y T.u a = W.dual T M y T.u a) (hv : U.F y T.v a = W.dual T M y T.v a)
    (b : Event) (hb : Tan y.2.2 b) :
    U.F y b a = W.dual T M y b a := by
  have he := h.reconstruct b
  rw [show b.2.2 ⬝ᵥ y.2.2 = 0 from hb,zero_smul,sub_zero] at he
  have hf := linear h W a
  rw [← he]
  simp only [map_add,map_smul,add_apply,smul_apply,hf.map_add,hf.map_smul,hl,hn,hu,hv]

theorem hodge (hwu : Oriented W U T y) : W.DualAt U M y := by
  obtain ⟨eln,euv,elu,elv,enu,env⟩ := hwu
  have hh (a : Event) : U.F y a a = W.dual T M y a a := by
    rw [U.self]
    exact (eq_zero_of_neg_eq (flip h W a a).symm).symm
  have hln : U.F y T.l T.n = W.dual T M y T.l T.n := by
    rw [eln,W.minors _ _ h h]
    simp [T.dup13,T.dup23,oriented_volume h]
  have huv : U.F y T.u T.v = W.dual T M y T.u T.v := by
    rw [euv,W.minors _ _ h h]
    simp only [T.dup13,T.dup14,T.dup24,zero_mul]
    rw [T.swap13,T.swap24,oriented_volume h]
    ring
  have hlu : U.F y T.l T.u = W.dual T M y T.l T.u := by
    rw [elu,W.minors _ _ h h]
    simp only [T.dup13,T.dup23,T.dup24,zero_mul]
    rw [T.swap23,oriented_volume h]
    ring
  have hlv : U.F y T.l T.v = W.dual T M y T.l T.v := by
    rw [elv,W.minors _ _ h h]
    simp only [T.dup13,T.dup24,zero_mul]
    rw [T.swap23,T.swap34,oriented_volume h]
    ring
  have hnu : U.F y T.n T.u = W.dual T M y T.n T.u := by
    rw [enu,W.minors _ _ h h]
    simp only [T.dup13,T.dup14,T.dup23,T.dup24,zero_mul]
    rw [T.swap13,T.swap23,oriented_volume h]
    ring
  have hnv : U.F y T.n T.v = W.dual T M y T.n T.v := by
    rw [env,W.minors _ _ h h]
    simp only [T.dup13,T.dup14,T.dup24,zero_mul]
    rw [T.swap13,T.swap23,T.swap34,oriented_volume h]
    ring
  have hv := values h W U
  refine ⟨T,h,fun a b ha hb => leg h W U b ?_ ?_ ?_ ?_ a ha⟩
  · exact (hv _ _).mpr (leg h W U T.l (hh _) ((hv _ _).mp hln)
      ((hv _ _).mp hlu) ((hv _ _).mp hlv) b hb)
  · exact (hv _ _).mpr (leg h W U T.n hln (hh _) ((hv _ _).mp hnu)
      ((hv _ _).mp hnv) b hb)
  · exact (hv _ _).mpr (leg h W U T.u hlu hnu (hh _) ((hv _ _).mp huv) b hb)
  · exact (hv _ _).mpr (leg h W U T.v hlv hnv huv (hh _) b hb)

end Components
end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
