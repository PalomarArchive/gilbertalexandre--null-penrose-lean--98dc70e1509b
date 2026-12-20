module

public import NullPenrose.Characteristic.CoordinateLinear

/-!
# Independence of Ricci and Einstein tensors from the null tetrad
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

namespace Tetrad

variable (T : Tetrad) (M : Raw) (y : Event)

lemma trace_linear (B : Event → Event → Event → ℝ)
    (h : ∀ a b, IsLinearMap ℝ (B a b)) :
    IsLinearMap ℝ (fun v => T.trace (fun a b => B a b v)) := by
  constructor
  · intro a b
    simp only [trace,(h _ _).map_add]
    ring
  · intro r a
    simp only [trace,(h _ _).map_smul,smul_eq_mul]
    ring

lemma ricci_first (b : Event) : IsLinearMap ℝ (fun a => T.ricci M y a b) :=
  T.trace_linear (fun u v a => T.R M y u a b v) (fun _ _ => T.R2 M y _ _ _)

lemma ricci_last (a : Event) : IsLinearMap ℝ (T.ricci M y a) :=
  T.trace_linear (fun u v b => T.R M y u a b v) (fun _ _ => T.R3 M y _ _ _)

lemma einstein_first (ν : ℝ) (b : Event) :
    IsLinearMap ℝ (fun a => T.einstein M ν y a b) := by
  have h := T.ricci_first M y b
  constructor
  · intro u v
    rw [einstein,einstein,einstein,show T.ricci M y (u + v) b =
      T.ricci M y u b + T.ricci M y v b from h.map_add ..,map_add,add_apply]
    ring
  · intro r u
    rw [einstein,einstein,show T.ricci M y (r • u) b =
      r • T.ricci M y u b from h.map_smul ..,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
      smul_eq_mul]
    ring

namespace Valid

variable {T M y} {S : Tetrad} (hs : S.Valid M y) (ht : T.Valid M y)
include hs ht

lemma ricci_eq : T.ricci M y = S.ricci M y := by
  funext a b
  change T.trace (fun u v => T.R M y u a b v) = S.trace (fun u v => S.R M y u a b v)
  rw [hs.R_eq ht]
  exact hs.trace_eq ht (fun _ => S.R1 M y ..) (fun _ => S.R4 M y ..)

lemma scalar_eq : T.scalar M y = S.scalar M y := by
  change T.trace (T.ricci M y) = S.trace (S.ricci M y)
  rw [hs.ricci_eq ht]
  exact hs.trace_eq ht (S.ricci_first M y) (S.ricci_last M y)

theorem einstein_eq (ν : ℝ) : T.einstein M ν y = S.einstein M ν y := by
  funext a b
  rw [einstein,einstein,hs.ricci_eq ht,hs.scalar_eq ht]

end Valid

end Tetrad

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
