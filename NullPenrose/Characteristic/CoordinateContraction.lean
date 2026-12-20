module

public import NullPenrose.Characteristic.GaugeConstruction

/-!
# Invariance of the null-frame trace

The completeness relation of a null tetrad implies equality of the
contractions in any two frames for the same metric. Radial components
of covectors do not contribute.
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

variable {M : Raw} {y : Event} {S T : Tetrad}

def trace (T : Tetrad) (B : Event → Event → ℝ) :=
  B T.u T.u + B T.v T.v - B T.l T.n - B T.n T.l

namespace Valid

lemma contract {a : Event} (ht : T.Valid M y) (ha : Tan y.2.2 a) {f : Event → ℝ}
    (hf : IsLinearMap ℝ f) :
    T.contract (M.g y a) f = f a := by
  let L : Event →ₗ[ℝ] ℝ := { toFun := f, map_add' := hf.map_add, map_smul' := hf.map_smul }
  have h := ht.contract_metric L a
  rw [T.contract_symm]
  change a.2.2 ⬝ᵥ y.2.2 = 0 at ha
  rw [ha,zero_mul,sub_zero] at h
  exact h

lemma evaluate (hs : S.Valid M y) {a : Event} (ha : Tan y.2.2 a)
    {B : Event → Event → ℝ} (hb : ∀ v, IsLinearMap ℝ (fun u => B u v)) (b : Event) :
    B a b =
      M.g y S.u a * B S.u b + M.g y S.v a * B S.v b -
        M.g y S.l a * B S.n b - M.g y S.n a * B S.l b := by
  rw [M.symm _ S.u,M.symm _ S.v,M.symm _ S.l,M.symm _ S.n]
  exact (hs.contract ha (hb b)).symm

theorem trace_eq (hs : S.Valid M y) (ht : T.Valid M y) {B : Event → Event → ℝ}
    (hb : ∀ v, IsLinearMap ℝ (fun u => B u v)) (hc : ∀ u, IsLinearMap ℝ (B u)) :
    T.trace B = S.trace B := by
  calc
    T.trace B =
        T.contract (M.g y S.u) (B S.u) + T.contract (M.g y S.v) (B S.v) -
        T.contract (M.g y S.l) (B S.n) - T.contract (M.g y S.n) (B S.l) := by
      rw [trace,hs.evaluate ht.hu hb,hs.evaluate ht.hv hb,hs.evaluate ht.hl hb,
        hs.evaluate ht.hn hb]
      unfold Tetrad.contract
      ring
    _ = S.trace B := by
      rw [ht.contract hs.hu (hc _),ht.contract hs.hv (hc _),
        ht.contract hs.hl (hc _),ht.contract hs.hn (hc _),trace]
      ring

lemma pair_eq (hs : S.Valid M y) (ht : T.Valid M y) {f g : Event → ℝ}
    (hf : IsLinearMap ℝ f) (hg : IsLinearMap ℝ g) :
    T.contract f g = S.contract f g := by
  refine hs.trace_eq ht (B := fun a b => f a * g b) ?_ ?_
  · intro v
    exact ⟨fun a b => by rw [hf.map_add,add_mul],
      fun c a => by rw [hf.map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]⟩
  · intro u
    exact ⟨fun a b => by rw [hg.map_add,mul_add],
      fun c a => by rw [hg.map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]⟩

lemma lower_eq (hs : S.Valid M y) (ht : T.Valid M y) (a b c d : Event) :
    T.contract (M.K y a b) (M.K y c d) = S.contract (M.K y a b) (M.K y c d) :=
  hs.pair_eq ht (M.lowerForm y a b).isLinear (M.lowerForm y c d).isLinear

lemma R_eq (hs : S.Valid M y) (ht : T.Valid M y) : T.R M y = S.R M y := by
  funext a b c d
  rw [R,R,hs.lower_eq ht,hs.lower_eq ht]

end Valid

end Tetrad

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
