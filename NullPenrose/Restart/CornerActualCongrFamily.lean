module

public import NullPenrose.Restart.RadialNull
public import NullPenrose.Restart.CornerActualCongr

/-!
# Transverse affine null geodesics on a common open interval
-/

@[expose] public section

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Chart.TransverseFamily

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

open Transverse Reduction Quasilinear Quasilinear.Wave
open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat pair)
open Matrix
open scoped Matrix.Norms.Operator

/-- An angular family of null affine geodesics on both sides of a cut.
The angular law records the conserved pairing for arbitrary initial data. -/
structure Family (g : Spacetime → Mat) (D : Set Spacetime) (X N : Plane → Spacetime)
    (K : Set Plane) (Γ V : ℝ × Plane → Spacetime) (ε : ℝ) : Prop where
  initial : ∀ x ∈ K, Γ (0,x) = X x
  velocity : ∀ x ∈ K, V (0,x) = N x
  smooth : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ K, ContDiffAt ℝ ∞ Γ (t,x)
  regular : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ K, ContDiffAt ℝ ∞ V (t,x)
  mem : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ K, Γ (t,x) ∈ D
  tangent : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ K, HasDerivAt (fun s => Γ (s,x)) (V (t,x)) t
  geodesic : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ K, HasDerivAt (fun s => V (s,x))
    (-(fun k => pair (RadialChart.christoffel g (Γ (t,x)) k) (V (t,x)) (V (t,x)))) t
  null : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ K, pair (g (Γ (t,x))) (V (t,x)) (V (t,x)) = 0
  angular : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ K, ∀ w : Plane,
    pair (g (Γ (t,x))) (V (t,x)) (fderiv ℝ Γ (t,x) (0,w)) =
      pair (g (X x)) (N x) (fderiv ℝ X x w)


end NullPenrose.Characteristic.Goursat.Chart.TransverseFamily
