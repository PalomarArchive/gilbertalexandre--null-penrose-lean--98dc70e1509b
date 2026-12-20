module

public import NullPenrose.Uniformization.SachsCylinderRow

/-!
# Cancellation in the incoming Einstein contraction
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Cylinder.Foliation

open Jet
open Sachs.Metric (Dir Label)

variable {D : Cylinder} {a r : ℝ} {X : Fields} {L : D.Foliation a}

namespace Physical

variable (H : L.Physical X) (hr : a < r)
include H hr

variable {x : Sph} {T : Tetrad} (ht : T.Valid D.M (L.chart (r,pt x)))
include ht

local notation "y₀" => L.chart (r,pt x)
local notation "R" => T.R D.M (L.chart (r,pt x))
local notation "Ric" => T.ricci D.M (L.chart (r,pt x))
local notation "e" => fun i => L.frame (Label.axis i) (r,pt x)
local notation "l" => L.frame Label.out (r,pt x)
local notation "n" => L.frame Label.inward (r,pt x)

lemma einstein_screen :
    T.einstein D.M 0 y₀ l n =
      (∑ i, ∑ j, (product X).qInv r x i j * Ric ((e) i) ((e) j)) / 2 := by
  change Ric l n - (T.trace (Ric) / 2 + 3 * 0) * D.M.g y₀ l n = _
  rw [H.trace hr ht (T.ricci_first D.M _) (T.ricci_last D.M _),H.pair hr,
    ricci_symm hr ht n l]
  ring

lemma angular_ricci (i j : Idx) :
    Ric ((e) i) ((e) j) =
      R l ((e) i) n ((e) j) + R l ((e) j) n ((e) i) +
      ∑ k, (L.component X T r x (some k) (some i) (.axis j)).2.2 k := by
  rw [H.ricci hr ht,R_swap hr ht l,R_swap hr ht n _ _ l,R_flip hr ht n]
  simp only [component,raised,Sachs.Metric.liftForm,spatial]
  ring

lemma incoming_row :
    T.einstein D.M 0 y₀ l n =
      (∑ i, (L.component X T r x none (some i) .inward).2.2 i) +
      (∑ i, ∑ j, (product X).qInv r x i j *
        (∑ k, (L.component X T r x (some k) (some i) (.axis j)).2.2 k)) / 2 := by
  have he : ∑ i, ∑ j, (product X).qInv r x i j * R l ((e) i) n ((e) j) =
      ∑ i, ∑ j, (product X).qInv r x i j * R l ((e) j) n ((e) i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [H.qInv_symmetric hr]
  simp only [H.einstein_screen hr ht,H.angular_ricci hr ht,mul_add,Finset.sum_add_distrib,← he]
  simp only [component,raised,Sachs.Metric.liftForm,spatial]
  ring

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
