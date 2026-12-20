module

public import NullPenrose.Uniformization.SachsCylinderPhysical

/-!
# Intrinsic screen geometry from the measured metric

A product extension provides the existing angular calculus for the measured
screen metric. Its transverse and mixed coefficients play no role in the
spacetime calculation.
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

/-- Auxiliary product extension used only for the section metric. -/
def product (X : Fields) : Sachs.Metric where
  h i j := ⟨fun z => (X.g i j).val (z.1,z.2.2),
    (X.g i j).smooth.comp (contDiff_fst.prodMk contDiff_snd.snd)⟩
  Q := ⟨fun _ => 1,contDiff_const⟩
  U _ := ⟨fun _ => 0,contDiff_const⟩
  V := ⟨fun _ => 0,contDiff_const⟩

lemma product_slice (X : Fields) : (product X).slice = X.g := rfl

namespace Physical

variable (H : L.Physical X)
include H

lemma screen : (product X).Regular a := by
  refine ⟨H.start,?_⟩
  intro r hr x
  have he : ∀ᶠ z in 𝓝 (Sachs.point r x), a < z.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hr)
  filter_upwards [he] with z hz hy
  obtain ⟨y,he⟩ := point_of_unit hy
  rcases z with ⟨t,u,v⟩
  change pt y = v at he
  subst v
  refine ⟨H.start.trans hz,one_pos,?_,H.symmetric hz y,H.normal hz y,
    H.area _ hz y,H.positive hz y⟩
  exact dotProduct_zero _

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
