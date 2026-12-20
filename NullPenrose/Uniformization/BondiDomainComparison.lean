module

public import NullPenrose.Uniformization.BondiLocalizedProfiles
public import NullPenrose.Uniformization.BondiIntrinsicConstraints
public import NullPenrose.Uniformization.BondiIntrinsicPressure
public import NullPenrose.Uniformization.BondiIntrinsicExtension

/-!
# Physical graph comparison from the angular equations

Pass to smooth representatives in the luminosity gauge below the graph.
The local comparison transports back to the original coefficients, including
the angular derivatives in the graph pressure and the Koszul connection.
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
open Tensor Horizon Horizon.Gaussian RN

open Reading Luminosity NullPenrose.Potential.Schauder Ambient
open scoped ContDiff

namespace Intrinsic

variable {X Y : Luminosity.Fields} {C : Cut} {W U : EM.TwoForm} {p : Ex} {a : ℝ}

lemma Equations.copy (h : Equations X C) (f : X.IdenticalAbove Y C)
    (hy : Y.LuminosityAbove C) : Equations Y C := by
  refine ⟨hy,?_,?_,?_,fun r x hr i => f.connection r x hr i (h.connection r x hr i),
    fun r x hr => f.luminosity r x hr (h.luminosity r x hr)⟩
  · exact fun r x hr => (h.outgoing r x hr).trans_eq (f r x hr).outgoing
  · exact fun r x hr => (h.incoming r x hr).trans_eq (f r x hr).incoming
  intro r x hr
  have hj : X.j.atPoint r x = Y.j.atPoint r x := (f r x hr).outgoing
  have he : X.e.atPoint r x = Y.e.atPoint r x := (f r x hr).incoming
  rw [←f.square_J r x hr,←hj,←he]
  exact h.cone r x hr

theorem comparison (P : Compact.Profiles X) (h : Equations X C)
    (hC : ContDiff ℝ ∞ C.radius) (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x)) :
    Comparison X C (Rest.momentum P.mass) := by
  obtain ⟨a,ha,hb,Y,f,hf,hg⟩ := h.gauge.extend
  have E := h.copy f (fun r x hr => hg r ((hb x).trans_le hr) x)
  let k : Ex := ⟨3,show (2:ℝ)<3 by norm_num⟩
  have s := E.on_collar (profiles P hf) k ha hb hg
  exact localized P hC hp hf f s f.graphPressure

end Intrinsic

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
