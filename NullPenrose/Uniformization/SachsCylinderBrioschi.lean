module

public import NullPenrose.Uniformization.SachsCylinderContraction

/-!
# The curvature commutator in a moving frame on the cylinder

The product rule and the angular normal correction recover the ambient
Gaussian curvature tensor for any null tetrad.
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

namespace Cylinder.Jet

open Gaussian.Normal (N)

variable {M : Gaussian.Raw} {y : Event} {T : Tetrad}

lemma difference {a b c e ab ba ca cb ea eb cab cba : Event} :
    second M y a b c e ba ca ea cb cba - second M y b a c e ab cb eb ca cab -
        lower M y (ba-ab) c (cba-cab) e =
      M.naive y a b c e + (M.g y cb ea + M.K y a e cb + M.K y b c ea) -
        (M.g y ca eb + M.K y b e ca + M.K y a c eb) := by
  have hk : M.K y (ba - ab) c e = M.K y ba c e - M.K y ab c e := by
    simp only [Gaussian.Raw.K,Gaussian.Raw.d,map_sub,sub_apply]
    ring
  rw [second,second,lower,hk,map_sub,sub_apply,← M.compatible,← M.compatible,
    ← partialK_difference]
  ring

theorem curvature (H : T.Valid M y) (hs : M.Split y)
    {a b c e ab ba ca cb ea eb cab cba : Event}
    (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c) (he : Tan y.2.2 e)
    (hca : ca.2.2 ⬝ᵥ y.2.2 = -Gaussian.inner a c)
    (hcb : cb.2.2 ⬝ᵥ y.2.2 = -Gaussian.inner b c)
    (hea : ea.2.2 ⬝ᵥ y.2.2 = -Gaussian.inner a e)
    (heb : eb.2.2 ⬝ᵥ y.2.2 = -Gaussian.inner b e) :
    T.R M y a b c e =
      second M y a b c e ba ca ea cb cba - second M y b a c e ab cb eb ca cab -
        lower M y (ba-ab) c (cba-cab) e -
        T.contract (lower M y b c cb) (lower M y a e ea) +
        T.contract (lower M y a c ca) (lower M y b e eb) := by
  rw [difference,contraction H hcb hea,contraction H hca heb,hs.lower_normal ha he,
    hs.lower_normal hb hc,hs.lower_normal hb he,hs.lower_normal ha hc,Tetrad.R]
  simp only [Gaussian.Raw.naive,Gaussian.Raw.G,N]
  ring

end Cylinder.Jet

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
