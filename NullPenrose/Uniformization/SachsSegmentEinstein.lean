module

public import NullPenrose.Uniformization.SachsSegmentTorsion

/-!
# Mixed Einstein contraction under the terminal boost
-/

@[expose] public section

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

variable {D : Cylinder} {a r : ℝ} {X : Fields} {p : Ex} {L : D.Foliation a}
    (H : L.Represents X) (h : X.Solves p a)

namespace Represents

variable (hr : a < r) {F : V3 → V3} {ρ : Sph → ℝ} {d : ℝ}
    (U : X.AlignedCut p d r ρ F) (G : SkyInverse F)
local notation "S" => H.sky h hr U G

lemma boost_invariant (T : Tetrad) (M : Gaussian.Raw) (y a b : Event) {c : ℝ} (hc : c ≠ 0) :
    T.einstein M 0 y (c⁻¹ • a) (c • b) = T.einstein M 0 y a b := by
  have hr : T.ricci M y (c⁻¹ • a) (c • b) = c⁻¹ • T.ricci M y a (c • b) :=
    (T.ricci_first M y _).map_smul c⁻¹ a
  rw [Tetrad.einstein,Tetrad.einstein,hr,(T.ricci_last M y a).map_smul,
    inv_smul_smul₀ hc,map_smul,map_smul,smul_apply,smul_inv_smul₀ hc]

lemma matter_at (hm : L.Matter X) (x : Sph) (θ φ : ℝ) (he : F (pt x) = nVec θ φ) :
    (S).matter 0 θ φ = X.e.atPoint r x := by
  have f := frameS θ φ
  let T := (S).cutFrame (nVec θ φ) (eθ θ φ) (eφ θ φ)
  have ht : T.Valid D.M (L.point r (G.val (nVec θ φ))) := (S).cutFrame_valid f
  have hx : G.val (nVec θ φ) = pt x := he ▸ G.left (pt_dot_self x)
  change T.einstein D.M 0 (L.point r (G.val (nVec θ φ))) ((S).outgoing (nVec θ φ))
    ((S).normal (nVec θ φ)) = _
  rw [H.outgoing h hr U G f.hxx,H.normal h hr U G f.hxx,
    boost_invariant T _ _ _ _ (div_pos ((S).R_pos _) (h.positive.trans hr)).ne',hx]
  rw [hx] at ht
  exact hm r hr x T ht

end Represents

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
