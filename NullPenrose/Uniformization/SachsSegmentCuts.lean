module

public import NullPenrose.Uniformization.SachsSegmentArea

/-!
# Finite null experiments on the given cylinder

The determinant identity supplies the outgoing sign. Restriction to a graph
retains the original spacetime metric, initial area, dominant condition and,
when present, the same source-free two-forms.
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

include H h

lemma expanding (hr : a < r) : FinallyExpanding D.M (L.time r) := by
  intro y hy
  obtain ⟨x,rfl⟩ := point_of_unit hy
  have hh := (L.height r hr (pt x) hy).le
  obtain ⟨u,v,hp⟩ := (D.spacelike _ hh _ hy).pair hy
  refine ⟨horizontal u,horizontal v,hp.valid (D.split _ hh _ hy),?_⟩
  have ht := trace H h hr x one_pos hp.hu hp.hv hp.huu hp.huv hp.hvv
  have hs := mul_pos (h.positive.trans hr) (L.increasing r hr _ hy)
  have he : 0 < r * L.speed r (pt x) *
      (D.M.d (L.point r (pt x)) ell (horizontal u) (horizontal u) +
        D.M.d (L.point r (pt x)) ell (horizontal v) (horizontal v)) := by
    rw [ht]
    norm_num
  have hd := pos_of_mul_pos_right he hs.le
  change 0 < D.M.K (L.point r (pt x)) _ _ _ + D.M.K (L.point r (pt x)) _ _ _
  rw [Gaussian.Raw.K,Gaussian.Raw.K,D.M.d_symm _ (horizontal u) ell,
    D.M.d_symm _ (horizontal v) ell]
  linarith only [hd]

def segment (hr : a < r) : Affine.Segment where
  M := D.M
  T := L.time r
  smooth := D.smooth
  cut := L.cut r hr
  frame := ⟨(L.cut r hr).continuous,L.height r hr,fun _ hz => D.split _ hz.2.1 _ hz.1⟩
  spacelike := fun _ hz => D.spacelike _ hz.2.1 _ hz.1
  expanding := H.expanding h hr
  trapped := D.trapped

variable (hr : a < r)

lemma area : (H.segment h hr).geometry.aC = D.areaRadius := rfl

lemma energy (hd : D.Dominant) : (H.segment h hr).geometry.EnergyCondition 0 :=
  fun z hz => hd z.1 hz.2.1 _ hz.1

lemma source_free {W U : EM.TwoForm} (hc : D.Charged W U) :
    EM.SourceFree W U (H.segment h hr).M (H.segment h hr).T :=
  ⟨fun _ hz => hc.faraday _ hz.2.1 _ hz.1,fun _ hz => hc.gauss _ hz.2.1 _ hz.1,
    fun _ hz => hc.hodge _ hz.2.1 _ hz.1⟩

lemma residual {W U : EM.TwoForm} (hc : D.Charged W U) :
    W.ResidualEnergy (H.segment h hr).geometry 0 :=
  fun _ hz => hc.energy _ hz.2.1 _ hz.1

variable {F : V3 → V3} {ρ : Sph → ℝ} {d : ℝ}
    (U : X.AlignedCut p d r ρ F) (G : SkyInverse F)

include hr U G in
omit h in
lemma round {x : Sph} {y u v : V3} (hy : y ∈ S2) (hx : G.val y = pt x)
    (hu : u ⬝ᵥ y = 0) (hv : v ⬝ᵥ y = 0) :
    L.q r (G.val y) (fderiv ℝ G.val y u) (fderiv ℝ G.val y v) =
      (r * ρ x) ^ 2 * (u ⬝ᵥ v) := by
  have ht := G.tangent hy hu
  have hs := G.tangent hy hv
  rw [hx] at ht hs
  rw [hx,q,H.metric r hr x _ _ ht hs,mul_pow,mul_assoc]
  exact congrArg (r ^ 2 * ·) (G.metric U hy hx hu hv)

def sky : Affine.Sky (H.segment h hr).geometry where
  φ := G.val
  smooth := G.smooth
  bij := G.bijective
  conformal := by
    intro y hy
    obtain ⟨x,hx⟩ := G.at_point hy
    exact ⟨r * ρ x,mul_pos (h.positive.trans hr) (U.positive x),
      fun _ _ => H.round hr U G hy hx⟩

end Represents

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
