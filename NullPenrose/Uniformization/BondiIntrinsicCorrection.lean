module

public import NullPenrose.Uniformization.BondiIntrinsicScale

/-!
# Smooth luminosity continuation past an arbitrary initial graph

A smooth radial retraction takes the whole generator to the collar
where the projected screen admits area normalization. The currents
only need angular projection.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient Rest Affine
open scoped ContDiff

namespace Luminosity.Fields.GaugeExtension

open GeometricPullback
open NullPenrose.Characteristic NullPenrose.ShearedFit

open Sachs.Metric

variable {X : Fields} {C : Cut} {ε : ℝ} (L : Clip C ε)

def rescale (g : Tensor) (i j : Idx) : Coeff where
  val z := (multiplier g).val (L.f z,z.2) * (g i j).val (L.f z,z.2)
  smooth := ((multiplier g).smooth.mul (g i j).smooth).comp (L.smooth.prodMk contDiff_snd)

lemma rescale_eq (g : Tensor) (t : ℝ) (x : Sph) (i j : Idx) :
    (rescale L g i j).atPoint t x =
      (multiplier g).atPoint (L.f (t,pt x)) x * (g i j).atPoint (L.f (t,pt x)) x := rfl

lemma rescale_area (g : Tensor) (t : ℝ) (x : Sph)
    (h : 1 < (density g).atPoint (L.f (t,pt x)) x) :
    det2 (Tensor.atRadius (rescale L g) t) (pt x) = 2 := by
  change (density (rescale L g)).atPoint t x = _
  rw [← multiplier_sq h]
  simp only [density_eq,rescale_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def corrected (X : Fields) : Fields where
  g := rescale L (screen X.g)
  w := projected X.w
  pressure := X.pressure
  j := X.j
  e := X.e
  J := projected X.J

lemma corrected_gauge (h : ∀ r (x : Sph), C.radius (pt x) - ε < r →
    1 < (density (screen X.g)).atPoint r x) (t : ℝ) (x : Sph) :
    (corrected L X).InGauge t x := by
  refine ⟨?_,?_,rescale_area L _ _ _ (h _ x (L.lands _ x)),
    projected_normal X.w _ _,projected_normal X.J _ _⟩
  · intro i j
    simp only [corrected,rescale_eq,screen_symmetric X.g _ x i j]
  intro j
  let r := L.f (t,pt x)
  let c := (multiplier (screen X.g)).atPoint r x
  change ∑ i, pt x i * (c * (screen X.g i j).atPoint r x) = 0
  simp only [mul_left_comm (pt x _) c,← Finset.mul_sum,screen_normal,mul_zero]

lemma corrected_same (h : X.LuminosityAbove C) : X.IdenticalAbove (corrected L X) C := by
  intro t x ht
  have H := h t x ht
  refine ⟨?_,fun i => (projected_fix _ t x H.2.2.2.1 i).symm,rfl,rfl,rfl,
    fun i => (projected_fix _ t x H.2.2.2.2 i).symm⟩
  intro i j
  have hf : L.f (t,pt x) = t := (L.fix t x ht).eq_of_nhds
  change (X.g i j).atPoint t x = (rescale L (screen X.g) i j).atPoint t x
  rw [rescale_eq,hf,multiplier_fix H,screen_fix H,one_mul]

end Luminosity.Fields.GaugeExtension

end NullPenrose.Uniformization.Bondi
end
