module

public import NullPenrose.Uniformization.BondiCompactEnergy
public import NullPenrose.Uniformization.BondiTerminalPressure

/-!
# Smooth compactification of luminosity data

The metric perturbation and connection vanish to first order, the
two null fluxes vanish to fourth order, and the renormalized incoming
expansion extends across infinity. We derive all finite-energy bounds
and all differentiated estimates from these five extensions.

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

open NullPenrose.ShearedFit
open scoped ContDiff

namespace Compact

open Luminosity Ambient NullPenrose.Potential.Schauder

lemma Profile.linear {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ} {F G : Base3 → Y}
    (h : Profile n F G) (L : Y →L[ℝ] Z) :
    Profile n (fun z => L (F z)) (fun z => L (G z)) := by
  refine ⟨L.contDiff.comp h.smooth,L.contDiff.comp h.regular,?_⟩
  filter_upwards [h.tail] with r hr
  intro x
  rw [hr x,map_smul]

lemma Profile.pi {ι Y : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} {F G : ι → Base3 → Y} (h : ∀ i, Profile n (F i) (G i)) :
    Profile n (fun z i => F i z) (fun z i => G i z) := by
  refine ⟨contDiff_pi.mpr (fun i => (h i).smooth),
    contDiff_pi.mpr (fun i => (h i).regular),?_⟩
  filter_upwards [eventually_all.mpr fun i => (h i).tail] with r hr
  intro x
  exact funext (fun i => hr i x)

/-- The independent extensions are taken in the given sky labels.
The mixed matter current requires no extra asymptotic assumption. -/
structure Profiles (X : Fields) where
  H : Idx → Idx → Base3 → ℝ
  W : Idx → Base3 → ℝ
  M : Base3 → ℝ
  j : Base3 → ℝ
  e : Base3 → ℝ
  metric : ∀ i j, Profile 1 (SkyFamily.perturb X i j) (H i j)
  connection : ∀ i, Profile 1 (X.w i).val (W i)
  pressure : Profile 0 X.z.val M
  outgoing : Profile 4 X.j.val j
  incoming : Profile 4 X.e.val e

namespace Profiles

variable {X : Fields} (P : Profiles X)

include P in
lemma differentiated : SkyFamily.Differentiated X :=
  ⟨⟨fun i j => (P.metric i j).scaled _,P.outgoing.scaled _⟩,
    fun i => (P.connection i).scaled _,P.pressure.scaled _⟩

def first (z : Base3) := Smooth.matrix (fun i j => P.H i j z)
def form (z : Base3) : V3 := fun i => P.W i z
def mass : C(Sph,ℝ) := (2:ℝ)⁻¹ • (Sobolev.Smooth.atRadius P.pressure.regular 0).sf

lemma deviation : Profile 1 (Smooth.deviation X) P.first :=
  (Profile.pi fun i => Profile.pi fun j => P.metric i j).linear Smooth.matrix

lemma tor : Profile 1 (Smooth.connection X) P.form := Profile.pi P.connection

lemma renormalized : Tendsto X.z.continuousMap atTop (𝓝 ((2:ℝ) • P.mass)) := by
  simpa only [pow_zero,one_smul,mass,smul_inv_smul₀ (two_ne_zero' ℝ)]
    using! P.pressure.map_limit

lemma derivative (i j : Idx) : Profile 2 (X.g.dot i j).val (Profile.radialPart 1 (P.H i j)) := by
  have he : (X.g.dot i j).val = fun z => fderiv ℝ (SkyFamily.perturb X i j) z (1,0) := by
    funext z
    have hd : HasDerivAt (fun r => SkyFamily.perturb X i j (r,z.2))
        ((X.g.dot i j).val z) z.1 :=
      (Sobolev.slice_hasDeriv (X.g i j).smooth z.1 z.2).sub_const (sphere i j z.2)
    exact hd.unique (Sobolev.slice_hasDeriv (P.metric i j).smooth z.1 z.2)
  rw [he]
  exact (P.metric i j).derivative_r

include P in
theorem solves (p : Ex) {a : ℝ} (ha : 0 < a)
    (hg : ∀ r > a, ∀ x : Sph,
      (∀ i j, (X.g i j).atPoint r x = (X.g j i).atPoint r x) ∧
      (∀ j, ∑ i, pt x i * (X.g i j).atPoint r x = 0) ∧
      det2 (X.g.atRadius r) (pt x) = 2 ∧
      ∑ i, pt x i * (X.w i).atPoint r x = 0 ∧ ∑ i, pt x i * (X.J i).atPoint r x = 0 ∧
      0 ≤ X.j.atPoint r x ∧ 0 ≤ X.e.atPoint r x ∧
      X.square X.J r x ≤ 4 * r ^ 2 * (X.j.atPoint r x * X.e.atPoint r x))
    (hw : ∀ r > a, ∀ x : Sph, ∀ i,
      2 * r * (X.w i).atPoint r x + r ^ 2 * (X.w.dot i).atPoint r x =
      r ^ 2 * (-X.divShear r i (pt x) + Sobolev.tangentD i (X.kappa r) (pt x) +
        (X.J i).atPoint r x))
    (hz : ∀ r > a, ∀ x : Sph, X.z.dot.atPoint r x + X.kappa r (pt x) * X.z.atPoint r x =
      1 - X.curvature r x + X.div r x + X.square X.w r x + r * X.kappa r (pt x) +
        r ^ 2 * X.e.atPoint r x) : X.Solves p a := by
  refine ⟨ha,fun r hr x => (hg r hr x).1,fun r hr x => (hg r hr x).2.1,
    fun r hr x => (hg r hr x).2.2.1,fun r hr x => (hg r hr x).2.2.2.1,
    fun r hr x => (hg r hr x).2.2.2.2.1,fun r hr x => (hg r hr x).2.2.2.2.2.1,
    fun r hr x => (hg r hr x).2.2.2.2.2.2.1,fun r hr x => (hg r hr x).2.2.2.2.2.2.2,
    ?_,Compact.metric P.derivative p a,P.outgoing.flux p a,P.incoming.incoming a,hw,hz⟩
  intro i j φ hφ
  exact (P.metric i j).distribution _ (hφ.continuous.comp continuous_subtype_val)

end Profiles

end Compact

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
