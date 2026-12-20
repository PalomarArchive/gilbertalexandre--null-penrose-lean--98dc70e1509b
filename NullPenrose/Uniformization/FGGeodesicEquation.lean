module

public import NullPenrose.Uniformization.FGGeodesicMetric


/-!
# Geodesic equation in ambient angular coordinates

Constraining the compactified geodesics to the unit sphere adds a normal
reaction term. Its coefficient is fixed by differentiating the constraint
twice. The same spray preserves each nearby concentric sphere.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK

open Matrix

namespace Geodesic


local instance : NormedAddCommGroup (Cyl →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := Cyl) (F := Form) (σ₁₂ := RingHom.id ℝ)
local instance : NormedSpace ℝ (Cyl →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedSpace (E := Cyl) (F := Form) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

abbrev State := Cyl × Cyl

def radial (c : Cyl) : Covector :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => c.2.2 ⬝ᵥ w.2.2
    map_add' := fun _ _ => dotProduct_add _ _ _
    map_smul' := fun _ _ => dotProduct_smul _ _ _
  }

lemma radial_apply (c w : Cyl) : radial c w = c.2.2 ⬝ᵥ w.2.2 := rfl

lemma radial_regular : ContDiff ℝ ∞ radial := by
  rw [contDiff_iff_contDiffAt]
  intro c
  apply contDiffWithinAt_clm_apply.mpr
  intro w
  simp only [radial_apply,dotProduct]
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.mul _ contDiffAt_const
  fun_prop

variable (A : Data)

/-- Lowered Christoffel term evaluated twice on the velocity. -/
def christoffel (p : State) : Covector :=
  fderiv ℝ (form A) p.1 p.2 p.2 -
    (1/2 : ℝ) • (((fderiv ℝ (form A) p.1).flip p.2).flip p.2)

lemma christoffel_apply (c v w : Cyl) :
    christoffel A (c,v) w = fderiv ℝ (form A) c v v w - fderiv ℝ (form A) c w v v / 2 := by
  change fderiv ℝ (form A) c v v w - 1/2 * fderiv ℝ (form A) c w v v = _
  ring

lemma christoffel_smooth (x : Sph) (v : Cyl) :
    ContDiffAt ℝ ∞ (christoffel A) (origin A (pt x),v) := by
  refine contDiffWithinAt_clm_apply.mpr fun w => ?_
  have h : ContDiffAt ℝ ∞ (fun p : State => fderiv ℝ (form A) p.1)
      (origin A (pt x),v) :=
    ((form_smooth A x).fderiv_right (m := ∞) (by simp)).comp (f := Prod.fst) (origin A (pt x),v) contDiffAt_fst
  have he (p : State) : christoffel A p w = fderiv ℝ (form A) p.1 p.2 p.2 w -
      fderiv ℝ (form A) p.1 w p.2 p.2 / 2 := christoffel_apply A _ _ _
  simp only [he]
  exact (((h.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).clm_apply contDiffAt_const).sub
    ((((h.clm_apply contDiffAt_const).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).div_const 2)

def normal (c : Cyl) : Cyl := (form A c).inverse (radial c)

lemma normal_origin (x : V3) : normal A (origin A x) = (0,0,x) := by
  have he : radial (origin A x) = form A (origin A x) (0,0,x) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [radial_apply,at_zero]
    simp [origin]
  exact (inv_wall A x).inverse_apply_eq.mpr he

lemma radial_normal (x : Sph) : radial (origin A (pt x)) (normal A (origin A (pt x))) = 1 := by
  rw [normal_origin,radial_apply]
  exact pt_dot_self x

lemma normal_smooth (x : Sph) : ContDiffAt ℝ ∞ (normal A) (origin A (pt x)) :=
  (inverse_regular A x).clm_apply radial_regular.contDiffAt

def force (p : State) : Cyl := (form A p.1).inverse (christoffel A p)

lemma force_smooth (x : Sph) (v : Cyl) :
    ContDiffAt ℝ ∞ (force A) (origin A (pt x),v) :=
  ((inverse_regular A x).comp (f := Prod.fst) (origin A (pt x),v) contDiffAt_fst).clm_apply (christoffel_smooth A x v)

def reaction (p : State) : ℝ :=
  (radial p.1 (force A p) - radial p.2 p.2) / radial p.1 (normal A p.1)

lemma reaction_smooth (x : Sph) (v : Cyl) :
    ContDiffAt ℝ ∞ (reaction A) (origin A (pt x),v) := by
  have hp : ContDiffAt ℝ ∞ (fun p : State => radial p.1) (origin A (pt x),v) :=
    radial_regular.contDiffAt.comp (f := Prod.fst) (origin A (pt x),v) contDiffAt_fst
  exact ((hp.clm_apply (force_smooth A x v)).sub
    ((radial_regular.contDiffAt.comp _ contDiffAt_snd).clm_apply contDiffAt_snd)).div
    (hp.clm_apply ((normal_smooth A x).comp (f := Prod.fst) (origin A (pt x),v) contDiffAt_fst)) (by
      simpa only [radial_normal] using (one_ne_zero : (1:ℝ) ≠ 0))

def acceleration (p : State) : Cyl := reaction A p • normal A p.1 - force A p

lemma acceleration_smooth (x : Sph) (v : Cyl) :
    ContDiffAt ℝ ∞ (acceleration A) (origin A (pt x),v) :=
  ((reaction_smooth A x v).smul ((normal_smooth A x).comp (f := Prod.fst) (origin A (pt x),v) contDiffAt_fst)).sub
    (force_smooth A x v)

def spray (p : State) : State := (p.2, acceleration A p)

lemma spray_smooth (x : Sph) (v : Cyl) :
    ContDiffAt ℝ ∞ (spray A) (origin A (pt x),v) :=
  contDiffAt_snd.prodMk (acceleration_smooth A x v)

lemma radial_acceleration (x : Sph) :
    ∀ᶠ c in 𝓝 (origin A (pt x)), ∀ v,
      radial c (acceleration A (c,v)) + radial v v = 0 := by
  have hn : radial (origin A (pt x)) (normal A (origin A (pt x))) ≠ 0 := by
    rw [radial_normal]
    exact one_ne_zero
  filter_upwards [((radial_regular.contDiffAt.clm_apply
      (normal_smooth A x)).continuousAt.eventually_ne hn)] with c hc v
  simp only [acceleration,reaction,map_sub,map_smul,smul_eq_mul]
  rw [div_mul_cancel₀ _ hc]
  ring

lemma geodesic_equation (x : Sph) :
    ∀ᶠ c in 𝓝 (origin A (pt x)), ∀ v w,
      form A c (acceleration A (c,v)) w + fderiv ℝ (form A) c v v w =
        fderiv ℝ (form A) c w v v / 2 + reaction A (c,v) * radial c w := by
  filter_upwards [invertible_near A x] with c hc v w
  simp only [acceleration,normal,force,map_sub,map_smul,raising A hc,
    sub_apply,smul_apply,
    smul_eq_mul,christoffel_apply]
  ring

end Geodesic

end NullPenrose.Uniformization.FG
end
