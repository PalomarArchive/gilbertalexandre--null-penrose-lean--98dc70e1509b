module

public import NullPenrose.Uniformization.FGGeodesicEquation


/-!
# Null initial rays at the conformal boundary

The compact initial family launches at unit inward coordinate speed with
time component σ. In either null orientation the spatial projection has
identity differential at the boundary.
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


def initial (A : Data) (σ : ℝ) (x : V3) : State := (origin A x,(1,σ,0))

def shell (A : Data) (σ : ℝ) := Set.range (fun x : Sph => initial A σ (pt x))

abbrev Rays (A : Data) (σ : ℝ) := Flow.Germ (spray A) (shell A σ)

lemma rays (A : Data) (σ : ℝ) : Nonempty (Rays A σ) := by
  apply Flow.germ
  · apply isCompact_range
    unfold initial origin
    fun_prop
  · rintro _ ⟨x,rfl⟩
    exact spray_smooth A x _

namespace Rays

variable {A : Data} {σ : ℝ} (G : Rays A σ)

def point (p : X) : Cyl := (G.map (initial A σ p.2,p.1)).1

def speed (p : X) : Cyl := (G.map (initial A σ p.2,p.1)).2

@[simp] lemma point_zero (y : V3) : G.point (0,y) = origin A y := by
  simp [point,G.zero,initial]

@[simp] lemma speed_zero (y : V3) : G.speed (0,y) = (1,σ,0) := by
  simp [speed,G.zero,initial]

lemma point_smooth (x : Sph) : ContDiffAt ℝ ∞ G.point (wall x) := by
  apply ContDiffAt.fst
  exact (G.smooth _ ⟨x,rfl⟩).comp (f := fun p : X => (initial A σ p.2,p.1))
    (wall x) (by unfold initial origin; fun_prop)

lemma speed_smooth (x : Sph) : ContDiffAt ℝ ∞ G.speed (wall x) := by
  apply ContDiffAt.snd
  exact (G.smooth _ ⟨x,rfl⟩).comp (f := fun p : X => (initial A σ p.2,p.1))
    (wall x) (by unfold initial origin; fun_prop)

lemma point_regular : ContDiff ℝ 2 G.point := by
  apply ContDiff.fst
  exact G.regular.comp (f := fun p : X => (initial A σ p.2,p.1))
    (by unfold initial origin; fun_prop)

lemma speed_regular : ContDiff ℝ 2 G.speed := by
  apply ContDiff.snd
  exact G.regular.comp (f := fun p : X => (initial A σ p.2,p.1))
    (by unfold initial origin; fun_prop)

lemma point_diff (p : X) : DifferentiableAt ℝ G.point p :=
  G.point_regular.differentiable (by norm_num) p

lemma speed_diff (p : X) : DifferentiableAt ℝ G.speed p :=
  G.speed_regular.differentiable (by norm_num) p

lemma solve_near (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x),
      HasDerivAt (fun s => G.point (s,p.2)) (G.speed p) p.1 ∧
      HasDerivAt (fun s => G.speed (s,p.2))
        (acceleration A (G.point p,G.speed p)) p.1 := by
  have hc : ContinuousAt (fun p : X => (initial A σ p.2,p.1)) (wall x) := by
    unfold initial origin
    fun_prop
  filter_upwards [hc.eventually (G.solve _ ⟨x,rfl⟩)] with p hp
  exact ⟨(ContinuousLinearMap.fst ℝ Cyl Cyl).hasFDerivAt.comp_hasDerivAt _ hp,
    (ContinuousLinearMap.snd ℝ Cyl Cyl).hasFDerivAt.comp_hasDerivAt _ hp⟩

lemma point_prime (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), fderiv ℝ G.point p (1,0) = G.speed p := by
  filter_upwards [G.solve_near x] with p hp
  have hd : HasDerivAt (fun s => G.point (s,p.2)) (fderiv ℝ G.point p (1,0)) p.1 :=
    (G.point_diff (p.1,p.2)).hasFDerivAt.comp_hasDerivAt p.1 (l := G.point)
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact hd.unique hp.1

lemma speed_prime (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x),
      fderiv ℝ G.speed p (1,0) = acceleration A (G.point p,G.speed p) := by
  filter_upwards [G.solve_near x] with p hp
  have hd : HasDerivAt (fun s => G.speed (s,p.2)) (fderiv ℝ G.speed p (1,0)) p.1 :=
    (G.speed_diff (p.1,p.2)).hasFDerivAt.comp_hasDerivAt p.1 (l := G.speed)
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact hd.unique hp.2

lemma initial_derivative (y u : V3) :
    fderiv ℝ G.point (0,y) (0,u) = (0,0,u) := by
  have hi : HasFDerivAt (fun x : V3 => ((0,x) : X))
      (ContinuousLinearMap.inr ℝ ℝ V3) y :=
    (ContinuousLinearMap.inr ℝ ℝ V3).hasFDerivAt
  have hd := (G.point_diff (0,y)).hasFDerivAt.comp y hi
  have h : HasFDerivAt (origin A)
      ((0 : V3 →L[ℝ] ℝ).prod ((0 : V3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V3))) y :=
    (hasFDerivAt_const (0:ℝ) y).prodMk
      ((hasFDerivAt_const A.t₀ y).prodMk (hasFDerivAt_id y))
  have he : G.point ∘ (fun x : V3 => ((0,x) : X)) = origin A := by
    ext1 x
    exact G.point_zero x
  rw [he] at hd
  exact DFunLike.congr_fun (hd.unique h) u

lemma point_wall_derivative (x : Sph) (b : X) :
    fderiv ℝ G.point (wall x) b = (b.1,σ*b.1,b.2) := by
  have hv := (G.point_prime x).self_of_nhds
  change fderiv ℝ G.point (0,pt x) (1,0) = G.speed (0,pt x) at hv
  change fderiv ℝ G.point (0,pt x) b = _
  have he : b = b.1 • ((1,0) : X) + (0,b.2) := by simp
  conv_lhs => rw [he,map_add,map_smul,hv,G.initial_derivative,G.speed_zero]
  simp [mul_comm]

end Rays
end Geodesic

end NullPenrose.Uniformization.FG
end
