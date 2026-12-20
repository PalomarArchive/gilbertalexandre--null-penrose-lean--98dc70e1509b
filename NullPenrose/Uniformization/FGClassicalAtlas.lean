module

public import NullPenrose.Uniformization.FGConformalChart
public import NullPenrose.Uniformization.AlignedSmoothBoundary

/-!
# Classical aligned coordinates

Apply spherical uniformization in the classical order-two space to
obtain three derivatives of the angular maps. These coordinates realize
the physical metric used for the curvature and connection transfer.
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
lemma smooth_wallEnd_infty {B : Tensor} (hb : SmoothTensor B) (x : Sph) :
    ContDiffAt ℝ ∞ (wallEnd B) (0,(x:Fit.E3)) := by
  let F (p : ℝ × Fit.E3) := (p.1, ofLpL p.2)
  have hf : ContDiffAt ℝ ∞ F (0,(x:Fit.E3)) := by unfold F; fun_prop
  have h : ContDiffAt ℝ ∞ (fun p i j => B (F p) i j) (0,(x:Fit.E3)) :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (hb i j x).comp (f := F) (0,(x:Fit.E3)) hf
  exact asEnd.contDiff.contDiffAt.comp _ h

namespace Data
variable {A : Data} {z : ℝ}

namespace Atlas

/-- A classical realization of the aligned coordinates at the given z. -/
structure Coordinates (B : A.Atlas) (z : ℝ) where
  regular : A.RegularCut z
  F : V3 → V3
  G : V3 → V3
  hF : Sky.PositiveDiffeo F (3:ℕ)
  hG : ContDiff ℝ 3 G
  map : ∀ x, F (pt x) = pt (B.angle z x)
  inv : ∀ x, G (pt x) = pt ((B.angle z).symm x)
  metric : ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
    A.physical (A.atGraph (cut z x)) (fderiv ℝ A.atGraph (cut z x) (0,u))
      (fderiv ℝ A.atGraph (cut z x) (0,v)) =
      B.radius z (B.angle z x) ^ 2 * (fderiv ℝ F (pt x) u ⬝ᵥ fderiv ℝ F (pt x) v)

def Coordinates.chart {B : A.Atlas} (C : B.Coordinates z) (M : RoundMetric)
    (hR : ∀ y : Sph, M.R (pt y) = B.radius z y) : Chart A z M where
  regular := C.regular
  φ := B.angle z
  F := C.F
  G := C.G
  hF := fun x => by simpa using C.hF.smooth x
  hG := C.hG
  map := C.map
  inv := C.inv
  metric := fun x u v hu hv => by
    rw [hR,← C.metric x u v hu hv,C.regular.graphMetric x u v hu hv]

def Classical (B : A.Atlas) : Prop := ∀ᶠ z in 𝓝[>] (0:ℝ), Nonempty (B.Coordinates z)

end Atlas

/-- Existence of the aligned angular chart with the regularity required
for the comparison with finite characteristic data. -/
theorem atlas_classical (hn : A.IsNull) : ∃ B : A.Atlas, B.Classical := by
  obtain ⟨Q,hQ,he⟩ := compact_expansion hn
  obtain ⟨C,hC,scale,angle,h⟩ :=
    AdS.aligned_fg_classical A.compact (wallEnd Q) (smooth_wallEnd_infty hQ)
      (he.mono fun t ht => ⟨A.compact_radial t,A.compact_symm t,ht⟩)
  let B : A.Atlas :=
    ⟨scale,angle,C,hC,h.mono fun _ ht => ⟨ht.1,ht.2.1,ht.2.2.1⟩⟩
  refine ⟨B,?_⟩
  filter_upwards [h,regularCut hn,A.physical_compact] with t ht hr hg
  obtain ⟨F,hF,hφ,hq⟩ := ht.2.2.2
  obtain ⟨φ,G,hG,h₁,h₂⟩ := hF.inverse
  have hid : φ = angle t := by
    ext x i
    exact congrFun ((h₁ x).trans (hφ x).symm) i
  subst φ
  refine ⟨hr,F,G,hF,by simpa using hG,fun x => (hφ x).symm,fun y => (h₂ y).symm,?_⟩
  intro x u v hu hv
  rw [hg x u v hu hv,hq x u v hu hv,Atlas.radius,div_pow,mul_pow]
  change _ = A.L ^ 2 * (scale t (angle t x)) ^ 2 / t ^ 2 * _
  ring

end Data

end NullPenrose.Uniformization.FG
end
