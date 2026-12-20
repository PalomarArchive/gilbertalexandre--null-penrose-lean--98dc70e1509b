module

public import NullPenrose.Uniformization.FGGeodesicGraph
public import NullPenrose.Uniformization.FGCharge

/-!
# Characteristic graph and AdS charges from the metric coefficients alone

Either sign of the null normal produces a smooth constant-time arrival
sheet. Its leading expansion and all the limiting charges are determined
by the prescribed metric, without an initial eikonal solution.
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

open Matrix NullPenrose.SphereGreenOperator

namespace Geodesic

theorem Rays.Coordinates.expansion {A : Data} {σ : ℝ} {G : Rays A σ}
    (C : G.Coordinates) (hσ : σ^2 = 1) :
    Agree 4 C.data.φ (C.data.model σ) ∧
      Agree 3 (dz C.data.φ) (fun p => σ * minus p.1) := by
  obtain ⟨s,_,he,hd⟩ := Data.null_graph_expansion (C.null hσ)
  obtain ⟨x⟩ : Nonempty Sph := inferInstance
  have hh := hd.boundary (by decide) x
  rw [C.arrival_rate] at hh
  have hs : σ = s := by simpa [minus,wall,cut] using hh
  subst s
  exact ⟨he,hd⟩

theorem construct {L t₀ σ : ℝ} {tt : Cyl → ℝ} {ta : Cyl → V3} {aa : Cyl → Mat}
    (hL : 0 < L) (hσ : σ^2 = 1)
    (htt : ∀ x : Sph, ContDiffAt ℝ ∞ tt (0,t₀,pt x))
    (hta : ∀ i (x : Sph), ContDiffAt ℝ ∞ (fun c => ta c i) (0,t₀,pt x))
    (haa : ∀ i j (x : Sph), ContDiffAt ℝ ∞ (fun c => aa c i j) (0,t₀,pt x))
    (hm : ∀ z t (x : Sph), pt x ⬝ᵥ ta (z,t,pt x) = 0)
    (ha : ∀ z t (x : Sph), aa (z,t,pt x) *ᵥ pt x = 0)
    (hs : ∀ z t (x : Sph), (aa (z,t,pt x)).IsSymm)
    (hc : ∀ x : Sph, Matrix.trace (aa (0,t₀,pt x)) = tt (0,t₀,pt x)) :
    ∃ A : Data, A.L = L ∧ A.t₀ = t₀ ∧ A.tt = tt ∧ A.ta = ta ∧ A.aa = aa ∧
      A.IsNull ∧ (∀ x, dz A.φ (wall x) = σ) ∧
      Agree 4 A.φ (fun p => t₀ + σ * (p.1 - p.1^3/12)) ∧
      Agree 3 (dz A.φ) (fun p => σ * (1 - p.1^2/4)) ∧
      ∃ B : A.Atlas,
        (∀ᶠ z in 𝓝[>] (0:ℝ), A.Uniformizes z (B.radius z) (B.angle z) ∧
          (∀ x, 0 < B.radius z x) ∧ ∀ τ, Integrable (B.density τ z) skyMeasure) ∧
        ∀ τ : ℝ,
          Tendsto (B.energy τ) (𝓝[>] 0) (𝓝 (3 * L / 4 * ∫ x, tt (0,t₀,pt x) ∂skyMeasure)) ∧
          Tendsto (B.dipole τ) (𝓝[>] 0)
            (𝓝 ((3 * L / 4) • ∫ x, tt (0,t₀,pt x) • (x:Fit.E3) ∂skyMeasure)) := by
  let A₀ : Data := ⟨L,t₀,fun _ => t₀,tt,ta,aa,hL,fun _ => contDiffAt_const,fun _ => rfl,
    htt,hta,haa,hm,ha,hs,hc⟩
  obtain ⟨G⟩ := rays A₀ σ
  obtain ⟨C⟩ := G.coordinates
  have hn := C.null hσ
  obtain ⟨he,hd⟩ := C.expansion hσ
  exact ⟨C.data,rfl,rfl,rfl,rfl,rfl,hn,C.arrival_rate,he,hd,Data.boundary_limit hn⟩

end Geodesic

end NullPenrose.Uniformization.FG
end
