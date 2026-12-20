module

public import NullPenrose.Characteristic.LorentzScreen

/-!
# A uniform open Lorentzian collar

Compactness of the whole closed sheet provides a common neighborhood
of fixed positive radius, including points beyond either end.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Raw

variable (M : Raw)

def Collar (T : V3 → ℝ) (δ : ℝ) : Prop :=
  ∀ z ∈ tube T, ∀ y ∈ Metric.ball (atH z) δ, y.2.2 ∈ S2 → M.LorentzAt y

lemma collar {T : V3 → ℝ} (ht : Continuous T)
    (h : ∀ z ∈ tube T, M.LorentzAt (atH z)) : ∃ δ : ℝ, 0 < δ ∧ M.Collar T δ := by
  have hc := (compact_tube ht).image (atH_smooth (k := 1)).continuous
  have hd : atH '' tube T ⊆ M.domain := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨_,hv⟩ := h z hz
    exact hv.mem_domain
  obtain ⟨δ,hp,he⟩ := hc.exists_thickening_subset_open M.open_domain hd
  refine ⟨δ,hp,fun z hz y hy hx => M.lorentz (he ?_) hx⟩
  exact Metric.mem_thickening_iff.mpr ⟨atH z,mem_image_of_mem _ hz,hy⟩

end Raw

namespace Affine

theorem Geometry.collar (G : Geometry) : ∃ δ : ℝ, 0 < δ ∧ G.M.Collar G.T δ := by
  apply G.M.collar G.cut.continuous
  intro z hz
  exact G.M.lorentz (G.mem_domain hz) hz.1

theorem Segment.collar (D : Segment) : ∃ δ : ℝ, 0 < δ ∧ D.M.Collar D.T δ :=
  D.geometry.collar

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
