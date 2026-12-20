module

public import NullPenrose.Restart.CornerClosed
public import NullPenrose.Restart.GaugeRegularity

/-!
# Coordinate components of a scalar-principal wave system
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix

theorem to_axis (i : Slot) : toChart (axis i) = Pi.single i 1 := by
  rw [← chart_axis,to_from]

variable {u : Spacetime → F} {p : Slice}

theorem coord_first (hu : ContDiffAt ℝ ∞ u (toChart p)) (i : Slot) :
    first (u ∘ toChart) p i = NullPenrose.Curvature.pd i u (toChart p) := by
  rw [first,first_comp _ (hu.differentiableAt (by simp)),to_axis]
  rfl

theorem coord_second (hu : ContDiffAt ℝ ∞ u (toChart p)) (i j : Slot) :
    second (u ∘ toChart) p i j =
      NullPenrose.Curvature.pd i (NullPenrose.Curvature.pd j u) (toChart p) := by
  rw [second,second_comp _ hu,to_axis,to_axis]
  rfl

open NullPenrose.Curvature (pd)

theorem apply_pd {q : Spacetime} (c : F →L[ℝ] ℝ)
    (hu : DifferentiableAt ℝ u q) (i : Slot) : c (pd i u q) = pd i (c ∘ u) q := by
  rw [pd,pd,fderiv_comp q c.differentiableAt hu,c.fderiv]
  rfl

theorem apply_pd_pd {q : Spacetime} (c : F →L[ℝ] ℝ)
    (hu : ContDiffAt ℝ ∞ u q) (i j : Slot) :
    c (pd i (pd j u) q) = pd i (pd j (c ∘ u)) q := by
  have he : c ∘ pd j u =ᶠ[𝓝 q] pd j (c ∘ u) := by
    filter_upwards [(hu.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with y hy
    exact apply_pd c (hy.differentiableAt (by simp)) j
  have hd : ContDiffAt ℝ ∞ (pd j u) q :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  rw [apply_pd c (hd.differentiableAt (by simp)),
    pd,pd,he.fderiv_eq]

theorem coord_component (hu : ContDiffAt ℝ ∞ u (toChart p)) (c : F →L[ℝ] ℝ) (i : Slot) :
    c (first (u ∘ toChart) p i) = pd i (c ∘ u) (toChart p) := by
  rw [coord_first hu,apply_pd c (hu.differentiableAt (by simp))]

theorem coord_wave (hu : ContDiffAt ℝ ∞ u (toChart p)) (c : F →L[ℝ] ℝ)
    (g : Coord → Mat) :
    c (contract (fun i j => Gauge.inv g (toChart p) i j) (second (u ∘ toChart) p)) =
      Gauge.wave g (c ∘ u) (toChart p) := by
  simp only [contract,map_sum,map_smul,smul_eq_mul,coord_second hu,
    apply_pd_pd c hu,Gauge.wave]

variable {f : Slice → F}

theorem component_pd_at {p : Slice} (hf : ContDiffAt ℝ ∞ f p) (c : F →L[ℝ] ℝ) (i : Slot) :
    RadialChart.pd i (c ∘ f ∘ fromChart) (toChart p) = c (first f p i) := by
  have h : ContDiffAt ℝ ∞ (f ∘ fromChart) (toChart p) := by
    apply ContDiffAt.comp _ _ fromChart.contDiff.contDiffAt
    rwa [from_to]
  rw [Gauge.pd_identify ((c.contDiff.contDiffAt.comp _ h).differentiableAt (by simp)),
    ← coord_component h c,show (f ∘ fromChart) ∘ toChart = f by
      funext q; simp [from_to]]

theorem component_pd (hf : ContDiff ℝ ∞ f) (c : F →L[ℝ] ℝ) (p : Slice) (i : Slot) :
    RadialChart.pd i (c ∘ f ∘ fromChart) (toChart p) = c (first f p i) :=
  component_pd_at hf.contDiffAt c i

theorem component_wave_at {p : Slice} (hf : ContDiffAt ℝ ∞ f p) (c : F →L[ℝ] ℝ)
    (g : Coord → Mat) :
    (∑ i, ∑ j, (g (toChart p))⁻¹ i j * RadialChart.pd i
        (RadialChart.pd j (c ∘ f ∘ fromChart)) (toChart p)) =
      c (contract (fun i j => Gauge.inv g (toChart p) i j) (second f p)) := by
  have h : ContDiffAt ℝ ∞ (f ∘ fromChart) (toChart p) := by
    apply ContDiffAt.comp _ _ fromChart.contDiff.contDiffAt
    rwa [from_to]
  have hh := coord_wave h c g
  rw [show (f ∘ fromChart) ∘ toChart = f by funext q; simp [from_to]] at hh
  rw [hh]
  have hl : ContDiffAt ℝ 2 (c ∘ f ∘ fromChart) (toChart p) :=
    (c.contDiff.contDiffAt.comp _ h).of_le (by simp)
  simp only [Gauge.wave,Gauge.inv,Gauge.second_pd hl]

theorem component_wave (hf : ContDiff ℝ ∞ f) (c : F →L[ℝ] ℝ)
    (p : Slice) (g : Coord → Mat) :
    (∑ i, ∑ j, (g (toChart p))⁻¹ i j * RadialChart.pd i
        (RadialChart.pd j (c ∘ f ∘ fromChart)) (toChart p)) =
      c (contract (fun i j => Gauge.inv g (toChart p) i j) (second f p)) :=
  component_wave_at hf.contDiffAt c g

end Chart

end

end NullPenrose.Characteristic.Goursat
