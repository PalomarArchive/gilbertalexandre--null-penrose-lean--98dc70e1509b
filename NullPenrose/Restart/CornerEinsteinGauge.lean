module

public import NullPenrose.Restart.CornerEinsteinOperator
public import NullPenrose.Restart.CornerGaugePropagation

/-!
# Gauge regularity and the physical interpretation of the packed characteristic field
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

namespace Einstein

open scoped Matrix.Norms.Operator

def evaluation (u : Slice → Value) (q : Coord) :=
  jet (fromChart q) (u (fromChart q)) (first u (fromChart q))

variable {u f : Slice → Value} {q : Coord} {p : Slice}

theorem evaluation_eq (hu : ContDiff ℝ ∞ u) (q : Coord) :
    evaluation u q = (q, metric u q, (metric u q)⁻¹, potential u q,
      pdM (metric u) q, pdA (potential u) q) := by
  have hm := metric_first hu (fromChart q)
  have ha := potential_first hu (fromChart q)
  rw [to_from] at hm ha
  rw [evaluation,jet,to_from,hm,ha]
  rfl

theorem evaluation_smooth (hu : ContDiff ℝ ∞ u) (hn : IsUnit (metric u q)) :
    ContDiffAt ℝ ∞ (evaluation u) q := by
  have ht := jet_smooth (fromChart q,u (fromChart q),first u (fromChart q)) hn
  have hi : ContDiffAt ℝ ∞ (fun p => (p,u p,first u p)) (fromChart q) :=
    contDiffAt_id.prodMk (hu.contDiffAt.prodMk (first_smooth hu.contDiffAt))
  exact (ht.comp (fromChart q) hi).comp q fromChart.contDiff.contDiffAt

variable (B : GaugeData)

def errors (u : Slice → Value) (p : Slice) :=
  GaugeWave.state (B.C (metric u)) (B.Υ (metric u) (potential u)) (toChart p)

def values (s : GaugeData.FirstJet) : GaugeWave.State :=
  (B.waveGauge s.1 s.2.1 s.2.2.1 s.2.2.2.2.1,
    B.lorenzGauge s.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.2)

theorem values_smooth : ContDiff ℝ ∞ (values B) :=
  (contDiff_pi.mpr (GaugeData.FirstJet.waveGauge_smooth B)).prodMk
    (GaugeData.FirstJet.lorenzGauge_smooth B)

theorem state_eq (hu : ContDiff ℝ ∞ u) :
    GaugeWave.state (B.C (metric u)) (B.Υ (metric u) (potential u)) =
      values B ∘ evaluation u := by
  funext q
  rw [Function.comp_apply,evaluation_eq hu]
  rfl

theorem errors_eq (hu : ContDiff ℝ ∞ u) (p : Slice) :
    errors B u p = values B (jet p (u p) (first u p)) := by
  rw [errors,state_eq B hu,Function.comp_apply,evaluation,from_to]

theorem errors_congr (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (h : u p = f p) (hd : fderiv ℝ u p = fderiv ℝ f p) :
    errors B u p = errors B f p := by
  rw [errors_eq B hu,errors_eq B hf,h,show first u p = first f p by
    funext i;rw [first,first,Transverse.D,Transverse.D,hd]]

theorem metric_unit (u : Slice → Value) (p : Slice) :
    (p,u p) ∈ domain ↔ IsUnit (metric u (toChart p)) := by
  rw [metric,from_to]
  rfl

theorem exterior_smooth {a : Coord → Coord} (h : ContDiff ℝ ∞ a) :
    matrixSmooth (exterior a) := by
  intro i j
  exact (pd_smooth (contDiff_pi.mp h j) i).sub (pd_smooth (contDiff_pi.mp h i) j)

theorem exterior_skew (a : Coord → Coord) (q : Coord) :
    (exterior a q)ᵀ = -exterior a q := by
  rw [exterior_eq,Matrix.transpose_sub,transpose_transpose,neg_sub]

theorem physical {ν : ℝ} (hu : ContDiff ℝ ∞ u) (hn : (p,u p) ∈ domain)
    (he : (formula B ν).op u p = 0)
    (h : p ∈ axes → Canonical (symbol (p,u p)) ∧ errors B u p = 0) :
    GaugeWave.ReducedField (metric u) (exterior (potential u)) ν
      (B.C (metric u)) (B.Υ (metric u) (potential u)) p := by
  have hv := (metric_unit u p).mp hn
  have hg : ContDiffAt ℝ ∞ (GaugeWave.state (B.C (metric u))
      (B.Υ (metric u) (potential u))) (toChart p) := by
    rw [state_eq B hu]
    exact (values_smooth B).contDiffAt.comp _ (evaluation_smooth hu hv)
  have ha := potential_smooth hu
  refine ⟨fun i j => (metric_smooth hu i j).contDiffAt,
    fun i j => (exterior_smooth ha i j).contDiffAt,hg.fst,hg.snd,hv,
    Eventually.of_forall (fun _ => metric_symm _),Eventually.of_forall (exterior_skew _),
    exterior_closed ha _,(system_iff B ν hu p hv).mpr he,?_⟩
  intro ha'
  obtain ⟨hx,hz⟩ := h ha'
  rw [← symbol_eq] at hx
  exact ⟨hx,congrArg Prod.fst hz,congrArg Prod.snd hz⟩

end Einstein

end Chart

end

end NullPenrose.Characteristic.Goursat
