module

public import NullPenrose.Restart.CornerComponents

/-!
# The five homogeneous gauge equations as one wave system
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

namespace GaugeWave

open Subsidiary (Jet)
open NullPenrose.Curvature (pd)

abbrev State := Coord × ℝ

def tensor (g : Coord → Mat) (p : Slice) : Symbol :=
  fun i j => Gauge.inv g (toChart p) i j

def state (C : Coord → Coord) (Υ : Coord → ℝ) (q : Coord) : State := (C q,Υ q)

def errors (x : Jet State) : Gauge.Errors :=
  (x.1.1,fun i => (x.2 i).1,fun i => (x.2 i).2)

def lower (g H : Coord → Mat) (p : Slice) : Jet State →L[ℝ] State :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (Gauge.coupling g H (toChart p) (errors x),
        ∑ j, Gauge.drift g (toChart p) j * (x.2 j).2)
      map_add' := by
        intro x y
        have h : errors (x+y) = errors x + errors y := rfl
        refine Prod.ext ?_ ?_
        · exact (congrArg (Gauge.coupling g H (toChart p)) h).trans (map_add _ _ _)
        simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        have h : errors (c • x) = c • errors x := rfl
        refine Prod.ext ?_ ?_
        · exact (congrArg (Gauge.coupling g H (toChart p)) h).trans (map_smul _ _ _)
        simp [Finset.mul_sum,mul_left_comm c] }

def covector (j : Index) : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ Coord ℝ)

def scalar : State →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ Coord ℝ

variable {g H : Coord → Mat} {C : Coord → Coord} {Υ : Coord → ℝ} {ν : ℝ} {p : Slice}

theorem smooth_tensor (hi : Gauge.SmoothAt (Gauge.inv g) (toChart p)) :
    ContDiffAt ℝ ∞ (tensor g) p :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (hi i j).comp p toChart.contDiff.contDiffAt

theorem symmetric_tensor (hs : (g (toChart p))ᵀ = g (toChart p)) :
    ∀ i j, tensor g p i j = tensor g p j i := by
  have ha : ((g (toChart p))⁻¹)ᵀ = (g (toChart p))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,hs]
  exact fun i j => congrFun (congrFun ha j) i

theorem continuous_lower (hg : Gauge.SmoothAt g (toChart p))
    (hi : Gauge.SmoothAt (Gauge.inv g) (toChart p))
    (hh : Gauge.SmoothAt H (toChart p)) : ContinuousAt (lower g H) p := by
  refine continuousAt_clm_apply.mpr fun x => ?_
  have ha : ContDiffAt ℝ ∞ (fun q => (toChart q,errors x)) p :=
    toChart.contDiff.contDiffAt.prodMk contDiffAt_const
  have h : ContinuousAt (fun q => Gauge.coupling g H (toChart q) (errors x)) p :=
    ((Gauge.coupling_smooth hg hi (errors x) hh).comp (g := fun q : Coord × Gauge.Errors =>
      Gauge.coupling g H q.1 q.2) p ha).continuousAt
  refine h.prodMk ?_
  change ContinuousAt (fun q => ∑ j, Gauge.drift g (toChart q) j * (x.2 j).2) p
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞)
  exact ContDiffAt.sum fun j _ =>
    ((Gauge.drift_smooth hg hi j).comp p toChart.contDiff.contDiffAt).mul contDiffAt_const

theorem errors_eq (hu : ContDiffAt ℝ ∞ (state C Υ) (toChart p)) :
    errors ((state C Υ ∘ toChart) p,first (state C Υ ∘ toChart) p) =
      (C (toChart p),Gauge.grad C (toChart p),fun j => pd j Υ (toChart p)) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i j
    exact coord_component hu (covector j) i
  funext i
  exact coord_component hu scalar i

theorem component_equation (g : Coord → Mat)
    (hu : ContDiffAt ℝ ∞ (state C Υ) (toChart p)) (e : State →L[ℝ] ℝ) :
    e (contract (tensor g p) (second (state C Υ ∘ toChart) p)) =
      Gauge.wave g (e ∘ state C Υ) (toChart p) :=
  coord_wave hu e g

theorem equation (h : Gauge.Regular g (toChart p))
    (hc : ContDiffAt ℝ ∞ C (toChart p)) (hf : Gauge.Ctwo H (toChart p))
    (hH : ∀ᶠ z in 𝓝 (toChart p), (H z)ᵀ = -H z) (hclosed : ClosedAt H (toChart p))
    (hΥ : ContDiffAt ℝ ∞ Υ (toChart p))
    (he : ∀ᶠ z in 𝓝 (toChart p), ReducedAt g H ν C Υ z) :
    contract (tensor g p) (second (state C Υ ∘ toChart) p) =
      lower g H p ((state C Υ ∘ toChart) p,first (state C Υ ∘ toChart) p) := by
  have hc' : Gauge.Two C (toChart p) := fun j =>
    (contDiffAt_pi.mp hc j).of_le (by simp)
  obtain ⟨h₁,h₂⟩ := Gauge.gauge_system h hc' hf hH hclosed (hΥ.of_le (by simp)) he
  have hu : ContDiffAt ℝ ∞ (state C Υ) (toChart p) := hc.prodMk hΥ
  apply Prod.ext
  · funext j
    change covector j (contract (tensor g p) (second (state C Υ ∘ toChart) p)) =
      Gauge.coupling g H (toChart p)
        (errors ((state C Υ ∘ toChart) p,first (state C Υ ∘ toChart) p)) j
    rw [component_equation g hu, errors_eq hu]
    exact h₂ j
  change scalar (contract (tensor g p) (second (state C Υ ∘ toChart) p)) = ∑ j, Gauge.drift g (toChart p) j *
    scalar (first (state C Υ ∘ toChart) p j)
  simp only [component_equation g hu,coord_component hu scalar]
  exact h₁

/-- All assumptions are local, including regularity in the chart. -/
structure ReducedField (g H : Coord → Mat) (ν : ℝ) (C : Coord → Coord)
    (Υ : Coord → ℝ) (p : Slice) : Prop where
  metric : Gauge.SmoothAt g (toChart p)
  form : Gauge.SmoothAt H (toChart p)
  covector : ContDiffAt ℝ ∞ C (toChart p)
  scalar : ContDiffAt ℝ ∞ Υ (toChart p)
  nonsingular : IsUnit (g (toChart p))
  symmetric : ∀ᶠ z in 𝓝 (toChart p), (g z)ᵀ = g z
  skew : ∀ᶠ z in 𝓝 (toChart p), (H z)ᵀ = -H z
  closed : ClosedAt H (toChart p)
  reduced : ReducedAt g H ν C Υ (toChart p)
  axes : p ∈ Chart.axes → Canonical (tensor g p) ∧ C (toChart p) = 0 ∧ Υ (toChart p) = 0

theorem ReducedField.regular (h : ReducedField g H ν C Υ p) :
    Gauge.Regular g (toChart p) := Gauge.regular_at h.metric h.symmetric h.nonsingular

theorem patches {S : Set Slice} (hc : closure (interior S) = S)
    (h : ∀ p ∈ S, ReducedField g H ν C Υ p) :
    ∀ p ∈ S, Subsidiary.Patch (tensor g) (lower g H) (state C Υ ∘ toChart) p := by
  apply Subsidiary.closed_system hc
  · intro p hp
    have hh := h p hp
    have hi := Gauge.inv_smooth hh.metric hh.nonsingular
    refine ⟨?_,smooth_tensor hi,symmetric_tensor hh.symmetric.self_of_nhds,
      continuous_lower hh.metric hi hh.form,?_⟩
    · have hu : ContDiffAt ℝ ∞ (state C Υ) (toChart p) := hh.covector.prodMk hh.scalar
      exact hu.comp p toChart.contDiff.contDiffAt
    intro hx
    obtain ⟨ha,hb,hd⟩ := hh.axes hx
    exact ⟨ha,Prod.ext hb hd⟩
  intro p hp
  have hh := h p (interior_subset hp)
  apply equation (ν := ν) hh.regular hh.covector
    (fun i j => (hh.form i j).of_le (by simp)) hh.skew hh.closed hh.scalar
  have hm : ∀ᶠ z in 𝓝 (toChart p), fromChart z ∈ S :=
    fromChart.continuous.continuousAt (show S ∈ 𝓝 (fromChart (toChart p)) by
      rw [from_to];exact mem_interior_iff_mem_nhds.mp hp)
  filter_upwards [hm] with z hz
  simpa only [to_from] using (h _ hz).reduced

end GaugeWave

end Chart

end

end NullPenrose.Characteristic.Goursat
