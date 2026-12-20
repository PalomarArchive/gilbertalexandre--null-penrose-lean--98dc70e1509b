module

public import NullPenrose.Restart.ShortLegRadius

/-!
# The optical parameters and the full electromagnetic two-form

The radius itself is the affine coordinate. The input functions need
only be smooth in stereographic coordinates on the unit sphere.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open Filter Topology Set Metric
open scoped ContDiff

open RadialChart Matrix Function
open GaugeData.Leg
open NullPenrose.Characteristic.Goursat.Chart
open Stereo

variable {i j : Bool} {p : Coord}

open NullPenrose.Characteristic.Goursat
open Einstein
open Transverse (slab)
open Stereo.Global
open scoped Matrix.Norms.Operator

open NullPenrose.Curvature (jacMat pullMetric)


namespace LongLeg

/-- A scalar profile is smooth in the two stereographic coordinates.
No extension across the interior of the sphere is needed. -/
def OnSphere (f : Direction → ℝ) : Prop :=
  ∀ i, ContDiff ℝ ∞ (fun p => f (chart (pole i) p).2.2)

def OnSphere.angular {f : Direction → ℝ} (h : OnSphere f) : Angular where
  val i p := f (chart (pole i) p).2.2
  smooth := h
  fixed i p q h k := by simp [chart,h,k]
  overlap h := by rw [same_event h]

theorem OnSphere.of_ambient {f : Direction → ℝ}
    (hf : ∀ x, x ⬝ᵥ x = 1 → ContDiffAt ℝ ∞ f x) : OnSphere f :=
  (Angular.ofSphere f hf).smooth

def coefficient (ν : ℝ) (G M : Direction → ℝ) (r : ℝ) (x : Direction) :=
  1 - M x / r + G x ^ 2 / r ^ 2 + ν * r ^ 2

def transverseField (R : ℝ) (G : Direction → ℝ) (i : Bool) (p : Coord) (k : Index) :=
  (1 / p 0 - 1 / R) * pd k (fun z => G (chart (pole i) z).2.2) p / 2

/-- The angular forms are given as covariant two-tensors, before
raising one screen index. The field equality includes all six
independent components of the Maxwell two-form. -/
structure Readings (R ν : ℝ) (G M : Direction → ℝ) (i : Bool)
    (g : Coord → Mat) (a : Coord → Coord) (p : Coord) : Prop where
  metric : g p = metricTable 0 (p 0 ^ 2 * σ (p 2) (p 3) ^ 2)
  potential : a p = 0
  affine : pdM g p 1 0 0 = 0
  torsion : ∀ k ∈ screen 1 0, pdM g p 1 0 k = 0
  outgoing : ∀ k ∈ screen 1 0, ∀ l ∈ screen 1 0,
    pdM g p 0 k l / 2 = (1 / p 0) * g p k l
  incoming : ∀ k ∈ screen 1 0, ∀ l ∈ screen 1 0,
    pdM g p 1 k l / 2 =
      (-coefficient ν G M (p 0) (chart (pole i) p).2.2 / (2 * p 0)) * g p k l
  field : exterior a p = (radiation (G (chart (pole i) p).2.2 / p 0 ^ 2)
    (transverseField R G i p 2) (transverseField R G i p 3)).form

variable {rA R ν : ℝ} {G M : Direction → ℝ} {w : Slice → Value}

theorem Readings.observing {g : Coord → Mat} {a : Coord → Coord}
    (h : Readings R ν G M i g a p) (hp : p 0 = R) :
    exterior a p = electricTable (G (chart (pole i) p).2.2 / R ^ 2) := by
  rw [h.field]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [radiation,Companion.Data.Radiation.form,transverseField,hp,electricTable]

def datum (hA : 0 < rA) (R ν : ℝ) (hG : OnSphere G) (hM : OnSphere M) : Data :=
  ⟨rA,hA,R,ν,hG.angular,hM.angular⟩

namespace Radius

variable {hA : 0 < rA} {hG : OnSphere G} {hM : OnSphere M}

theorem readings (hv : 0 < p 0 - rA)
    (h : (datum hA R ν hG hM).E1 i (Einstein.metric w) (Einstein.potential w) (radial rA p)) :
    Readings R ν G M i (Einstein.metric (recenter rA w))
      (Einstein.potential (recenter rA w)) p := by
  let D := datum hA R ν hG hM
  let z := radial rA p
  have hz : z 0 = p 0 - rA := by simp [z,radial]
  have hr : D.r (z 0) = p 0 := by
    have hi : z 0 ∈ D.interval := by
      change -rA / 2 < z 0
      rw [hz]
      linarith
    rw [D.r_eq hi,hz]
    change rA + (p 0 - rA) = p 0
    ring

  have hg (F : Angular) : F i z = F i p :=
    F.fixed _ _ _ (by simp [z,radial]) (by simp [z,radial])
  have hx : D.A i z = coefficient ν G M (p 0) (chart (pole i) p).2.2 := by
    rw [Data.A,hr,hg,hg]
    rfl
  have he : D.P i z = G (chart (pole i) p).2.2 / p 0 ^ 2 := by
    rw [Data.P,hr,hg]
    rfl
  have hf (k : Index) : D.η i z k = transverseField R G i p k := by
    rw [Data.η,hr,pd_angle]
    rfl
  change D.E1 i _ _ z at h
  constructor <;>
    simp only [shifted_metric,shifted_potential,shifted_derivative,shifted_field,← show z = radial rA p from rfl]
  · rw [h.metric,hr]
    simp [z,radial]
  · exact h.potential
  · exact h.affine
  · exact h.torsion
  · intro k hk l hl
    rw [h.outgoing k hk l hl,hr]
  · intro k hk l hl
    rw [h.incoming k hk l hl,hr,hx]
  rw [h.field,he,hf,hf]

end Radius
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
