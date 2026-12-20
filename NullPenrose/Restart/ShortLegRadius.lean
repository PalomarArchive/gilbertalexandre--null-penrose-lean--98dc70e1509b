module

public import NullPenrose.Restart.ShortLegNeighborhood

/-!
# Returning to the area radius

Two affine reversals implement a translation. The reparameterized
solution has the same fields and the same first derivatives at the
translated point.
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
open Crossing.Upper
open scoped Matrix.Norms.Operator

open NullPenrose.Curvature (jacMat pullMetric)

namespace LongLeg.Radius

open Reversal

variable {w : Bool → Slice → Value} {a W H : ℝ} {q : Slice} {k l : Index}


def radial (a : ℝ) (p : Coord) : Coord := p - Pi.single 0 a

def shift (a : ℝ) (q : Slice) : Slice := (q.1,q.2.1 - a,q.2.2)

def recenter (a : ℝ) (w : Slice → Value) : Slice → Value := w ∘ shift a

theorem radial_time (a : ℝ) (p : Coord) : fromChart (radial a p) = shift a (fromChart p) := by
  ext k <;> try fin_cases k
  all_goals simp [radial,shift,fromChart]

theorem times (a : ℝ) (q : Slice) : time 0 (time a q) = shift a q := by
  simp [time,shift]

theorem recenter_eq (a : ℝ) (u : Slice → Value) :
    recenter a u = reflect a (reflect 0 u) := by
  funext q
  rw [recenter,Function.comp_apply,reflect,reflect,packed_mul,J_sq,packed_one,times]

theorem natural (hw : Coherent w) (a : ℝ) : Coherent (fun i => recenter a (w i)) := by
  simp only [recenter_eq]
  exact coherent (coherent hw 0) a

theorem solution {u : Slice → Value} {ν : ℝ}
    (h : ContDiffAt ℝ ∞ u (shift a q) ∧ Stereo.Global.Physical ν u (shift a q)) :
    ContDiffAt ℝ ∞ (recenter a u) q ∧ Stereo.Global.Physical ν (recenter a u) q := by
  rw [← times] at h
  rw [recenter_eq]
  exact ⟨smooth_at (smooth_at h.1),physical (smooth_at h.1) (physical h.1 h.2)⟩

theorem update_radial (a : ℝ) (p : Coord) (k : Index) (t : ℝ) :
    radial a (update p k t) = update (radial a p) k (t - (Pi.single 0 a : Coord) k) := by
  ext l
  by_cases h : l = k <;> simp [radial,h]

theorem pd_shift (f : Coord → ℝ) (k : Index) (p : Coord) :
    pd k (f ∘ radial a) p = pd k f (radial a p) := by
  simp only [pd,Function.comp_apply,update_radial]
  exact deriv_comp_sub_const (fun t => f (update (radial a p) k t))
    ((Pi.single 0 a : Coord) k) (p k)

theorem pd_angle (f : Angular) (i : Bool) (k : Index) (p : Coord) :
    pd k (f i) (radial a p) = pd k (f i) p := by
  rw [← pd_shift,show (f i) ∘ radial a = f i by
    funext z; exact f.fixed _ _ _ (by simp [radial]) (by simp [radial])]

variable (u : Slice → Value) (a : ℝ) (p : Coord)

theorem shifted_metric :
    Einstein.metric (recenter a u) p = Einstein.metric u (radial a p) := by
  simp only [Einstein.metric,recenter,Function.comp_apply,radial_time]

theorem shifted_potential :
    Einstein.potential (recenter a u) p = Einstein.potential u (radial a p) := by
  simp only [Einstein.potential,recenter,Function.comp_apply,radial_time]

theorem shifted_derivative :
    pdM (Einstein.metric (recenter a u)) p = pdM (Einstein.metric u) (radial a p) := by
  funext i
  ext j k
  simp only [pdM,Matrix.of_apply,shifted_metric]
  exact pd_shift (fun z => Einstein.metric u z j k) i p

theorem shifted_field :
    exterior (Einstein.potential (recenter a u)) p = exterior (Einstein.potential u) (radial a p) := by
  have hm : pdA (Einstein.potential (recenter a u)) p = pdA (Einstein.potential u) (radial a p) := by
    ext i j
    simp only [pdA,Matrix.of_apply,shifted_potential]
    exact pd_shift (fun z => Einstein.potential u z j) i p
  rw [exterior_eq,hm,← exterior_eq]

end LongLeg.Radius
end NullPenrose.ShearedFit.RN.Pulse.Development
