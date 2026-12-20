module

public import NullPenrose.Restart.ShortLegReturn

/-!
# Simultaneous reversal of both affine null parameters

The null reversal has a constant involutive Jacobian and commutes with
the angular changes of chart. This returns a developed neighborhood to
the original affine normalization.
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

namespace LongLeg.Reversal

variable {w : Bool → Slice → Value} {a W H : ℝ} {q : Slice} {k l : Index}

/-- Reverse both null parameters at a fixed upper level. -/
def mirror (a : ℝ) (p : Coord) : Coord := ![a - p 0,-p 1,p 2,p 3]

def time (a : ℝ) (q : Slice) : Slice := (-q.1,a - q.2.1,q.2.2)

def sign : Coord := ![-1,-1,1,1]

def J : Mat := Matrix.diagonal sign

theorem sign_sq (k : Index) : sign k * sign k = 1 := by
  fin_cases k <;> norm_num [sign]

theorem sign_screen (hk : k ∈ screen 1 0) : sign k = 1 := by
  obtain ⟨h₁,h₀⟩ := mem_screen.mp hk
  fin_cases k
  · contradiction
  · contradiction
  · rfl
  · rfl

theorem mirror_time (a : ℝ) (q : Slice) :
    mirror a (toChart q) = toChart (time a q) := by
  ext i
  fin_cases i <;> rfl

theorem time_mirror (a : ℝ) (p : Coord) :
    fromChart (mirror a p) = time a (fromChart p) := by
  rw [← from_to (time a (fromChart p)),← mirror_time,to_from]

theorem smooth_mirror (a : ℝ) : ContDiff ℝ ∞ (mirror a) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [mirror] <;> fun_prop

theorem smooth_time (a : ℝ) : ContDiff ℝ ∞ (time a) := by
  unfold time
  fun_prop

theorem mirror_twice (a : ℝ) (p : Coord) : mirror a (mirror a p) = p := by
  ext k
  fin_cases k <;> simp [mirror]

theorem time_twice (a : ℝ) (q : Slice) : time a (time a q) = q := by
  simp [time]

theorem J_sq : J * J = 1 := by
  ext k l
  by_cases h : k = l <;> simp [J,Matrix.one_apply,h,sign_sq]

theorem unit : IsUnit J := ⟨⟨J,J,J_sq,J_sq⟩,rfl⟩

theorem jac (a : ℝ) (p : Coord) : jacMat (mirror a) p = J := by
  ext k l
  rw [jacMat,Matrix.of_apply,← Gauge.pd_identify ((contDiff_pi.mp (smooth_mirror a) k).differentiable (by simp) p)]
  change pd l (fun z => mirror a z k) p = J k l
  fin_cases k <;> fin_cases l <;> simp [pd,mirror,J,sign]

theorem pull (G : Mat) (k l : Index) :
    Rechart.pull J G k l = sign k * sign l * G k l := by
  rw [Rechart.pull]
  simp [J]
  ring

theorem pull_twice (G : Mat) : Rechart.pull J (Rechart.pull J G) = G := by
  rw [Rechart.pull,Rechart.pull,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← transpose_mul,J_sq,transpose_one,one_mul,Matrix.mul_assoc,J_sq,mul_one]

theorem time_commute (a : ℝ) (i j : Bool) (q : Slice) :
    time a (Stereo.cover.change i j q) = Stereo.cover.change i j (time a q) := rfl

theorem commute (a : ℝ) (i j : Bool) (p : Coord) :
    mirror a (Φ i j p) = Φ i j (mirror a p) := by
  rw [Φ,Φ,mirror_time,time_mirror,time_commute]

theorem domain (h : p ∈ Stereo.Global.domain i j) (a : ℝ) :
    mirror a p ∈ Stereo.Global.domain i j := by
  rw [Stereo.Global.domain,mem_ofPred_eq,time_mirror]
  exact h

theorem jac_change (h : p ∈ Stereo.Global.domain i j) (a : ℝ) :
    jacMat (Φ i j) (mirror a p) = jacMat (Φ i j) p := by
  have hm : mirror a p = retime (a - p 0) (-p 1) p := by
    ext k
    fin_cases k <;> rfl
  rw [hm,jac_retime h]

theorem jac_commute (h : p ∈ Stereo.Global.domain i j) :
    J * jacMat (Φ i j) p = jacMat (Φ i j) p * J := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [J,sign,radial_axes.jac_row,radial_axes.flip.jac_row,
      column radial_axes h,column radial_axes.flip h]

theorem pull_apply (a : ℝ) (g : Coord → Mat) (p : Coord) :
    pullMetric (mirror a) g p = Rechart.pull J (g (mirror a p)) := by
  rw [pullMetric,jac]
  rfl

theorem one_apply (a : ℝ) (A : Coord → Coord) (p : Coord) :
    Rechart.pullOne (mirror a) A p = Jᵀ *ᵥ A (mirror a p) := by
  rw [Rechart.pullOne,jac]

end LongLeg.Reversal

end NullPenrose.ShearedFit.RN.Pulse.Development
