module

public import NullPenrose.Restart.ShortLegReflected
public import NullPenrose.Characteristic.QuasilinearUpperPhysicalData

/-!
# First and mixed derivatives on the reversed face

The adapted chart agrees with the affine reversal through first order
on the entire face. Differentiating this identity tangentially and
commuting derivatives kills every mixed Hessian term needed for the
null second forms.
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

open Leg (Parameters)

variable {χ : Coord → Coord} {z : Parameters}

theorem represents (w : Bool → Slice → Value) (a : ℝ) (i : Bool) (z : Parameters) :
    Crossing.Upper.Represents (mirror a ∘ toChart) .u (Data.reversed w a i) z := by
  refine ⟨((smooth_mirror a).comp toChart.contDiff).contDiffAt,
    Eventually.of_forall fun y => ?_,?_⟩
  · rw [Data.reversed_point]
    change mirror a (toChart (0,y)) = _
    rw [mirror_time]
    simp [time]
  rw [fderiv_comp _ ((smooth_mirror a).differentiable (by simp) _)
    toChart.differentiableAt,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv,
    to_axis,Data.reversed_normal]
  ext k
  change fderiv ℝ (mirror a) _ (Pi.single 1 1) k = _
  rw [← NullPenrose.Curvature.jacMat_apply_eq
    ((smooth_mirror a).differentiable (by simp) _),jac]
  fin_cases k <;> simp [J,sign]

theorem change_to (χ : Coord → Coord) :
    Crossing.Upper.change (χ ∘ toChart) = χ := by
  funext p
  rw [Crossing.Upper.change,Function.comp_apply,Function.comp_apply,to_from]

theorem same_frame (h : Crossing.Upper.Represents (χ ∘ toChart) .u (Data.reversed w a i) z) :
    χ (toChart (0,z)) = mirror a (toChart (0,z)) ∧ jacMat χ (toChart (0,z)) = J := by
  have h' := represents w a i z
  have hv := h.eval.trans h'.eval.symm
  rw [change_to,change_to] at hv
  refine ⟨hv,?_⟩
  rw [← jac a (toChart (0,z))]
  suffices he : Crossing.Upper.matrix (χ ∘ toChart) .u z = Crossing.Upper.matrix (mirror a ∘ toChart) .u z by
    rw [Crossing.Upper.matrix,Crossing.Upper.matrix,change_to,change_to] at he
    exact he
  ext k l
  have hc : Crossing.Upper.matrix (χ ∘ toChart) .u z *ᵥ Pi.single l 1 =
      Crossing.Upper.matrix (mirror a ∘ toChart) .u z *ᵥ Pi.single l 1 := by
    fin_cases l
    · exact h.generator.trans h'.generator.symm
    · exact h.transverse.trans h'.transverse.symm
    · exact (h.angular 0).trans (h'.angular 0).symm
    · exact (h.angular 1).trans (h'.angular 1).symm
  rw [mulVec_single_one,mulVec_single_one] at hc
  exact congrFun hc k

variable {B : Coord → Mat} {G : MetricFamily} {A : PotentialFamily}
    {X : Bool → Coord → Coord} {ν b : ℝ} {O I : Set ℝ} {D : Set Plane}

variable (h : Normalized w (Data.reversed w a) ν b O I D G A X)

include h in
theorem frame (hp : p ∈ LegStrip 1 0 O D) (i : Bool) :
    X i p = mirror a p ∧ jacMat (X i) p = J := by
  have he := same_frame (h.represents i (fromChart p).2 hp.2.1 hp.2.2)
  have hu : (fromChart p).1 = 0 := hp.1
  rwa [← hu,Prod.mk.eta,to_from] at he

include h in
theorem derivatives (hp : p ∈ LegStrip 1 0 O D) (i : Bool) :
    ∀ᶠ z in 𝓝 p, z 1 = 0 → jacMat (X i) z = J := by
  filter_upwards [(h.long.opened.preimage
    (continuous_apply (0:Index))).eventually_mem hp.2.1,
    (h.long.window.preimage fromChart.continuous.snd.snd).eventually_mem hp.2.2]
    with y ht hx hy
  exact (frame h ⟨hy,ht,hx⟩ i).2

theorem mixed {χ : Coord → Coord} (hχ : ContDiffAt ℝ ∞ χ p) (hp : p 1 = 0)
    (he : ∀ᶠ z in 𝓝 p, z 1 = 0 → jacMat χ z = J) (r m : Index) (hk : k ≠ 1) :
    NullPenrose.Curvature.hessMat χ r p m k = 0 := by
  have hd := NullPenrose.Curvature.contDiffAt_jacMat (m := 1) hχ (by simp) m r
  rw [NullPenrose.Curvature.hessMat_symm (hχ.of_le (by simp)),
    NullPenrose.Curvature.hessMat,NullPenrose.Curvature.dMat,Matrix.of_apply,
    ← Gauge.pd_identify (hd.differentiableAt (by norm_num))]
  have ht := (hasDerivAt_update p k (p k)).continuousAt.tendsto
  rw [update_eq_self] at ht
  have hc : (fun t => jacMat χ (update p k t) m r) =ᶠ[𝓝 (p k)] fun _ => J m r :=
    (ht.eventually he).mono fun _ hh =>
      congrFun (congrFun (hh (by rw [update_of_ne hk.symm,hp])) _) _
  exact hc.deriv_eq.trans (deriv_const _ _)

end LongLeg.Reversal

end NullPenrose.ShearedFit.RN.Pulse.Development
