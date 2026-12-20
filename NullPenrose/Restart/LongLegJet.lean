module

public import NullPenrose.Restart.LongLegData
public import NullPenrose.Restart.CompanionSeed

/-!
# Actual metric and electromagnetic jets on the radial null hypersurface
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData.Leg

open NullPenrose.Characteristic.Goursat.Chart
open Stereo

namespace LongLeg

lemma tangent {i : Index} {p : Coord} (hi : i ≠ 1) (hp : p 1 = 0)
    {f g : Coord → ℝ} (he : ∀ z, z 1 = 0 → f z = g z) :
    pd i f p = pd i g p := by
  unfold pd
  congr 1
  funext t
  exact he _ (by rw [update_of_ne hi.symm,hp])

lemma normal_derivative {p : Coord} (hp : p 1 = 0) {f : Coord → ℝ}
    (hf : ContDiff ℝ ∞ f) (a : Index) :
    pd a (fun z => z 1 * f z) p = if a=1 then f p else 0 := by
  rw [Fields.pd_product (by fun_prop) hf,Component.pd_coordinate,hp]
  simp [Component.unit,eq_comm]

namespace Data

variable (D : Data) (i : Bool) {p : Coord}

def screenJet (p : Coord) : Screen where
  s := D.height i p
  d k := pd k (D.height i) p
  H := Matrix.of fun k l => pd k (pd l (D.height i)) p

theorem hess (p : Coord) : (D.screenJet i p).H.IsSymm := by
  ext k l
  exact Component.pd_mixed (D.height_smooth i) l k p

theorem jet (p : Coord) : metricJet (D.metric i) p = (D.screenJet i p).model.jet := by
  simp only [metricJet,Companion.Data.jet,MetricJet.mk.injEq]
  refine ⟨rfl,?_,?_⟩
  · funext a
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [pdM,metric,metricTable,screenJet,Screen.model,Companion.block,Companion.deriv_const]
  funext a b
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [pdM,metric,metricTable,screenJet,Screen.model,Companion.block,Companion.deriv_const]

theorem first (p : Coord) (k : Index) : pdM (D.metric i) p k =
    Companion.block (pd k (D.height i) p) 0 0 := by
  have h := congrFun (congrArg MetricJet.first (D.jet i p)) k
  simpa only [metricJet,Companion.Data.jet,Screen.model,screenJet,ite_self] using h

theorem height_eq (hp : p 1 = 0) :
    D.height i p = D.r (p 0)^2 * σ (p 2) (p 3)^2 := by
  rw [height,hp,zero_mul,add_zero]

theorem height_pos (hp : p 1 = 0) : 0 < D.height i p := by
  rw [D.height_eq i hp]
  exact mul_pos (sq_pos_of_pos (D.r_pos _)) (sq_pos_of_pos (scale_pos _ _))

theorem block (hp : p 1 = 0) : NullBlock 1 0 (D.metric i p) :=
  (D.screenJet i p).frame (D.height_pos i hp).ne'

theorem mixed (p : Coord) (r : Index) : pdM (D.metric i) p 1 0 r = 0 := by
  rw [D.first]
  fin_cases r <;> rfl

theorem expansion_eq (hp : p 1 = 0) (k : Index) :
    GaugeData.Leg.expansion 1 0 (D.metric i p) (pdM (D.metric i) p) k =
      pd k (D.height i) p / D.height i p := by
  have h : pdM (D.metric i) p = (D.screenJet i p).model.jet.first :=
    congrArg MetricJet.first (D.jet i p)
  rw [h]
  exact (D.screenJet i p).rate (D.height_pos i hp).ne' k

theorem potential_zero (hp : p 1 = 0) : D.potential i p = 0 := by
  rw [potential,hp,zero_smul]

theorem derivative (hp : p 1 = 0) (k l : Index) :
    pdA (D.potential i) p k l = if k=1 then D.normal i p l else 0 :=
  normal_derivative hp (contDiff_pi.mp (D.normal_smooth i) l) k

theorem electric_eq (hp : p 1 = 0) :
    electric 1 0 (pdA (D.potential i) p) = D.P i p := by
  simp [electric,D.derivative i hp,normal]

theorem field (hp : p 1 = 0) :
    exterior (D.potential i) p = (radiation (D.P i p) (D.η i p 2) (D.η i p 3)).form := by
  rw [exterior_eq]
  ext k l
  simp only [Matrix.sub_apply,Matrix.transpose_apply,D.derivative i hp]
  fin_cases k <;> fin_cases l <;>
    simp [radiation,normal,Companion.Data.Radiation.form]

theorem constraints_of_laws (hp : p 1 = 0)
    (h : (D.screenJet i p).Laws D.ν (D.P i p) (pd 0 (D.P i) p)) :
    Constraints 1 0 (D.metric i) (D.potential i) D.ν p := by
  refine (D.screenJet i p).constraints (D.height_pos i hp).ne' (D.hess i p)
    (D.metric_smooth i) (D.jet i p) (D.field i hp) ?_ ?_ ?_ ?_ h
  · simp [pdM,exterior,Companion.deriv_const]
  · rw [Companion.pd_skew,tangent (g := D.P i) (by decide) hp (fun z hz => ?_)]
    rw [D.field i hz]
    simp [radiation,Companion.Data.Radiation.form]
  · rw [Companion.pd_skew,tangent (g := fun _ => 0) (by decide) hp (fun z hz => ?_),
      Companion.deriv_const,neg_zero]
    rw [D.field i hz]
    rfl
  rw [Companion.pd_skew,tangent (g := fun _ => 0) (by decide) hp (fun z hz => ?_),
    Companion.deriv_const,neg_zero]
  rw [D.field i hz]
  rfl

end Data
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
