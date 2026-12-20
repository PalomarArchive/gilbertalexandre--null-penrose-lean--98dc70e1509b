module

public import NullPenrose.Restart.CornerOpticalAtlas

/-!
# The stereographic action on the entire intersection of the two punctured charts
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

namespace Stereo

open Einstein

variable {u v : Index} {i j : Bool} {q : Slice}
    {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily} {A T : PotentialFamily}
    {Z : Set Slice} {ν U V V' : ℝ}

namespace Global

open NullPenrose.Curvature
open scoped Matrix.Norms.Operator

variable {k : Bool} {p : Spacetime} {x : Plane}
    {f g : Slice → Value} {w : Bool → Slice → Value}

/-- Full overlap of the stereographic coordinates, with no bound on |x|. -/
def overlap (i j : Bool) := {x : Plane | point i x ∈ away j}

def domain (i j : Bool) :=
  {p : Spacetime | (fromChart p).2.2 ∈ overlap i j}

theorem overlap_open (i j : Bool) : IsOpen (overlap i j) :=
  (away_open j).preimage (point_cont i)

theorem domain_open (i j : Bool) : IsOpen (domain i j) :=
  (overlap_open i j).preimage fromChart.continuous.snd.snd

theorem self (i : Bool) (x : Plane) : x ∈ overlap i i := point_away i x

theorem sub : cover.overlap i j ⊆ overlap i j := fun _ hx => hx.2.1

theorem domain_mk (i j : Bool) (q : Slice) :
    toChart q ∈ domain i j ↔ q.2.2 ∈ overlap i j := by
  simp [domain,from_to]

theorem same (h : q.2.2 ∈ overlap i j) :
    point j (cover.change i j q).2.2 = point i q.2.2 :=
  point_angular _ h

theorem compose (h : q.2.2 ∈ overlap i j) (k : Bool) :
    cover.change j k (cover.change i j q) = cover.change i k q := by
  change (q.1,q.2.1,angular k (point j (cover.change i j q).2.2)) =
    (q.1,q.2.1,angular k (point i q.2.2))
  rw [same h]

theorem change_self (i : Bool) (q : Slice) : cover.change i i q = q := by
  change (q.1,q.2.1,angular i (point i q.2.2)) = q
  rw [angular_point]

theorem maps (h : q.2.2 ∈ overlap i j) (k : Bool) :
    (cover.change i j q).2.2 ∈ overlap j k ↔ q.2.2 ∈ overlap i k := by
  simp only [overlap,mem_ofPred,same h]

theorem smooth (h : p ∈ domain i j) : ContDiffAt ℝ ∞ (Φ i j) p := by
  have hw : RadialChart.chart (pole i) p ∈ RadialChart.patch (pole j) := h
  rw [show Φ i j = RadialChart.coords (pole j) ∘ RadialChart.chart (pole i)
    from funext (transition i j)]
  exact ((RadialChart.coords_smooth (pole j)).contDiffAt
    ((RadialChart.patch_open (pole j)).mem_nhds hw)).comp p
    (RadialChart.chart_smooth (pole i)).contDiffAt

theorem smooth_change (h : q.2.2 ∈ overlap i j) : ContDiffAt ℝ ∞ (cover.change i j) q := by
  have hΦ := smooth ((domain_mk i j q).mpr h)
  have he : cover.change i j = fromChart ∘ Φ i j ∘ toChart := by
    funext z
    rw [Function.comp_apply,Function.comp_apply,change_mk,from_to]
  rw [he]
  exact fromChart.contDiff.contDiffAt.comp _ (hΦ.comp _ toChart.contDiff.contDiffAt)

theorem jacobian (h : p ∈ domain i j) (v : Spacetime) :
    jacMat (Φ i j) p *ᵥ v = fderiv ℝ (Φ i j) p v := by
  have he : v = ∑ a : Slot, v a • (Pi.single a 1 : Spacetime) := by
    ext b
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [he,map_sum]
  ext a
  simp only [mulVec,dotProduct,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => by
    rw [jacMat_apply_eq ((smooth h).differentiableAt (by simp)),mul_comm]

theorem self_Φ (i : Bool) : Φ i i = id := by
  funext p
  rw [Φ,change_self,to_from,id_eq]

theorem self_jac (i : Bool) (q : Slice) : jacMat (Φ i i) (toChart q) = 1 := by
  apply Matrix.mulVec_injective
  funext v
  rw [jacobian ((domain_mk i i q).mpr (self _ _)),self_Φ,fderiv_id,one_mulVec]
  rfl

theorem jac_compose (hj : q.2.2 ∈ overlap i j) (hk : q.2.2 ∈ overlap i k) :
    jacMat (Φ j k) (toChart (cover.change i j q)) * jacMat (Φ i j) (toChart q) =
      jacMat (Φ i k) (toChart q) := by
  have hj' := (domain_mk i j q).mpr hj
  have hk' := (domain_mk i k q).mpr hk
  have ht := (domain_mk j k _).mpr ((maps hj k).mpr hk)
  have he : Φ j k ∘ Φ i j =ᶠ[𝓝 (toChart q)] Φ i k := by
    filter_upwards [(domain_open i j).eventually_mem hj'] with p hp
    rw [Function.comp_apply,Φ,Φ,Φ,from_to,compose hp]
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rw [change_mk];exact (smooth ht).differentiableAt (by simp))
    ((smooth hj').differentiableAt (by simp)),change_mk] at hd
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec,jacobian ht,jacobian hj',jacobian hk',
    ← ContinuousLinearMap.comp_apply,hd]

theorem jac_unit (h : q.2.2 ∈ overlap i j) : IsUnit (jacMat (Φ i j) (toChart q)) := by
  have hd := congrArg Matrix.det (jac_compose h (self i q.2.2))
  rw [Matrix.det_mul,self_jac,Matrix.det_one] at hd
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hd))

theorem action_compose (hj : q.2.2 ∈ overlap i j) (hk : q.2.2 ∈ overlap i k)
    (y : Value) :
    action i j q (action j k (cover.change i j q) y) = action i k q y := by
  rw [action,action,action,packed_mul,jac_compose hj hk]

theorem transfer_self (i : Bool) (f : Slice → Value) (q : Slice) :
    transfer (cover.change i i) (action i i) f q = f q := by
  rw [transfer,change_self,action,self_jac,packed_one]

theorem transfer_compose (hj : q.2.2 ∈ overlap i j) (hk : q.2.2 ∈ overlap i k)
    (f : Slice → Value) :
    transfer (cover.change i j) (action i j)
      (transfer (cover.change j k) (action j k) f) q =
      transfer (cover.change i k) (action i k) f q := by
  rw [transfer,transfer,transfer,compose hj,action_compose hj hk]

variable {u : Slice → Value}

lemma transferred_smooth (hq : q.2.2 ∈ overlap i j)
    (hu : ContDiffAt ℝ ∞ u (cover.change i j q)) :
    ContDiffAt ℝ ∞ (transfer (cover.change i j) (action i j) u) q := by
  have hΦ := smooth ((domain_mk i j q).mpr hq)
  let J := fun r => jacMat (Φ i j) (toChart r)
  have hd (a b : Index) : ContDiffAt ℝ ∞ (fun r => J r a b) q :=
    (contDiffAt_jacMat (m := ∞) hΦ (by simp) a b).comp q toChart.contDiff.contDiffAt
  have hw := hu.comp q (smooth_change hq)
  refine ContDiffAt.prodMk ?_ ?_
  · refine contDiffAt_pi.mpr fun s => ?_
    induction s using Sym2.ind with
    | _ a b =>
      change ContDiffAt ℝ ∞
        (fun z => metricL (packed (J z) (u (cover.change i j z))) a b) q
      simp only [metric_packed,Rechart.pull_apply]
      exact ContDiffAt.sum fun c _ => ContDiffAt.sum fun d _ =>
        ((hd c a).mul (hd d b)).mul ((entry c d).contDiff.contDiffAt.comp q hw)
  · refine contDiffAt_pi.mpr fun b => ?_
    change ContDiffAt ℝ ∞ (fun z => ∑ a, J z a b * potentialL (u (cover.change i j z)) a) q
    exact ContDiffAt.sum fun a _ =>
      (hd a b).mul ((oneForm a).contDiff.contDiffAt.comp q hw)

lemma transferred_unit (hq : q.2.2 ∈ overlap i j)
    (hu : IsUnit (metric u (toChart (cover.change i j q)))) :
    IsUnit (metric (transfer (cover.change i j) (action i j) u) (toChart q)) := by
  have h := jac_unit hq
  rw [metric_transfer,pullMetric,change_mk]
  have ht : IsUnit (jacMat (Φ i j) (toChart q))ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose]
    rwa [← Matrix.isUnit_iff_isUnit_det]
  exact (ht.mul hu).mul h


theorem jac_chain (h : p ∈ domain i j) (hk : p ∈ domain i k) :
    jacMat (Φ j k) (Φ i j p) * jacMat (Φ i j) p = jacMat (Φ i k) p := by
  have he := jac_compose (q := fromChart p) (i := i) (j := j) (k := k) h hk
  rw [← change_mk,to_from] at he
  exact he

end Global

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
