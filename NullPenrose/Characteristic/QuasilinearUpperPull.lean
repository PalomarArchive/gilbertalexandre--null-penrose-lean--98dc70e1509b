module

public import NullPenrose.Characteristic.QuasilinearUpperCoordinate

/-!
# Pullbacks of coherent fields in the adapted charts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Chart Chart.TransverseFamily Chart.Einstein Chart.Stereo Matrix
open Leg (Parameters)
open NullPenrose.ShearedFit.RN NullPenrose.Curvature
open Pulse.Development
open RadialChart (Index Mat Event)
open scoped Matrix.Norms.Operator

variable {ν W H : ℝ} {I : Set ℝ} {w : Bool → Slice → Value}
    {L R : Bool → LegJet Spacetime} {i j : Bool} {x : Plane} {q : Slice}
    {z : Parameters} {p : Spacetime} {s t : ℝ}

open Quasilinear.Wave
variable {d : ℝ}

theorem jacobian {F : Spacetime → Spacetime} (h : DifferentiableAt ℝ F p) (v : Spacetime) :
    jacMat F p *ᵥ v = fderiv ℝ F p v := by
  have he : v = ∑ a : Slot, v a • (Pi.single a 1 : Spacetime) := by
    ext b
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [he,map_sum]
  ext a
  simp only [mulVec,dotProduct,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => by rw [jacMat_apply_eq h,mul_comm]

theorem jac_comp {F A G B : Spacetime → Spacetime}
    (hF : DifferentiableAt ℝ F (A p)) (hA : DifferentiableAt ℝ A p)
    (hG : DifferentiableAt ℝ G (B p)) (hB : DifferentiableAt ℝ B p)
    (he : F ∘ A =ᶠ[𝓝 p] G ∘ B) :
    jacMat F (A p) * jacMat A p = jacMat G (B p) * jacMat B p := by
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hF hA,fderiv_comp _ hG hB] at hd
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec,← mulVec_mulVec,jacobian hA,jacobian hB,jacobian hF,jacobian hG,
    ← ContinuousLinearMap.comp_apply,hd]
  rfl

def patch (L R : Bool → LegJet Spacetime) (I : Set ℝ) (d : ℝ) (i : Bool) :=
  {q : Slice | q.1 ∈ Ioo (-d) d ∧ q.2.1 ∈ I ∧ q.2.2 ∈ disk ∧ space L R i q ∈ usable i}

def raw (w : Bool → Slice → Value) (L R : Bool → LegJet Spacetime) (i : Bool) (q : Slice) :=
  packed (jacMat (chart L R i) (toChart q)) (w i (fromChart (coords L R i q)))

theorem eval_chart (L R : Bool → LegJet Spacetime) (i : Bool) (q : Slice) :
    chart L R i (toChart q) = coords L R i q := by rw [chart,change,Function.comp_apply,from_to]

theorem metric_raw (w : Bool → Slice → Value) (L R : Bool → LegJet Spacetime) (i : Bool) :
    metric (raw w L R i) = pullMetric (chart L R i) (metric (w i)) := by
  funext p
  rw [metric,raw,metric_packed,to_from]
  rfl

theorem potential_raw (w : Bool → Slice → Value) (L R : Bool → LegJet Spacetime) (i : Bool) :
    potential (raw w L R i) = Rechart.pullOne (chart L R i) (potential (w i)) := by
  funext p
  rw [potential,raw,potential_packed,to_from]
  rfl

namespace Short

variable (h : Short w L R d) (hw : Window ν W H I w L)
include h hw

theorem patch_open (i : Bool) : IsOpen (patch L R I d i) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨hu,hv,hx,hi⟩ := hq
  filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem hu),
    continuous_snd.fst.continuousAt.eventually (hw.opened.eventually_mem hv),
    continuous_snd.snd.continuousAt.eventually (isOpen_ball.eventually_mem hx),
    (h.smooth hw i hu hv hx).continuousAt.eventually ((usable_open i).eventually_mem hi)]
    with z hz hz' hx' hi'
  exact ⟨hz,hz',hx',hi'⟩

omit hw in
theorem patch_long (i : Bool) (hv : z.1 ∈ I) (hx : z.2 ∈ disk) :
    ((0:ℝ),z) ∈ patch L R I d i := by
  refine ⟨h.zero,hv,hx,?_⟩
  change ambient i (L i) (R i) (0,z.1,z.2) ∈ usable i
  rw [(h.compatible i z.2 hx).ambient_long]
  exact embed_usable _ _

theorem coords_smooth (hq : q ∈ patch L R I d i) : ContDiffAt ℝ ∞ (coords L R i) q :=
  (recover_regular hq.2.2.2).comp q (h.smooth hw i hq.1 hq.2.1 hq.2.2.1)

theorem chart_smooth (hq : q ∈ patch L R I d i) : ContDiffAt ℝ ∞ (chart L R i) (toChart q) := by
  apply ContDiffAt.comp _ _ fromChart.contDiff.contDiffAt
  rw [from_to]
  exact h.coords_smooth hw hq

theorem raw_smooth (hq : q ∈ patch L R I d i) : ContDiffAt ℝ ∞ (raw w L R i) q := by
  let J := fun r => jacMat (chart L R i) (toChart r)
  let u := fun r => w i (fromChart (coords L R i r))
  have hd (a b : Index) : ContDiffAt ℝ ∞ (fun r => J r a b) q :=
    (contDiffAt_jacMat (m := ∞) (h.chart_smooth hw hq) (by simp) a b).comp q
      toChart.contDiff.contDiffAt
  have hu : ContDiffAt ℝ ∞ u q := (hw.smooth i).contDiffAt.comp _
    (fromChart.contDiff.contDiffAt.comp q (h.coords_smooth hw hq))
  refine ContDiffAt.prodMk ?_ ?_
  · refine contDiffAt_pi.mpr fun s => ?_
    induction s using Sym2.ind with
    | _ a b =>
      change ContDiffAt ℝ ∞ (fun z => metricL (packed (J z) (u z)) a b) q
      simp only [metric_packed,Rechart.pull_apply]
      exact ContDiffAt.sum fun c _ => ContDiffAt.sum fun d _ =>
        ((hd c a).mul (hd d b)).mul ((entry c d).contDiff.contDiffAt.comp q hu)
  · refine contDiffAt_pi.mpr fun b => ?_
    change ContDiffAt ℝ ∞ (fun z => ∑ a, J z a b * potentialL (u z) a) q
    exact ContDiffAt.sum fun a _ =>
      (hd a b).mul ((oneForm a).contDiff.contDiffAt.comp q hu)

theorem transform_germ (ha : q.2.2 ∈ Global.overlap i j) (hi : q ∈ patch L R I d i)
    (hj : cover.change i j q ∈ patch L R I d j) :
    Φ i j ∘ chart L R i =ᶠ[𝓝 (toChart q)] chart L R j ∘ Φ i j := by
  have hm := (Global.domain_mk _ _ _).mpr ha
  have hh : fromChart (toChart q) ∈ patch L R I d i := by rwa [from_to]
  have hh' : fromChart (Φ i j (toChart q)) ∈ patch L R I d j := by rwa [change_mk,from_to]
  filter_upwards [(Global.domain_open _ _).eventually_mem hm,
    fromChart.continuous.continuousAt.eventually ((h.patch_open hw i).eventually_mem hh),
    (Global.smooth hm).continuousAt.eventually
      (fromChart.continuous.continuousAt.eventually ((h.patch_open hw j).eventually_mem hh'))]
    with p hp hpi hpj
  rw [Φ,from_to] at hpj
  change Φ i j (coords L R i (fromChart p)) = coords L R j (fromChart (Φ i j p))
  rw [show fromChart (Φ i j p) = cover.change i j (fromChart p) by rw [Φ,from_to]]
  exact (h.transform hw hpi.1 hpi.2.1 hpi.2.2.1 hp hpj.2.2.1 hpi.2.2.2 hpj.2.2.2).2

theorem raw_change (ha : q.2.2 ∈ Global.overlap i j) (hi : q ∈ patch L R I d i)
    (hj : cover.change i j q ∈ patch L R I d j) :
    raw w L R i q = transfer (cover.change i j) (action i j) (raw w L R j) q := by
  have hm := (Global.domain_mk _ _ _).mpr ha
  obtain ⟨hd,he⟩ :=
    h.transform hw hi.1 hi.2.1 hi.2.2.1 ha hj.2.2.1 hi.2.2.2 hj.2.2.2
  have hd' := hd
  rw [← eval_chart] at hd'
  have he' := jac_comp (F := Φ i j) ((Global.smooth hd').differentiableAt (by simp))
    ((h.chart_smooth hw hi).differentiableAt (by simp))
    (G := chart L R j) (by rw [change_mk]; exact (h.chart_smooth hw hj).differentiableAt (by simp))
    ((Global.smooth hm).differentiableAt (by simp)) (h.transform_germ hw ha hi hj)
  rw [eval_chart,change_mk] at he'
  have hc := hw.coherent i j (fromChart (coords L R i q)) hd
  rw [transfer,action,to_from] at hc
  have hy : cover.change i j (fromChart (coords L R i q)) =
      fromChart (coords L R j (cover.change i j q)) := by rw [← he,Φ,from_to]
  rw [hy] at hc
  rw [raw,hc,packed_mul,he',transfer,action,raw,packed_mul]

end Short

end NullPenrose.Characteristic.Goursat.Crossing.Upper
