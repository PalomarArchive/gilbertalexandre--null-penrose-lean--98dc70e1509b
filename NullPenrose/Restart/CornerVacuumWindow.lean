module

public import NullPenrose.Restart.CornerVacuumGeometric
public import NullPenrose.Characteristic.QuasilinearUpperNormalization

/-!
# Vacuum fields and zero-potential extensions on closed strips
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

open Crossing (strip collar KnownSide ConsistentStrip TwoSided)
open scoped Matrix.Norms.Operator

variable {a b d : ℝ} {S : Sources}
    {L : LegPatch 1 0 O D G A} {R : LegPatch 0 1 P D H T}
    {W : Bool → Set Slice} {f g : Bool → Slice → Value} {p : Spacetime}

namespace Vacuum

theorem exterior_zero {f : Slice → Value}
    (hZ : closure (interior Z) = Z) (hf : ContDiffAt ℝ ∞ f q)
    (hz : ∀ x ∈ Z, (f x).2 = 0) (hq : q ∈ Z) :
    exterior (potential f) (toChart q) = 0 := by
  have he (i j : Index) : RadialChart.pd i (fun z => potential f z j) (toChart q) = 0 := by
    apply GaugeWave.pd_zero hZ (contDiffAt_pi.mp (potential_smooth_at hf) j) _ hq
    intro z h
    rw [potential,from_to,potentialL_apply,hz z h]
    rfl
  ext i j
  simp [exterior,he]

theorem equations_zero {g F : Spacetime → Mat}
    (h : EinsteinMaxwellAt g F ν p) (hz : F p = 0) :
    EinsteinMaxwellAt g (exterior 0) ν p := by
  refine ⟨h.nonsingular,h.symmetric,?_,?_,?_,?_⟩
  · ext i j
    simp [exterior,RadialChart.pd]
  · intro i j k
    simp [exterior,RadialChart.pd]
  · funext i
    simp [current4,exterior,RadialChart.pd]
  rw [h.einstein,hz,exterior_eq,pd_zero]
  simp

/-- The metric part of a smooth chart field, retaining no auxiliary
potential outside the region where it actually solves the equations. -/
abbrev project := Crossing.Upper.vacuum

theorem smooth (hf : ∀ i, ContDiff ℝ ∞ (f i)) (i : Bool) :
    ContDiff ℝ ∞ (project f i) := (hf i).fst.prodMk contDiff_const

theorem coherent (h : Global.Coherent f) : Global.Coherent (project f) := by
  intro i j q hq
  rw [project,Crossing.Upper.vacuum,h i j q hq,transfer,action,Crossing.Upper.vacuum_packed]
  rfl

theorem ricci {f : Slice → Value} (hf : ContDiffAt ℝ ∞ f q) (h : Global.Physical ν f q)
    (hz : exterior (potential f) (toChart q) = 0) :
    RadialChart.ricci (metric f) (toChart q) =
      (-3*ν) • metric f (toChart q) := by
  have hr := Gauge.regular_at (metric_smooth_at hf)
    (Eventually.of_forall (fun _ => metric_symm _)) h.equations.nonsingular
  have he := (GaugeWave.einstein_iff hr).mp h.equations.einstein
  rw [he,hz]
  simp [RadialChart.stress]

theorem field_zero_open {f : Slice → Value} (ho : IsOpen Z)
    (hf : ContDiffAt ℝ ∞ f q) (hz : ∀ z ∈ Z, (f z).2 = 0) (hq : q ∈ Z) :
    exterior (potential f) (toChart q) = 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hq)
  have hc : closure (interior (Metric.closedBall q r)) = Metric.closedBall q r := by
    rw [interior_closedBall _ hr.ne',closure_ball _ hr.ne']
  exact exterior_zero hc hf (fun _ hy => hz _ (hs hy)) (Metric.mem_closedBall_self hr.le)

theorem vacuum_collar {L : LegPatch 1 0 O D G 0} (h : Collared L ν b d V f)
    (hz : ∀ i, ∀ y ∈ collar b d V univ, (f i y).2 = 0)
    (i : Bool) (hq : q ∈ collar b d V univ) :
    exterior (potential (f i)) (toChart q) = 0 ∧
      RadialChart.ricci (metric (f i)) (toChart q) =
        (-3*ν) • metric (f i) (toChart q) := by
  have hs := h.smooth i q hq
  have he := field_zero_open (Crossing.collar_open isOpen_univ) hs (hz i) hq
  exact ⟨he,ricci hs (h.physical i q hq) he⟩


end Vacuum

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff
open Transverse Chart Chart.TransverseFamily Chart.Einstein Chart.Stereo Matrix
open NullPenrose.ShearedFit.RN NullPenrose.Curvature
open Pulse.Development
open RadialChart (Index Mat)
open scoped Matrix.Norms.Operator

variable {ν W H a b d V V' : ℝ} {O J I : Set ℝ} {D : Set Plane}
    {G : MetricFamily} {A : PotentialFamily} {χ : Bool → Spacetime → Spacetime}
    {w : Bool → Slice → Value} {L : Bool → LegJet Spacetime}

theorem Window.project (h : Window ν W H I w L)
    (hz : ∀ i q, q.1 ∈ Icc 0 W → q.2.1 ∈ Icc 0 H → (w i q).2 = 0) :
    Window ν W H I (Vacuum.project w) L := by
  refine ⟨h.positive,h.depth,h.opened,h.zero,Vacuum.smooth h.smooth,
    Vacuum.coherent h.coherent,?_,h.directed,h.height,h.base,h.angle,h.negative,?_,
    h.torsion,h.changes⟩
  · intro i q hu hv
    have ht := h.physical i q hu hv
    have hZ : closure (interior (slab W H (univ : Set Plane))) = slab W H (univ : Set Plane) := by
      rw [slab,interior_prod_eq,interior_prod_eq,closure_prod_eq,closure_prod_eq,
        closure_interior_Icc h.positive.ne,closure_interior_Icc h.depth.ne,
        interior_univ,closure_univ]
    have hp := Vacuum.exterior_zero hZ (h.smooth i).contDiffAt
      (fun p hp => hz i p hp.1 hp.2.1) (q := q) ⟨hu,hv,mem_univ _⟩
    exact ⟨ht.signature,Vacuum.equations_zero ht.equations hp⟩
  intro i z _
  exact dotProduct_zero _

end

end NullPenrose.Characteristic.Goursat.Crossing.Upper
