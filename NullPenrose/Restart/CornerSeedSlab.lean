module

public import NullPenrose.Restart.CornerSeedReadings

/-!
# The first slab from one normalized optical leg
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

namespace Seed

open NullPenrose.Curvature (jacMat pullMetric)
open GaugeData.Leg
open Continuation (angularPart)
open scoped Matrix.Norms.Operator

variable {K : MetricFamily} {E : PotentialFamily} {p : Spacetime} {r s : Index}
    {g : Spacetime → Mat} {a : Spacetime → Spacetime}


variable {S : Stereo.Sources} {L : LegPatch 1 0 O D G A} {R : LegPatch 0 1 P D H T}
    {f w : Bool → Slice → Value} {d : ℝ}

open Global (globalField)

/-- A smooth, covariant solution on the closed slab with the prescribed
first-leg measurements and both transverse fields at the corner. -/
structure FirstSlab (ν U V : ℝ) (G K : MetricFamily) (A E : PotentialFamily)
    (w : Bool → Slice → Value) : Prop where
  old : Crossing.Upper.Graph.OldSlab ν U V w
  reads : ∀ i (p : Spacetime), p 1 = 0 → p 0 ∈ Icc 0 V →
    (fromChart p).2.2 ∈ cover.common i i → Readings G K A E w i p

theorem first_slab (h : Long ν O G A) (hm : Matched D G H K A T E)
    (hs : GaugeOn S G V) (ho : Icc 0 V ⊆ O)
    (hw : Realized L R ν U V S f w) (hU : 0 < U) (hV : 0 < V) :
    FirstSlab ν U V G K A E (globalField w) :=
  ⟨Crossing.Upper.Graph.old_slab hw hU hV ho
      (fun i _ hp => h.positive i _ ⟨hp.1,hp.2.1,mem_univ _⟩)
      (fun i _ hp => h.equations i _ ⟨hp.1,hp.2.1,mem_univ _⟩),
    fun _ _ hu hv hx => recover h hm hs ho hw hU hV hu hv hx⟩

theorem FirstSlab.project (h : FirstSlab ν U V G K 0 0 w)
    (hz : ∀ i q, q.1 ∈ Icc 0 U → q.2.1 ∈ Icc 0 V → (w i q).2 = 0) :
    FirstSlab ν U V G K 0 0 (Vacuum.project w) := by
  refine ⟨⟨h.old.positive,h.old.depth,Vacuum.smooth h.old.smooth,
    Vacuum.coherent h.old.coherent,?_,h.old.block,h.old.affine,fun _ _ _ _ => rfl⟩,?_⟩
  · intro i q hu hv
    have ht := h.old.physical i q hu hv
    have hZ : closure (interior (slab U V (univ : Set Plane))) = slab U V univ := by
      rw [slab,interior_prod_eq,interior_prod_eq,closure_prod_eq,closure_prod_eq,
        closure_interior_Icc h.old.positive.ne,closure_interior_Icc h.old.depth.ne,
        interior_univ,closure_univ]
    have hp := Vacuum.exterior_zero hZ (h.old.smooth i).contDiffAt
      (fun p hp => hz i p hp.1 hp.2.1) (q := q) ⟨hu,hv,mem_univ _⟩
    exact ⟨ht.signature,Vacuum.equations_zero ht.equations hp⟩
  intro i p hu hv hx
  have hr := h.reads i p hu hv hx
  refine ⟨hr.metric,rfl,hr.tangent,fun _ _ _ => rfl,hr.connection,
    hr.expansion,rfl,hr.shear,?_⟩
  intro ht r _
  change exterior 0 p 1 r = 0
  rw [exterior_eq,Vacuum.pd_zero]
  simp

theorem positive_interval (ho : IsOpen P) (hz : 0 ∈ P) :
    ∃ U > 0, Icc 0 U ⊆ P := by
  obtain ⟨a,b,h,h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hz)
  obtain ⟨d,hd,hb⟩ := exists_between h.2
  exact ⟨d,hd,(Icc_subset_Ioo h.1 hb).trans h'⟩

theorem Long.first (h : Long ν O G A) (k : Free G K E)
    (hv : 0 < V) (ht : V < V') (ho : Icc 0 V' ⊆ O) :
    ∃ U w, FirstSlab ν U V G K A E w := by
  obtain ⟨P,D,H,T,R,he,hm⟩ := companion h k
  obtain ⟨U,hU,hP⟩ := positive_interval R.patch.opened R.zero
  have L := restrictLong h.patch R.patch.window R.patch.covers (subset_univ D)
  obtain ⟨d,hd,S,f,w,hw,hg⟩ := realize_legs L R.patch h.traces
    (R.patch.traces R.natural) hm.corner
    (fun i _ hp => h.equations i _ ⟨hp.1,hp.2.1,mem_univ _⟩) he
    (fun i _ hp => h.positive i _ ⟨hp.1,hp.2.1,mem_univ _⟩)
    R.positive hv ht ho hU hP
  exact ⟨d,_,first_slab h hm hg ((Icc_subset_Icc_right ht.le).trans ho) hw hd.1 hv⟩

theorem Long.first_vacuum (h : Long ν O G 0) (k : Free G K 0)
    (hv : 0 < V) (ht : V < V') (ho : Icc 0 V' ⊆ O) :
    ∃ U w, FirstSlab ν U V G K 0 0 w ∧ ∀ i q, (w i q).2 = 0 := by
  obtain ⟨P,D,H,R,he,hm⟩ := companion_zero h k
  obtain ⟨U,hU,hP⟩ := positive_interval R.patch.opened R.zero
  have L := restrictLong h.patch R.patch.window R.patch.covers (subset_univ D)
  obtain ⟨d,hd,S,f,w,hw,hg,hz⟩ := realize_vacuum L R.patch h.traces
    (R.patch.traces R.natural) hm.corner
    (fun i _ hp => h.equations i _ ⟨hp.1,hp.2.1,mem_univ _⟩) he
    (fun i _ hp => h.positive i _ ⟨hp.1,hp.2.1,mem_univ _⟩)
    R.positive hv ht ho hU hP
  have hs := first_slab h hm hg ((Icc_subset_Icc_right ht.le).trans ho) hw hd.1 hv
  exact ⟨d,_,hs.project (fun i _ hu hv => Vacuum.angular_zero hw.physical.overlap hz i hu hv),
    fun _ _ => rfl⟩

end Seed

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
