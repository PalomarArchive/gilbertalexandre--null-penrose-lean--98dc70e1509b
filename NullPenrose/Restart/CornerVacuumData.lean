module

public import NullPenrose.Restart.CornerRevised
public import NullPenrose.Restart.CornerChargeConjugation

/-!
# The Lorenz gauge with vanishing source on both initial legs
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

/-- The metric gauge source stays unchanged. -/
def Sources.homogeneous (S : Sources) : Sources where
  h := S.h
  ψ := 0
  smooth_h := S.smooth_h
  smooth_ψ _ := contDiff_const
  covariant := S.covariant
  invariant _ _ _ _ := rfl

namespace Vacuum

open GaugeData.Leg

theorem pd_zero (p : Spacetime) : pdA 0 p = 0 := by
  ext i j
  simp [pdA,RadialChart.pd]

theorem prescribed {g : Spacetime → Mat} {a : Spacetime → Spacetime}
    (h : Prescription u v (S.data i) g a p) (ha : a = 0) :
    Prescription u v (S.homogeneous.data i) g a p := by
  subst a
  exact ⟨h.block,h.product,h.affine,h.gauge.generator,h.gauge.transverse,h.gauge.angular,
    by simp [pd_zero,electric,angularDivergence,angularTrace,GaugeData.Da,
      Sources.homogeneous,Sources.data]⟩

theorem paired_potential (L : LegPatch 1 0 O D G 0) (R : LegPatch 0 1 P D H 0)
    (i : Bool) (s : Face) : potential (paired L R i s) = 0 := by
  cases s <;> simp [paired,LegPatch.fields,potential_encode]

theorem targets {L : LegPatch 1 0 O D G 0} {R : LegPatch 0 1 P D H 0}
    (h : Targets (S.data i) ν (paired L R i) Z) :
    Targets (S.homogeneous.data i) ν (paired L R i) Z := by
  refine ⟨h.smooth,fun s => ?_,h.canonical,h.meet,h.low⟩
  have k := h.leg s
  exact ⟨k.through,fun p hp => prescribed (k.prescription _ hp) (paired_potential L R i s),
    k.constraints,k.potential⟩

variable {L : LegPatch 1 0 O D G 0} {R : LegPatch 0 1 P D H 0}

theorem prepare (hL : Traces 1 0 O G 0) (hR : Traces 0 1 P H 0)
    (hV : 0 ≤ V) (hO : Icc 0 V ⊆ O) (hU : 0 ≤ U) (hP : Icc 0 U ⊆ P)
    (ho : IsOpen Z) (hc : ∀ i, slab U V (closure (cover.angle i).target) ⊆ Z)
    (ht : ∀ i, Targets (S.data i) ν (paired L R i) Z) :
    ∃ f W, Prepared L R ν U V S.homogeneous f W := by
  choose W f hw hf he using fun i =>
    (targets (ht i)).prepare hU hV (target_compact i) ho (hc i)
  refine ⟨f,W,fun i => (hw i).opened,fun i => (hw i).cover,hf,he,?_⟩
  apply axis_transfer L R hL hR hO hP
  intro i q hq
  have hi := (hw i).cover (shrink_slab le_rfl le_rfl subset_closure hq)
  exact ⟨fun hu => ((hf i).axis .u q hi hu).value,
    fun hv => ((hf i).axis .v q hi hv).value⟩

theorem on_axes (h : Prepared L R ν U V S f W)
    (hq : q ∈ slab U V (cover.angle i).target) (ha : q ∈ axes) :
    (f i q).2 = 0 := by
  have hz := h.contains i (shrink_slab le_rfl le_rfl subset_closure hq)
  have hex (s : Face) (hs : toChart q s.n = 0) : (f i q).2 = 0 := by
    rw [((h.solved i).axis s q hz hs).value]
    have hh := congrFun (paired_potential L R i s) (toChart q)
    rw [potential,from_to] at hh
    exact hh
  exact ha.elim (hex .u) (hex .v)

/-- Charge conjugation and domain-of-dependence uniqueness force the actual
potential to vanish, including away from both characteristic legs. -/
theorem solve (h : Prepared L R ν U V S f W) (hψ : S.ψ = 0)
    (hU : 0 < U) (hV : 0 < V') (ht : V' < V) :
    ∃ d ∈ Ioo 0 U, ∃ w, Realized L R ν d V' S f w ∧
      ∀ i, ∀ q ∈ slab d V' (cover.common i i), (w i q).2 = 0 := by
  obtain ⟨c,h₁,h₂⟩ := exists_between ht
  obtain ⟨e,he,w,hw⟩ := h.solve hU (hV.trans h₁) h₂
  have hh := hw.physical.reduced
  have hn (i : Bool) : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ q ∈ slab d V' (cover.common i i),
      (w i q).2 = 0 := by
    refine Conjugation.no_potential (congrFun hψ i) (hh.smooth i) he.1 hV h₁
      (cover.common_compact i i) (cover.angle i).open_target
      (fun _ hy => (cover.common_subset i i hy).1) (hh.solves i) (hh.canonical i) ?_
    intro q hq ha
    rw [(hh.initial i q hq ha).1]
    exact on_axes h (shrink_slab he.2.le h₂.le Subset.rfl hq) ha
  obtain ⟨d,hd,hk⟩ := ((eventually_all.mpr hn).and (Ioo_mem_nhdsGT he.1)).exists
  have hl := hk.2.trans he.2
  refine ⟨d,⟨hk.1,hl⟩,w,h.realized hl.le ht.le
    ⟨hh.restrict hk.2.le h₁.le,?_,?_⟩,hd⟩
  · exact fun i j => (hw.physical.overlap i j).mono (shrink_slab hk.2.le h₁.le Subset.rfl)
  exact fun i q hq => hw.physical.physical i q (shrink_slab hk.2.le h₁.le Subset.rfl hq)

theorem realized (L : LegPatch 1 0 O D G 0) (R : LegPatch 0 1 P D H 0)
    (hL : Traces 1 0 O G 0) (hR : Traces 0 1 P H 0) (hm : Compatible D G H 0 0)
    (eL : DataEquations 1 0 ν O D G 0) (eR : DataEquations 0 1 ν P D H 0)
    (pL : ScreenPositive 1 0 O D G) (pR : ScreenPositive 0 1 P D H)
    (hV : 0 < V') (ht : V' < V) (hO : Icc 0 V ⊆ O)
    (hU : 0 < U) (hP : Icc 0 U ⊆ P) :
    ∃ d ∈ Ioo 0 U, ∃ S f w, Realized L R ν d V' S f w ∧
      ∀ i, ∀ q ∈ slab d V' (cover.common i i), (w i q).2 = 0 := by
  obtain ⟨S,Z,ho,_,hc,ht'⟩ := stereo_pair L R pL pR hL hR hm eL eR
    (hV.trans ht).le hO hU.le hP
  obtain ⟨f,W,h⟩ := prepare hL hR (hV.trans ht).le hO hU.le hP ho hc ht'
  obtain ⟨d,hd,w,hw⟩ := solve h rfl hU hV ht
  exact ⟨d,hd,S.homogeneous,f,w,hw⟩

end Vacuum

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
