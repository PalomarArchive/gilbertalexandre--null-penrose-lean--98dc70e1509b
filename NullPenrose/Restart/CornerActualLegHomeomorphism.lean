module

public import NullPenrose.Restart.CornerActualLegLocal

/-!
# Uniform injectivity on a compact subinterval of the reversed long leg
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Chart Chart.TransverseFamily
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open Matrix GaugeData.Leg NullPenrose.Curvature
open scoped Matrix.Norms.Operator

open Chart.Einstein

theorem open_image {f : Site → Site} {U : Set Site} (ho : IsOpen U)
    (hr : ∀ x ∈ U, Regular f x) : IsOpen (f '' U) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  rw [← (hr x hx).maps]
  exact Filter.image_mem_map (ho.mem_nhds hx)

theorem as_chart {f : Site → Site} {U : Set Site} (ho : IsOpen U)
    (hr : ∀ x ∈ U, Regular f x) (hi : InjOn f U) :
    ∃ e : OpenPartialHomeomorph Site Site, e.source = U ∧ (e : Site → Site) = f := by
  let _ : Nonempty Site := ⟨(0,0,Stereo.point false 0)⟩
  have hc : ContinuousOn f U := fun x hx => (hr x hx).continuousAt.continuousWithinAt
  have hp : IsOpenMap (U.domRestrict f) := by
    intro V hv
    have ht := ho.isOpenMap_subtype_val V hv
    rw [show U.domRestrict f '' V = f '' (Subtype.val '' V) from (image_image f Subtype.val V).symm]
    exact open_image ht (by rintro _ ⟨x,_,rfl⟩; exact hr _ x.property)
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f U)
    hc hp ho,rfl,rfl⟩

theorem uniform_box {K : Set ℝ} {U : Set Site} (hK : IsCompact K) (ho : IsOpen U)
    (hk : cut K ⊆ U) : ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set ℝ, IsOpen V ∧ K ⊆ V ∧
      Ioo (-δ) δ ×ˢ V ×ˢ (univ : Set Stereo.Sphere) ⊆ U := by
  let _ : CompactSpace Stereo.Sphere :=
    isCompact_iff_compactSpace.mp NullPenrose.SphereCalculus.isCompact_S2
  obtain ⟨A,B,hA,hB,h₀,h₁,h₂⟩ := generalized_tube_lemma isCompact_singleton
    (hK.prod isCompact_univ) ho hk
  obtain ⟨V,W,hV,_,h₃,h₄,h₅⟩ := generalized_tube_lemma hK isCompact_univ hB h₁
  obtain ⟨δ,hδ,hδA⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds (h₀ (mem_singleton _)))
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at hδA
  exact ⟨δ,hδ,V,hV,h₃,(Set.prod_mono hδA ((Set.prod_mono Subset.rfl h₄).trans h₅)).trans h₂⟩

def band (δ : ℝ) (V : Set ℝ) : Set Site := Ioo (-δ) δ ×ˢ V ×ˢ univ

def Smooth (E : OpenPartialHomeomorph Site Site) :=
  ∀ x ∈ E.source, ∀ i j, x ∈ valid i → E x ∈ valid j →
    ContDiffAt ℝ ∞ (coordinates j ∘ E ∘ event i) (coordinates i x)

theorem smooth_of_regular {E : OpenPartialHomeomorph Site Site}
    (hr : ∀ x ∈ E.source, Regular E x) : Smooth E ∧ Smooth E.symm := by
  refine ⟨fun x hx _ _ hi hj => (hr x hx).smooth hi hj,?_⟩
  intro y hy i j hi hj
  have hh := Regular.inverse (E.map_target hy) (hr _ (E.map_target hy))
  rw [E.right_inv hy] at hh
  exact hh.smooth hi hj

variable {ν a b : ℝ} {O J : Set ℝ} {D : Set Plane}
    {G : Stereo.MetricFamily} {A : Stereo.PotentialFamily}
    {χ : Bool → Spacetime → Spacetime} {w : Bool → Slice → Value}
    {l u : Stereo.Sphere → ℝ} {i j : Bool} {x : Site} {p : Spacetime}

variable (h : Normalized w (reversed w b l u) ν a O J D G A χ)
include h

theorem compact_diffeomorphism (hl : Factor l) (hu : Factor u)
    {K : Set ℝ} (hK : IsCompact K) (hk : K ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set ℝ, IsOpen V ∧ K ⊆ V ∧
      ∃ E : OpenPartialHomeomorph Site Site, E.source = band δ V ∧
        (E : Site → Site) = transition χ ∧ Smooth E ∧ Smooth E.symm := by
  have hsub : cut K ⊆ cut O := Set.prod_mono Subset.rfl (Set.prod_mono hk Subset.rfl)
  have hr (x : Site) (hx : x ∈ cut K) := regular_near h (hsub hx)
  obtain ⟨U,hU,hKU,hinj⟩ := ((injective_cut h hl hu).mono hsub).exists_isOpen_superset
    (cut_compact hK) (fun x hx => (hr x hx).self_of_nhds.continuousAt)
    (fun x hx => (hr x hx).self_of_nhds.locally_injective)
  let W := {x | Regular (transition χ) x}
  have hm : cut K ⊆ U ∩ interior W := fun x hx =>
    ⟨hKU hx,mem_interior_iff_mem_nhds.mpr (hr x hx)⟩
  obtain ⟨δ,hδ,V,hV,hKV,hb⟩ := uniform_box hK (hU.inter isOpen_interior) hm
  have hd (x : Site) (hx : x ∈ band δ V) : Regular (transition χ) x :=
    interior_subset (hb hx).2
  obtain ⟨E,hE,he⟩ := as_chart (isOpen_Ioo.prod (hV.prod isOpen_univ))
    hd (hinj.mono (hb.trans inter_subset_left))
  refine ⟨δ,hδ,V,hV,hKV,E,hE,he,smooth_of_regular ?_⟩
  rw [he,hE]
  exact hd


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar
