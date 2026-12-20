module

public import NullPenrose.Restart.ShortLegAllCharts

/-!
# Optical and electromagnetic data at all angles

A local version of the affine derivative transformation law extends
the two prescribed angular second forms to the full stereographic
domains. The potential and its exterior derivative obey the pullback
identities at the same points.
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
open scoped Matrix.Norms.Operator

open NullPenrose.Curvature (jacMat pullMetric)


namespace LongLeg

namespace AtlasChange

variable {R ν : ℝ} {G M : Direction → ℝ} {w : Bool → Slice → Value} {q : Slice}
    (h : p ∈ Stereo.Global.domain i j)
include h

omit h in
theorem matrix_pd {g : Coord → Mat} (hg : Gauge.SmoothAt g p) (k : Index) :
    HasDerivAt (fun t => g (update p k t)) (pdM g p k) (p k) := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  have he : DifferentiableAt ℝ (fun z => g z i j) (update p k (p k)) := by
    rw [update_eq_self]
    exact (hg i j).differentiableAt (by simp)
  exact ((he.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_update p k (p k))).differentiableAt).hasDerivAt

theorem derivative {g g' : Coord → Mat} {u v : Index}
    (hx : Axes u v) (hg : Gauge.SmoothAt g p) (hg' : Gauge.SmoothAt g' (Φ i j p))
    (he : g =ᶠ[𝓝 p] pullMetric (Φ i j) g') :
    pdM g p u = Rechart.pull (jacMat (Φ i j) p) (pdM g' (Φ i j p) u) := by
  have hd := matrix_pd hg' u
  rw [hx.param] at hd
  have ht := (hasDerivAt_update p u (p u)).continuousAt.tendsto
  rw [Function.update_eq_self] at ht
  apply (matrix_pd hg u).unique
  refine ((hd.const_mul (jacMat (Φ i j) p)ᵀ).mul_const (jacMat (Φ i j) p)).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually he] with s hs
  rw [hs,pullMetric,hx.update_Φ,jac_update hx h]

omit h in
theorem boundary_vanish {k : Index} (hk : k ∈ screen 1 0)
    {l : Index} (hl : l ∉ screen 1 0) :
    jacMat (Φ i j) p l k = 0 := by
  obtain ⟨h₁,h₀⟩ := mem_screen.mp hk
  by_cases h : l = 1
  · rw [h,radial_axes.jac_row,ite_eq_right h₁]
  have ht : l = 0 := Classical.byContradiction fun h' => hl (mem_screen.mpr ⟨h,h'⟩)
  rw [ht,radial_axes.flip.jac_row,ite_eq_right h₀]

omit h in
theorem bilinear {k l : Index} (hk : k ∈ screen 1 0) (hl : l ∈ screen 1 0)
    {A B : Mat} {c : ℝ}
    (hc : ∀ a ∈ screen 1 0, ∀ b ∈ screen 1 0, A a b / 2 = c * B a b) :
    Rechart.pull (jacMat (Φ i j) p) A k l / 2 =
      c * Rechart.pull (jacMat (Φ i j) p) B k l := by
  simp only [Rechart.pull_apply,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : a ∈ screen 1 0
  · by_cases hb : b ∈ screen 1 0
    · rw [mul_div_assoc,hc _ ha _ hb]
      ring
    simp [boundary_vanish hl hb]
  simp [boundary_vanish hk ha]

omit h in
theorem smooth_metric {u : Slice → Value}
    (hu : ContDiffAt ℝ ∞ u (fromChart p)) : Gauge.SmoothAt (Einstein.metric u) p := by
  simpa only [to_from] using metric_smooth_at hu

omit h in
theorem smooth_potential {u : Slice → Value}
    (hu : ContDiffAt ℝ ∞ u (fromChart p)) : ContDiffAt ℝ ∞ (Einstein.potential u) p := by
  simpa only [to_from] using potential_smooth_at hu

omit h in
theorem regular {u : Slice → Value}
    (hu : ContDiffAt ℝ ∞ u (fromChart p) ∧ Stereo.Global.Physical ν u (fromChart p)) :
    Gauge.Regular (Einstein.metric u) p := by
  refine Gauge.regular_at (smooth_metric hu.1) (Eventually.of_forall fun _ => metric_symm _) ?_
  simpa only [to_from] using hu.2.equations.nonsingular

theorem changed (hc : Coherent w)
    (hi : ContDiffAt ℝ ∞ (w i) (fromChart p) ∧ Stereo.Global.Physical ν (w i) (fromChart p))
    (hj : ContDiffAt ℝ ∞ (w j) (fromChart (Φ i j p)) ∧
      Stereo.Global.Physical ν (w j) (fromChart (Φ i j p))) :
    Rechart.Change (Φ i j) (Einstein.metric (w i)) (Einstein.metric (w j)) p :=
  ⟨(Stereo.Global.smooth h).of_le (by simp),regular hi,regular hj,(hc.germs h).1⟩

theorem field (hc : Coherent w)
    (hi : ContDiffAt ℝ ∞ (w i) (fromChart p) ∧ Stereo.Global.Physical ν (w i) (fromChart p))
    (hj : ContDiffAt ℝ ∞ (w j) (fromChart (Φ i j p)) ∧
      Stereo.Global.Physical ν (w j) (fromChart (Φ i j p))) :
    exterior (Einstein.potential (w i)) p =
      Rechart.pull (jacMat (Φ i j) p) (exterior (Einstein.potential (w j)) (Φ i j p)) :=
  ((changed h hc hi hj).form_germ (smooth_potential hi.1)
    (smooth_potential hj.1) (hc.germs h).2).self_of_nhds

theorem readings_pull (hc : Coherent w) (hG : OnSphere G)
    (hi : ContDiffAt ℝ ∞ (w i) (fromChart p) ∧ Stereo.Global.Physical ν (w i) (fromChart p))
    (hj : ContDiffAt ℝ ∞ (w j) (fromChart (Φ i j p)) ∧
      Stereo.Global.Physical ν (w j) (fromChart (Φ i j p)))
    (he : Readings R ν G M j (Einstein.metric (w j)) (Einstein.potential (w j)) (Φ i j p)) :
    Readings R ν G M i (Einstein.metric (w i)) (Einstein.potential (w i)) p := by
  have hm : Einstein.metric (w i) p =
      Rechart.pull (jacMat (Φ i j) p) (Einstein.metric (w j) (Φ i j p)) := (hc.pair h).1
  have hd := derivative h radial_axes (smooth_metric hi.1) (smooth_metric hj.1) (hc.germs h).1
  have hd' := derivative h radial_axes.flip (smooth_metric hi.1) (smooth_metric hj.1) (hc.germs h).1
  constructor
  · rw [hm,he.metric,Φ_zero,metric h]
  · rw [(hc.pair h).2,Rechart.pullOne,he.potential,mulVec_zero]
  · rw [hd,affine_pull radial_axes h,he.affine]
  · rw [hd]
    exact screen_pull radial_axes h he.torsion
  · intro k hk l hl
    rw [hd',hm]
    exact bilinear hk hl he.outgoing
  · intro k hk l hl
    rw [hd,hm,← event h]
    exact bilinear hk hl he.incoming
  rw [field h hc hi hj,he.field]
  exact (radiation_pull h hG R).symm

end AtlasChange

variable {r₀ R r₁ ν d : ℝ} {G M : Direction → ℝ} {w : Bool → Slice → Value}

/-- The equations of (E1) hold in both complete stereographic charts,
including at every point outside the bounded patches used to construct
the hyperbolic solution. -/
theorem Neighborhood.all_charts (h : Neighborhood r₀ R r₁ ν d G M w)
    (hG : OnSphere G) (i : Bool) (hu : p 1 = 0) (hv : p 0 ∈ Ioo (r₀ - d) (r₁ + d)) :
    Readings R ν G M i (Einstein.metric (w i)) (Einstein.potential (w i)) p := by
  obtain ⟨j,hj⟩ := core_covers (Stereo.point i (fromChart p).2.2)
  have ht := interior_subset hj
  have ha : p ∈ Stereo.Global.domain i j := (core_inside j ht).1
  have hb : (fromChart (Φ i j p)).2.2 ∈ Stereo.cover.common j j := by
    rw [Φ,from_to]
    exact change_common ht
  have hq : p 1 ∈ Ioo (-d) d := by
    rw [hu]
    exact ⟨neg_lt_zero.mpr h.positive,h.positive⟩
  exact AtlasChange.readings_pull ha h.coherent hG
    (h.physical i (fromChart p) hq hv)
    (h.physical j (fromChart (Φ i j p)) hq hv) (h.readings j _ ⟨hu,hv,hb⟩)

end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
