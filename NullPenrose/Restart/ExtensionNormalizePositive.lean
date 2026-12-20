module

public import NullPenrose.Restart.ExtensionNormalizeAgreement

/-!
# A common time interval retaining the positive screen

Compactness enters twice. First restrict each screen quadratic form to
the unit angular vectors. Then take a compact angular neighborhood of
the two chart targets and a common time interval for both charts.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart Stereo
open NullPenrose.Curvature (jacMat)
open GaugeData.Leg TransverseFamily

namespace Continuation

variable {O I : Set ℝ} {D K : Set Plane} {ν : ℝ}
    {G H : MetricFamily} {A T : PotentialFamily}
    {g g' : Coord → Mat} {a a' : Coord → Coord}
    {p : Coord} {i j : Bool} {b c : Index}

set_option maxHeartbeats 600000

namespace Adjust

def unitVectors : Set Coord :=
  Metric.sphere 0 1 ∩ {w | w 0 = 0 ∧ w 1 = 0}

lemma compact_vectors : IsCompact unitVectors :=
  (isCompact_sphere _ _).inter_right ((isClosed_eq (continuous_apply _) continuous_const).inter
    (isClosed_eq (continuous_apply _) continuous_const))

lemma positive_iff (M : Mat) : AngularPositive M ↔
    ∀ w ∈ unitVectors, 0 < RadialChart.pair M w w := by
  constructor
  · intro h w hw
    exact h w hw.2.1 hw.2.2 (by
      intro e
      have hm := hw.1
      simp [e] at hm)
  intro h w hw₀ hw₁ hw
  have hn := norm_pos_iff.mpr hw
  have h' : ‖w‖⁻¹ • w ∈ unitVectors := by
    refine ⟨?_,by simp [hw₀],by simp [hw₁]⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have hp := h _ h'
  rw [RadialChart.pair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul] at hp
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp (inv_nonneg.mpr hn.le))
    (inv_nonneg.mpr hn.le)

theorem positive_open : IsOpen {M : Mat | AngularPositive M} := by
  have hc : Continuous (fun z : Mat × Coord => RadialChart.pair z.1 z.2 z.2) :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  apply isOpen_iff_mem_nhds.mpr
  intro M hM
  have h : ({M} : Set Mat) ×ˢ unitVectors ⊆
      {z : Mat × Coord | 0 < RadialChart.pair z.1 z.2 z.2} := by
    rintro ⟨N,w⟩ ⟨hN,hw⟩
    change N = M at hN
    subst N
    exact (positive_iff M).mp hM w hw
  obtain ⟨U,V,ho,_,hM',hv,hs⟩ := generalized_tube_lemma isCompact_singleton
    compact_vectors (isOpen_lt continuous_const hc) h
  refine mem_of_superset (ho.mem_nhds (hM' (mem_singleton M))) ?_
  intro N hN
  exact (positive_iff N).mpr fun w hw => hs (show (N,w) ∈ U ×ˢ V from ⟨hN,hv hw⟩)

theorem regular_open (hg : matrixSmooth g) :
    IsOpen {p | IsUnit (g p) ∧ AngularPositive (g p)} := by
  have hc : Continuous g := continuous_matrix fun r s => (hg r s).continuous
  simp only [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact (isOpen_ne_fun hc.matrix_det continuous_const).inter (positive_open.preimage hc)

theorem common_window (s : GaugeExtension.UpperFields ν O D G A) :
    ∃ I K, I ⊆ O ∧ K ⊆ D ∧ Window I K ∧
      ∀ i, ∀ p ∈ strip I K, IsUnit (metric (G i) p) ∧ AngularPositive (metric (G i) p) := by
  have w : Window O D := ⟨s.opened,s.zero,s.window,s.covers⟩
  obtain ⟨K,hk,hd,hc⟩ := w.compact
  let U : Set (ℝ × Plane) := ⋂ i : Bool,
    {z | IsUnit (metric (G i) (atPoint z.2 z.1)) ∧
      AngularPositive (metric (G i) (atPoint z.2 z.1))}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
    (regular_open (metric_smooth (s.metric i))).preimage t_smooth.continuous
  have h : ({0} : Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    have hp := point_mem (show (0:ℝ) ∈ O ∩ Iic 0 from ⟨s.zero,le_rfl⟩) (hd hx)
    refine mem_iInter.mpr fun i => ?_
    change IsUnit (metric (G i) (atPoint x 0)) ∧ AngularPositive (metric (G i) (atPoint x 0))
    rw [on_leg hp.1,restore (s.block i _ hp)]
    exact ⟨(s.block i _ hp).unit,s.positive i _ hp⟩
  obtain ⟨I,V,hi,_,h₀,hv,hu⟩ := generalized_tube_lemma isCompact_singleton hk ho h
  refine ⟨I ∩ O,interior K,inter_subset_right,interior_subset.trans hd,
    ⟨hi.inter s.opened,⟨h₀ (mem_singleton _),s.zero⟩,isOpen_interior,hc⟩,?_⟩
  intro i q hq
  have hh : (q 1,angular q) ∈ U := hu ⟨hq.2.1.1,hv (interior_subset hq.2.2)⟩
  simpa only [mem_ofPred_eq,point_eq hq.1] using (mem_iInter.mp hh i)

end Adjust

end Continuation

end NullPenrose.ShearedFit.RN.Pulse.Development
