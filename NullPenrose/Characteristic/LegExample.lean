module

public import NullPenrose.Characteristic.LegPropagation

/-!
# A nondegenerate null leg with unequal positive-weight jets
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

namespace Example

/-- Both metrics are flat. The transverse component changes by an affine
function of `u = x¹`, and the null normalizations agree on `u = 0`. -/
def metric (b : ℝ) (p : Coord) : Mat := metricTable (b * p 1) 1

def potential (p : Coord) (i : Index) : ℝ := if i = 2 then p 1 else 0

def background : GaugeData where
  D := 0
  h := 0
  ψ := 0
  hD := fun _ _ _ => contDiff_const
  hh := contDiff_const
  hψ := contDiff_const

lemma smooth (b : ℝ) : matrixSmooth (metric b) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [metric, metricTable] <;> fun_prop

lemma symmetric (b : ℝ) (p : Coord) : (metric b p).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [metric, metricTable]

lemma potential_smooth : ContDiff ℝ ∞ potential := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i = 2 <;> simp [potential, hi] <;> fun_prop

lemma block (b : ℝ) (p : Coord) (hp : p 1 = 0) : NullBlock 1 0 (metric b p) := by
  refine ⟨by decide,?_,symmetric b p,?_,?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, metric, metricTable_det]; norm_num
  · intro i; fin_cases i <;> simp [metric, metricTable, hp]
  intro i; fin_cases i <;> simp [metric, metricTable]

lemma derivative (b : ℝ) (p : Coord) (k i j : Index) :
    pdM (metric b) p k i j = if k = 1 ∧ i = 1 ∧ j = 1 then -b else 0 := by
  have hd : pd k (fun z => -(b * z 1)) p = -(b * Component.unit 1 k) := by
    rw [← Component.pd_coordinate p]
    exact (((Directional.of_smooth (f := fun z => z 1) (by fun_prop) k (p := p)).const_mul b).neg).deriv
  fin_cases i <;> fin_cases j <;> simp [pdM, metric, metricTable, Profile.constant_derivative, hd]
  fin_cases k <;> simp [Component.unit]

lemma dpotential (p : Coord) (k i : Index) :
    pdA potential p k i = if k = 1 ∧ i = 2 then 1 else 0 := by
  by_cases hi : i = 2
  · simp [pdA, potential, hi, Component.pd_coordinate, Component.unit, eq_comm]
  simp [pdA, potential, hi, Profile.constant_derivative]

lemma connection (b : ℝ) (p : Coord) (k i j : Index) :
    christoffel (metric b) p k i j =
      if k = 0 ∧ i = 1 ∧ j = 1 then b / 2 else 0 := by
  change gamma (metric b p)⁻¹ (pdM (metric b) p) k i j = _
  have he : (metric b p)⁻¹ = dualTable (b * p 1) 1 := metricTable_inv one_ne_zero
  simp only [gamma, Matrix.of_apply, Fin.sum_univ_four, derivative, he]
  by_cases hi : i = 1 <;> by_cases hj : j = 1 <;>
    simp [hi, hj]
  fin_cases k <;> simp [dualTable]

lemma flat (b : ℝ) (p : Coord) : ricci (metric b) p = 0 := by
  ext i j
  simp only [ricci, Matrix.add_apply, Matrix.sub_apply, RadialChart.divergence, Matrix.of_apply,
    RadialChart.gradient, RadialChart.contraction, quadratic, connection,
    Profile.constant_derivative, Fin.sum_univ_four]
  simp

lemma metric_gauge (b : ℝ) : background.C (metric b) = 0 := by
  funext p i
  have he : (metric b p)⁻¹ = dualTable (b * p 1) 1 := metricTable_inv one_ne_zero
  simp [C, waveGauge, Dg, background, Fin.sum_univ_four, derivative, he, dualTable]

lemma scalar_gauge (b : ℝ) : background.Υ (metric b) potential = 0 := by
  funext p
  have he : (metric b p)⁻¹ = dualTable (b * p 1) 1 := metricTable_inv one_ne_zero
  simp [Υ, lorenzGauge, Da, background, Fin.sum_univ_four, dpotential, he, dualTable]

lemma prescribed (p : Coord) (hp : p 1 = 0) :
    Prescription 1 0 background (metric 1) potential p := by
  have h : BlockJet 1 0 (metric 1 p) (pdM (metric 1) p) :=
    blockJet (smooth 1) (symmetric 1) (fun z (hz : z ∈ {q : Coord | q 1 = 0}) =>
      block 1 z hz) hp (through_plane 1 hp)
  have hf : ProductFrame 1 0 background p := by simp [ProductFrame, background]
  have ha : pdM (metric 1) p 1 0 0 = 0 := by simp [derivative]
  refine ⟨h.toNullBlock,hf,ha,(sources_iff h hf ha _ _).mpr ?_⟩
  change background.C (metric 1) p = 0 ∧ background.Υ (metric 1) potential p = 0
  rw [metric_gauge, scalar_gauge]; exact ⟨rfl,rfl⟩

lemma field (p : Coord) (i j : Index) :
    exterior potential p i j =
      (if i = 1 ∧ j = 2 then 1 else 0) - (if j = 1 ∧ i = 2 then 1 else 0) := by
  rw [exterior_eq, Matrix.sub_apply, Matrix.transpose_apply, dpotential, dpotential]

lemma stress_tensor (p : Coord) (i j : Index) :
    stress (metric 1 p) (exterior potential p) i j =
      if i = 1 ∧ j = 1 then 2 else 0 := by
  have he : (metric 1 p)⁻¹ = dualTable (1 * p 1) 1 := metricTable_inv one_ne_zero
  simp only [stress, raised, he, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, field]
  simp [dualTable]
  split_ifs <;> simp_all

lemma constrained (p : Coord) : Constraints 1 0 (metric 1) potential 0 p := by
  constructor
  · simp [EinsteinResidual, flat, stress_tensor]
  · intro i _
    simp [EinsteinResidual, flat, stress_tensor]
  · apply trace_zero
    intro i hi j _
    simp [EinsteinResidual, flat, stress_tensor, (mem_screen.mp hi).1]
  simp [current4, field, connection, Profile.constant_derivative]

lemma reduced (p : Coord) :
    ReducedAt (metric 0) (exterior 0) 0 (background.C (metric 0)) (background.Υ (metric 0) 0) p := by
  have ha : pdA 0 = 0 := by
    funext z
    ext i j
    simp [pdA, Profile.constant_derivative]
  have hf : exterior 0 = 0 := by funext z; simp [exterior_eq, ha]
  have hu : background.Υ (metric 0) 0 = 0 := by
    funext z
    simp [Υ, lorenzGauge, Da, background, ha]
  rw [metric_gauge, hu, hf]
  constructor
  · intro i j
    simp [flat, stress, covDeriv, Profile.constant_derivative]
  intro i
  simp [current4, Profile.constant_derivative]
  exact Profile.constant_derivative p i 0

/-- The angular metric is positive definite and the full metric is
invertible on the complete plane. The target has nonzero transverse
Maxwell stress and a distinct transverse metric derivative. -/
theorem unequal_jets :
    (∀ z ∈ {p : Coord | p 1 = 0}, background.C (metric 0) z = 0 ∧
      background.Υ (metric 0) 0 z = 0) ∧
    (∀ p, pdM (metric 0) p 1 1 1 ≠ pdM (metric 1) p 1 1 1 ∧
      stress (metric 1 p) (exterior potential p) 1 1 = 2) := by
  refine ⟨?_,fun p => by norm_num [derivative, stress_tensor]⟩
  apply propagate (smooth 0) (smooth 1) (symmetric 0) (symmetric 1)
    (a := 0) (B := background) contDiff_const potential_smooth
    (fun z hz => through_plane 1 hz) (v := 0) _ (fun z hz => prescribed z hz)
    (fun z _ => constrained z) _ _ _ _ (fun z _ => reduced z)
  · intro z _ _
    rw [metric_gauge]; rfl
  · intro z hz t _
    change update z 0 t 1 = 0
    rw [update_of_ne (by decide : (1:Index) ≠ 0)]; exact hz
  · intro z hz
    have h : z 1 = 0 := hz
    simp [metric, h]
  · intro z hz
    have h : z 1 = 0 := hz
    funext i
    simp [potential, h]
  · intro z _ i _
    simp [derivative]
  · intro z _
    rw [dpotential]
    simp [pdA, Profile.constant_derivative]

end Example

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
