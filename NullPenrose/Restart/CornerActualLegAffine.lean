module

public import NullPenrose.Restart.CornerActualLegGraph
public import NullPenrose.Characteristic.LegFrame

/-!
# Affineness of the reversed generators and the lower connection in graph coordinates
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph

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

variable {g : Spacetime → Mat} {p : Spacetime} {b κ : Plane → ℝ}
    {z : Parameters} {x : Plane}

theorem block_jet (hr : Gauge.Regular g p) (hp : p 1 = 0)
    (h : ∀ᶠ q in 𝓝 p, q 1 = 0 → NullBlock 1 0 (g q)) :
    BlockJet 1 0 (g p) (pdM g p) := by
  have hu (i : Index) : Tendsto (update p i) (𝓝 (p i)) (𝓝 p) := by
    simpa using (hasDerivAt_update p i (p i)).continuousAt.tendsto
  have ht (i : Index) (hi : i ≠ 1) :
      ∀ᶠ t in 𝓝 (p i), NullBlock 1 0 (g (update p i t)) :=
    ((hu i).eventually h).mono fun _ he => he (by rw [update_of_ne hi.symm,hp])
  refine ⟨h.self_of_nhds hp,?_,?_,?_⟩
  · intro i
    ext j k
    exact Filter.EventuallyEq.deriv_eq (((hu i).eventually hr.symm).mono fun _ he =>
      congrFun (congrFun he j) k)
  · intro i hi j
    have he : (fun t => g (update p i t) 1 j) =ᶠ[𝓝 (p i)]
        (fun _ => if j = 0 then (-1:ℝ) else 0) :=
      (ht i hi).mono fun _ hq => hq.transverse j
    exact he.deriv_eq.trans (deriv_const _ _)
  · intro i hi j
    have he : (fun t => g (update p i t) 0 j) =ᶠ[𝓝 (p i)]
        (fun _ => if j = 1 then (-1:ℝ) else 0) :=
      (ht i hi).mono fun _ hq => hq.generator j
    exact he.deriv_eq.trans (deriv_const _ _)

theorem transport_basis (hr : Gauge.Regular g p) (i j : Index) :
    transport g p (e i) (e j) = (g p)⁻¹ *ᵥ fun k =>
      (pdM g p i k j + pdM g p j k i - pdM g p k i j) / 2 := by
  funext l
  simp [transport_apply,e,Pi.single_apply,ite_mul,mul_ite,← Gauge.gamma_eq hr,
    RadialChart.christoffel,pdM,mulVec,dotProduct,mul_div_assoc,Finset.sum_div]

theorem transport_smul_left (g : Spacetime → Mat) (p : Spacetime) (a : ℝ)
    (v w : Spacetime) : transport g p (a • v) w = a • transport g p v w := by
  funext i
  simp [transport_apply,Finset.mul_sum,mul_assoc]

theorem transport_smul_right (g : Spacetime → Mat) (p : Spacetime) (a : ℝ)
    (v w : Spacetime) : transport g p v (a • w) = a • transport g p v w :=
  Matrix.mulVec_smul _ _ _

theorem transport_add_left (g : Spacetime → Mat) (p : Spacetime) (u v w : Spacetime) :
    transport g p (u + v) w = transport g p u w + transport g p v w := by
  funext i
  simp [transport_apply,add_mul,Finset.sum_add_distrib]

theorem transport_zero (hr : Gauge.Regular g p) (h : BlockJet 1 0 (g p) (pdM g p))
    (ha : pdM g p 1 0 0 = 0) : transport g p (e 0) (e 0) = 0 := by
  have hh (k : Index) : pdM g p k 0 0 = 0 := by
    by_cases hk : k = 1
    · rwa [hk]
    exact h.along_v k hk 0
  have hz (i : Index) : pdM g p 0 i 0 = 0 :=
    ((h.symmetric 0).apply 0 i).trans (h.along_v 0 (by decide) _)
  rw [transport_basis hr]
  simp [hh,hz]
  exact Matrix.mulVec_zero _

theorem affine (hb : ContDiffAt ℝ ∞ b z.2) (hk : ContDiffAt ℝ ∞ κ z.2)
    (hr : Gauge.Regular g (point b κ z))
    (h : BlockJet 1 0 (g (point b κ z)) (pdM g (point b κ z)))
    (ha : pdM g (point b κ z) 1 0 0 = 0) :
    HasDerivAt (fun t => (leg g b κ).tangent (t,z.2))
      (-transport g (point b κ z) ((leg g b κ).tangent z) ((leg g b κ).tangent z)) z.1 := by
  rw [tangent hb hk,transport_smul_left,transport_smul_right,transport_zero hr h ha,
    smul_zero,smul_zero,neg_zero]
  exact (hasDerivAt_const _ ((-κ z.2) • e 0)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => tangent (z := (t,z.2)) hb hk)

theorem corner (hb : ContDiffAt ℝ ∞ b x) (hk : ContDiffAt ℝ ∞ κ x) (hc : 0 < κ x)
    (hg : Gauge.SmoothAt g (point b κ (0,x)))
    (hr : Gauge.Regular g (point b κ (0,x)))
    (h : ∀ᶠ q in 𝓝 (point b κ (0,x)), q 1 = 0 → NullBlock 1 0 (g q))
    (ha : pdM g (point b κ (0,x)) 1 0 0 = 0) : (leg g b κ).Corner g x := by
  have hJ := block_jet hr (show point b κ (0,x) 1 = 0 by rfl) h
  have ht : Tendsto (fun t => point b κ (t,x)) (𝓝 0) (𝓝 (point b κ (0,x))) :=
    (LegJet.along (point_smooth (z := (0,x)) hb hk)).continuousAt.tendsto
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), (leg g b κ).Adapted g (t,x) :=
    (ht.eventually h).mono fun t ht => adapted (z := (t,x)) hb hk hc (ht rfl)
  exact ⟨smooth (z := (0,x)) hb hk hc hg hJ.unit,hr,affine hb hk hr hJ ha,
    hs.mono fun _ ht => ht.opposite.null,hs.mono fun _ ht => ht.normalized,
    fun w => hs.mono fun _ ht => ht.opposite.orthogonal w⟩


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph
