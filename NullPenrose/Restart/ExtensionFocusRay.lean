module

public import NullPenrose.Restart.ExtensionFocusAlgebra
public import NullPenrose.Restart.ExtensionMomentumFrame

/-!
# Raychaudhuri on a characteristic leg

The derivative transverse to the leg in the contracted Christoffel
divergence reduces to a tangential derivative of the inaffinity. The
one-sided tangential derivative suffices at a truncated endpoint.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData GaugeData.Leg

namespace ExtensionFocus

set_option maxHeartbeats 500000

variable {u v i j : Index} {G : Mat} {H : Index → Mat}
  {g : Coord → Mat} {p : Coord} {Ω : Set Coord} {f : Coord → ℝ}

/-- Affine data on either coordinate leg. -/
structure Axis (u v : Index) (g : Coord → Mat) (Ω : Set Coord) : Prop where
  smooth : matrixSmooth g
  through : ∀ q ∈ Ω, Through u Ω q
  jet : ∀ q ∈ Ω, BlockJet u v (g q) (pdM g q)
  affine : ∀ q ∈ Ω, pdM g q u v v = 0

theorem axis (H : ExtensionMomentum.Frame g Ω) : Axis 0 1 g Ω :=
  ⟨H.smooth,H.through,fun _ => H.jet,H.affine⟩

def outgoing (u v : Index) (g : Coord → Mat) (p : Coord) :=
  Leg.expansion u v (g p) (pdM g p) v

namespace Axis
variable (A : Axis u v g Ω) (hp : p ∈ Ω)
include A hp

lemma tangent (k : Index) (hk : k ≠ u) :
    pd k (fun z => christoffel g z k v v) p = 0 := by
  have hd := gamma_directional A.smooth (A.jet p hp).unit k k v v
  exact hd.pd_eq.trans ((A.through p hp).constant hk hd
    (c := 0) (fun z hz => tangent_affine (A.jet z hz) (A.affine z hz) k) hp)

lemma normal : pd u (fun z => christoffel g z u v v) p = 0 := by
  have L := A.jet p hp
  have h : pd v (fun z => pdM g z u v v) p = 0 := by
    have hd := Directional.of_smooth (p := p) (pdM_smooth A.smooth u v v) v
    exact (A.through p hp).constant L.distinct.symm hd (c := 0) (fun z hz => A.affine z hz) hp
  rw [normal_derivative A.smooth L.toNullBlock,mixed_eq A.smooth,h]
  simp only [tangent_affine L (A.affine p hp),mul_zero,Finset.sum_const_zero]
  ring

theorem divergence : RadialChart.divergence (christoffel g) p v v = 0 := by
  rw [RadialChart.divergence,Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k = u
  · subst k
    exact A.normal hp
  exact A.tangent hp k h

lemma outgoing_directional :
    Directional p v (outgoing u v g) (pd v (outgoing u v g) p) := by
  have L := A.jet p hp
  have hs : Gauge.Ctwo g p := fun i j => (A.smooth i j).contDiffAt.of_le (by simp)
  have ht (i j : Index) :
      Directional p v (fun z => form (pdM g z) v i j) (pd v (fun z => pdM g z v i j) p / 2) :=
    (Directional.of_smooth (pdM_smooth A.smooth v i j) v).div_const 2
  have hd := dir_sum (screen u v) fun i _ => dir_sum (screen u v) fun j _ =>
    (inverse_pd hs L.unit v i j).mul (ht i j)
  have he : outgoing u v g = (fun z => angularTrace u v (g z) (form (pdM g z) v)) :=
    funext fun z => (trace_form _ _ _ _ _).symm
  rw [he]
  exact hd.pd_eq.symm ▸ hd

theorem gradient : RadialChart.gradient (christoffel g) p v v =
    pd v (outgoing u v g) p := by
  have hd := Directional.sum (fun k => gamma_directional A.smooth (A.jet p hp).unit v k k v)
  exact hd.pd_eq.trans ((A.through p hp).equal (A.jet p hp).distinct.symm hd
    (A.outgoing_directional hp) (fun z hz => (A.jet z hz).ctrace_v) hp)

theorem raychaudhuri :
    ricci g p v v = -pd v (outgoing u v g) p - opticalSquare u v (g p) (pdM g p) := by
  rw [ricci,Matrix.add_apply,Matrix.sub_apply,A.divergence hp,A.gradient hp]
  have h : christoffel g p = gamma (g p)⁻¹ (pdM g p) := rfl
  rw [h,affine_quadratic (A.jet p hp) (A.affine p hp)]
  ring

end Axis

lemma null_stress (L : NullBlock u v G) (F : Mat) (hf : F v v = 0) :
    stress G F v v = 2 * angularTrace u v G (fun i j => F v i * F v j) := by
  simp only [stress, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, field_pair L,
    L.generator, ite_eq_right L.distinct.symm, hf]
  ring

lemma exterior_diagonal (a : Coord → Coord) (p : Coord) (i : Index) : exterior a p i i = 0 := by
  simp [exterior]

theorem Axis.einstein (A : Axis u v g Ω) (hp : p ∈ Ω)
    (a : Coord → Coord) (ν : ℝ) :
    EinsteinResidual g a ν p v v = -pd v (outgoing u v g) p -
      opticalSquare u v (g p) (pdM g p) - stress (g p) (exterior a p) v v := by
  have L := A.jet p hp
  rw [EinsteinResidual,A.raychaudhuri hp,L.generator,ite_eq_right L.distinct.symm,mul_zero,add_zero]

end ExtensionFocus

end NullPenrose.ShearedFit.RN.Pulse.Development
