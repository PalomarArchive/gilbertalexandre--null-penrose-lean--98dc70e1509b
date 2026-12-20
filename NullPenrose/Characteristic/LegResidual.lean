module

public import NullPenrose.Characteristic.LegRicci

/-!
# Gauge errors and the transverse Einstein residual after low matching
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

variable {u v i j : Index} {g g₀ : Coord → Mat} {p : Coord} {Ω : Set Coord}
  {a a₀ : Coord → Coord} {B : GaugeData} {ν : ℝ}

namespace Joined

variable (J : Joined u v g g₀ Ω) (hP : ∀ z ∈ Ω, Prescription u v B g₀ a₀ z)
    (hp : p ∈ Ω)
include J hP hp

lemma comparison :
    Comparison u v B p (g p) (pdM g p) (pdM g₀ p) (a₀ p) (pdA a₀ p) (pdA a₀ p) := by
  have h := (hP p hp).gauge
  rw [← J.same hp] at h
  have M := J.matching p hp
  exact ⟨(hP p hp).product, M.left, h, M.tangent, fun _ _ _ => rfl⟩

lemma tangent_zero (hi : i ≠ u) : B.C g p i = 0 := by
  have h := J.comparison hP hp
  have M := J.matching p hp
  rw [C]
  by_cases hv : i = v
  · rw [hv, h.generator, M.low v M.left.distinct.symm, J.affine p hp, neg_zero]
  rw [h.angular (mem_screen.mpr ⟨hi,hv⟩), M.low i hi, sub_self, neg_zero]

lemma transverse_eq : B.C g p u = -(incoming u v g p - incoming u v g₀ p) := by
  rw [C, (J.comparison hP hp).transverse, incoming_eq, incoming_eq, ← J.same hp]

lemma cov_angular (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    covDeriv g (B.C g) p i j =
      (incoming u v g p - incoming u v g₀ p) * form (pdM g p) v i j := by
  have h := (J.matching p hp).left
  have hd := (J.through p hp).constant (mem_screen.mp hi).1
    (wave_directional B J.smooth h.unit i j) (c := 0)
    (fun z hz => J.tangent_zero hP hz (mem_screen.mp hj).1) hp
  have hs : (∑ k, christoffel g p k i j * B.C g p k) =
      christoffel g p u i j * B.C g p u :=
    Finset.sum_eq_single_of_mem u (Finset.mem_univ u)
      (fun k _ hk => by rw [J.tangent_zero hP hp hk, mul_zero])
  have hc : christoffel g p u i j = form (pdM g p) v i j := h.normal_u hi hj
  rw [covDeriv, hd, hs, hc, J.transverse_eq hP hp]
  ring

lemma reduced_trace (hr : ReducedAt g (exterior a) ν (B.C g) (B.Υ g a) p) :
    angularTrace u v (g p) (EinsteinResidual g a ν p) =
      (incoming u v g p - incoming u v g₀ p) * expansion u v (g p) (pdM g p) v := by
  rw [← trace_form, ← trace_smul]
  refine trace_congr fun i hi j hj => ?_
  rw [EinsteinResidual, hr.einstein, J.cov_angular hP hp hi hj,
    J.cov_angular hP hp hj hi, (J.matching p hp).left.sym_form v j i]
  ring

lemma electric_and_stress (ha : ContDiff ℝ ∞ a) (ha₀ : ContDiff ℝ ∞ a₀)
    (hA : EqOn a a₀ Ω) (he : pdA a p u v = pdA a₀ p u v) :
    B.Υ g a p = 0 ∧ angularTrace u v (g p) (fun i j => stress (g p) (exterior a p) i j) =
      angularTrace u v (g p) (fun i j => stress (g p) (exterior a₀ p) i j) := by
  have ht (k : Index) (hk : k ≠ u) (l : Index) : pdA a p k l = pdA a₀ p k l :=
    (J.through p hp).partial hk (contDiff_pi.mp ha l) (contDiff_pi.mp ha₀ l)
      (fun z hz => congrFun (hA hz) l) hp
  have c := J.comparison hP hp
  have hv := ht v c.leg.distinct.symm u
  have c' : Comparison u v B p (g p) (pdM g p) (pdM g₀ p) (a₀ p) (pdA a p) (pdA a₀ p) :=
    ⟨c.frame, c.leg, c.target, c.metric, ht⟩
  have alt (b : Coord → Coord) (i j : Index) : exterior b p i j = -exterior b p j i := by
    simp only [exterior, Matrix.of_apply, neg_sub]
  constructor
  · rw [Υ, hA hp, c'.scalar, electric, electric, he, hv, sub_self]
  refine trace_stress_eq c.leg.toNullBlock (alt a) (alt a₀) ?_ ?_
  · simp only [exterior_eq, Matrix.sub_apply, Matrix.transpose_apply, he, hv]
  intro i hi j hj
  simp only [exterior_eq, Matrix.sub_apply, Matrix.transpose_apply,
    ht i (mem_screen.mp hi).1, ht j (mem_screen.mp hj).1]

lemma residual_diff (ha : ContDiff ℝ ∞ a) (ha₀ : ContDiff ℝ ∞ a₀)
    (hA : EqOn a a₀ Ω) (he : pdA a p u v = pdA a₀ p u v) :
    angularTrace u v (g p) (EinsteinResidual g a ν p) -
      angularTrace u v (g₀ p) (EinsteinResidual g₀ a₀ ν p) =
      angularTrace u v (g p) (fun i j => ricci g p i j - ricci g₀ p i j) := by
  have hs := (J.electric_and_stress hP hp ha ha₀ hA he).2
  unfold EinsteinResidual
  simp only [← J.same hp]
  rw [trace_sub u v (g p) _ (fun i j => stress (g p) (exterior a p) i j),
    trace_sub u v (g p) _ (fun i j => stress (g p) (exterior a₀ p) i j),
    trace_add u v (g p) (fun i j => ricci g p i j),
    trace_add u v (g p) (fun i j => ricci g₀ p i j),
    trace_sub u v (g p) (fun i j => ricci g p i j) (fun i j => ricci g₀ p i j), hs]
  ring

end Joined

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
