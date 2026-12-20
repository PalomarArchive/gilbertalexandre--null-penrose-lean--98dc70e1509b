module

public import NullPenrose.Uniformization.BondiTiltedLapse

/-!
# A pointwise orthonormal frame for the luminosity metric

The two unit vectors are orthogonal in the physical angular metric.
The ambient normal completes their dual system. In particular the
trace of the differential of a vector field can be evaluated with
this pair, even though divergence uses the round area form.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.ShearedFit.Horizon.Gaussian
open Luminosity Ambient NullPenrose.Potential.Schauder

namespace SachsGraph

structure Dyad (x : Sph) (g : End3) (u v : V3) : Prop where
  kernel : g (pt x) = 0
  symmetric : ∀ b c, g b ⬝ᵥ c = g c ⬝ᵥ b
  hu : u ⬝ᵥ pt x = 0
  hv : v ⬝ᵥ pt x = 0
  huu : g u ⬝ᵥ u = 1
  hvv : g v ⬝ᵥ v = 1
  hvu : g v ⬝ᵥ u = 0

lemma dot_flip {a b : V3} (ha : a ⬝ᵥ b = 0) : b ⬝ᵥ a = 0 :=
  (dotProduct_comm _ _).trans ha

namespace Dyad

variable {x : Sph} {g : End3} {u v : V3} (F : Dyad x g u v)
include F

lemma huv : g u ⬝ᵥ v = 0 := (F.symmetric u v).trans F.hvu

lemma tangent (b : V3) : g b ⬝ᵥ pt x = 0 := by
  rw [F.symmetric, F.kernel, zero_dotProduct]

lemma decomp (b : V3) :
    b = (g u ⬝ᵥ b) • u + (g v ⬝ᵥ b) • v + (pt x ⬝ᵥ b) • pt x := by
  let L : V3 →ₗ[ℝ] V3 := {
    toFun := fun p => p 0 • u + p 1 • v + p 2 • pt x
    map_add' := by intros; simp only [Pi.add_apply,add_smul]; abel
    map_smul' := by intros; simp only [Pi.smul_apply,smul_add,smul_smul]; rfl
  }
  let J := fun b : V3 => ![g u ⬝ᵥ b, g v ⬝ᵥ b, pt x ⬝ᵥ b]
  have hi : Function.LeftInverse J L := by
    intro p
    ext i
    change (![g u ⬝ᵥ (p 0 • u + p 1 • v + p 2 • pt x),
      g v ⬝ᵥ (p 0 • u + p 1 • v + p 2 • pt x),
      pt x ⬝ᵥ (p 0 • u + p 1 • v + p 2 • pt x)] : V3) i = _
    fin_cases i <;> simp [dotProduct_add,dotProduct_smul,F.huu,F.hvv,F.huv,F.hvu,
      F.tangent,dot_flip F.hu,dot_flip F.hv,pt_dot_self]
  obtain ⟨p,rfl⟩ := LinearMap.surjective_of_injective hi.injective b
  exact congrArg L (hi p).symm

lemma expand {b : V3} (hb : b ⬝ᵥ pt x = 0) :
    b = (g u ⬝ᵥ b) • u + (g v ⬝ᵥ b) • v := by
  simpa only [dot_flip hb,zero_smul,add_zero] using F.decomp b

lemma trace (A : End3) : trace3 A =
    A u ⬝ᵥ g u + A v ⬝ᵥ g v + A (pt x) ⬝ᵥ pt x := by
  have hi (i : Fin 3) : A (Pi.single i 1) i =
      A u i * g u i + A v i * g v i + A (pt x) i * pt x i := by
    conv_lhs => rw [F.decomp (Pi.single i 1)]
    simp only [dotProduct_single_one,map_add,map_smul,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,mul_comm]
  simp only [trace3_apply,hi,Finset.sum_add_distrib,dotProduct]

lemma trace_tangent (A : End3) :
    tangentialTrace (pt x) A = A u ⬝ᵥ g u + A v ⬝ᵥ g v := by
  rw [tangentialTrace,F.trace]
  simp only [ContinuousLinearMap.comp_apply,project_self,project_eq (dot_flip F.hu),
    project_eq (dot_flip F.hv),map_zero,zero_dotProduct,add_zero]

lemma div (U : V3 → V3) : Rest.divergence U (pt x) =
    fderiv ℝ U (pt x) u ⬝ᵥ g u + fderiv ℝ U (pt x) v ⬝ᵥ g v :=
  F.trace_tangent _

lemma delta (i j : Fin 3) : (if i = j then (1:ℝ) else 0) =
    g u i * u j + g v i * v j + pt x i * pt x j := by
  have h := congrFun (F.decomp (Pi.single i 1)) j
  simpa only [dotProduct_single_one,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Pi.single_apply,eq_comm] using h

lemma diagonal (A : Fin 3 → V3) :
    ∑ i, A i i = (∑ i, u i * (A i ⬝ᵥ g u)) + (∑ i, v i * (A i ⬝ᵥ g v)) +
      ∑ i, pt x i * (A i ⬝ᵥ pt x) := by
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : Pi.single i (1:ℝ) = u i • g u + v i • g v + pt x i • pt x := by
    ext j
    simp only [Pi.single_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [F.delta j i]
    ring
  rw [← dotProduct_single_one (A i) i,hd,dotProduct_add,dotProduct_add,
    dotProduct_smul,dotProduct_smul,dotProduct_smul]
  rfl

lemma dual (a : V3) :
    a = (a ⬝ᵥ u) • g u + (a ⬝ᵥ v) • g v + (a ⬝ᵥ pt x) • pt x := by
  ext i
  rw [← dotProduct_single_one a i]
  conv_lhs => rw [F.decomp (Pi.single i 1)]
  simp only [dotProduct_single_one,dotProduct_add,dotProduct_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,mul_comm]

lemma raised {B : End3} (hB : Riemannian x B) (hg : g = angular (pt x) B)
    {a : V3} (ha : a ⬝ᵥ pt x = 0) :
    reciprocal B a = (a ⬝ᵥ u) • u + (a ⬝ᵥ v) • v := by
  rw [F.expand (hB.dual_tangent ha), F.symmetric u, F.symmetric v, hg, hB.inverse ha]

lemma as_pair {q : V3 → End3} {r : ℝ} (hr : 0 < r)
    (hq : q (pt x) = r^2 • g) :
    Surface.Pair q (pt x) (r⁻¹ • u) (r⁻¹ • v) := by
  constructor <;> simp only [hq,smul_apply,map_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,F.hu,F.hv,F.huu,F.hvv,F.hvu,mul_zero] <;> field_simp

end Dyad

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
