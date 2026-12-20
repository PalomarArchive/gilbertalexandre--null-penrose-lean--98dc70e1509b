module

public import NullPenrose.Restart.RadialRicci

/-!
# Null directions, future cone and the two second fundamental forms
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.RadialChart

noncomputable section

open Matrix Function Set Filter Topology
open scoped ContDiff


def pair (g : Mat) (v w : Point) : ℝ := v ⬝ᵥ (g *ᵥ w)

/-- The affinely parametrized generator ∂s. -/
def generator : Point := ![1,0,0,0]

/-- Second null normal ∂y − A ∂s / 2. -/
def transverse (a : ℝ) : Point := ![-a/2,1,0,0]

def observer (a : ℝ) : Point := generator + transverse a

def Future (g : Mat) (a : ℝ) (v : Point) : Prop :=
  pair g v v ≤ 0 ∧ pair g (observer a) v ≤ 0

def radialPart (a : ℝ) (v : Point) := v 0 + a / 2 * v 1

theorem metric_pair (a h : ℝ) (v w : Point) :
    pair (metricTable a h) v w =
      -(v 0 * w 1 + v 1 * w 0 + a * v 1 * w 1) + h * (v 2*w 2 + v 3*w 3) := by
  simp [pair,dotProduct,mulVec,metricTable,Fin.sum_univ_four]
  ring

theorem null_both (a h : ℝ) :
    pair (metricTable a h) generator generator = 0 ∧
    pair (metricTable a h) (transverse a) (transverse a) = 0 ∧
    pair (metricTable a h) generator (transverse a) = -1 ∧
    pair (metricTable a h) (observer a) (observer a) = -2 := by
  simp [metric_pair,observer,generator,transverse]
  ring

theorem future_components {a h : ℝ} {v : Point} (hp : 0 < h)
    (hf : Future (metricTable a h) a v) : 0 ≤ radialPart a v ∧ 0 ≤ v 1 := by
  obtain ⟨hn,ht⟩ := hf
  rw [metric_pair] at hn
  have hw : 0 ≤ h * (v 2*v 2 + v 3*v 3) :=
    mul_nonneg hp.le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have hm : 0 ≤ radialPart a v * v 1 := by unfold radialPart; nlinarith only [hw,hn]
  have hs : 0 ≤ radialPart a v + v 1 := by
    simp [metric_pair,observer,generator,transverse] at ht
    unfold radialPart
    linarith only [ht]
  constructor
  · by_contra! hx
    have h : 0 < v 1 := by linarith only [hs,hx]
    exact (mul_neg_of_neg_of_pos hx h).not_ge hm
  · by_contra! hx
    have h : 0 < radialPart a v := by linarith only [hs,hx]
    exact (mul_neg_of_pos_of_neg h hx).not_ge hm


def covariant (g : Point → Mat) (N : Point → Point) (p : Point) (i : Index) : Point :=
  fun k => pd i (fun q => N q k) p + ∑ j, christoffel g p k i j * N p j

def second (g : Point → Mat) (N : Point → Point) (p : Point) : Mat :=
  Matrix.of fun i j => ∑ k, g p k j * covariant g N p i k

/-- Trace over the angular coordinates, with the inverse angular
metric obtained by restricting the inverse of the block metric. -/
def expansion (g : Point → Mat) (N : Point → Point) (p : Point) :=
  ∑ i ∈ ({2,3} : Finset Index), ∑ j ∈ ({2,3} : Finset Index),
    (g p)⁻¹ i j * second g N p i j

def outgoing : Point → Point := fun _ => generator

namespace Profile

variable (P : Profile)

def inward (p : Point) := transverse (P.a (p 0))

theorem affine (p : Point) : covariant P.metric outgoing p 0 = 0 := by
  ext i
  fin_cases i <;>
    simp [covariant,P.connection,gammaTable,pd,outgoing,generator,Fin.sum_univ_four]

theorem outgoing_derivative (p : Point) (i : Index) (hi : i ∈ ({2,3} : Finset Index)) :
    covariant P.metric outgoing p i = P.w (p 0) • Pi.single i (1:ℝ) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  ext k
  rcases hi with rfl | rfl <;> fin_cases k <;>
    simp [covariant,P.connection,gammaTable,pd,outgoing,generator,Fin.sum_univ_four]

theorem inward_derivative (p : Point) (i : Index) (hi : i ∈ ({2,3} : Finset Index)) :
    covariant P.metric P.inward p i = (-P.a (p 0)/2*P.w (p 0)) • Pi.single i (1:ℝ) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  ext k
  rcases hi with rfl | rfl <;> fin_cases k <;>
    simp [covariant,P.connection,gammaTable,pd,inward,transverse,Fin.sum_univ_four] <;> ring

theorem torsion (p : Point) (i : Index) (hi : i ∈ ({2,3} : Finset Index)) :
    pair (P.metric p) (covariant P.metric outgoing p i) (P.inward p) = 0 := by
  rw [P.outgoing_derivative p i hi,metric,metric_pair]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> simp [inward,transverse]


lemma umbilic {p : Point} {N : Point → Point} {u : ℝ}
    (h : ∀ i ∈ ({2,3} : Finset Index),
      covariant P.metric N p i = u • Pi.single i (1:ℝ)) :
    (∀ i ∈ ({2,3} : Finset Index), ∀ j, second P.metric N p i j = u * P.metric p i j) ∧
      expansion P.metric N p = 2 * u := by
  have he (i : Index) (hi : i ∈ ({2,3} : Finset Index)) (j : Index) :
      second P.metric N p i j = u * P.metric p i j := by
    rw [second,of_apply,h i hi]
    simp [Pi.single_apply,mul_comm]
  refine ⟨he,?_⟩
  have hp := (P.height_pos p).ne'
  simp only [expansion,P.dual,Finset.sum_insert (by decide : (2:Index) ∉ ({3} : Finset Index)),
    Finset.sum_singleton,he 2 (by decide),he 3 (by decide)]
  simp [dualTable,metric,metricTable]
  field_simp
  ring

theorem outgoing_expansion (p : Point) :
    expansion P.metric outgoing p = 2 * deriv P.r (p 0) / P.r (p 0) := by
  rw [(P.umbilic (P.outgoing_derivative p)).2,w,mul_div_assoc]

theorem inward_expansion (p : Point) :
    expansion P.metric P.inward p = -P.a (p 0) * deriv P.r (p 0) / P.r (p 0) := by
  rw [(P.umbilic (P.inward_derivative p)).2,w]
  ring

end Profile

end

end NullPenrose.ShearedFit.RN.RadialChart
