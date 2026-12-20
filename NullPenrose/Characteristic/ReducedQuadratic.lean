module

public import NullPenrose.Characteristic.ReducedDegree

/-!
# The quadratic bound on first derivative degree for every gauge source
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData

namespace Degree

variable {dG : ℝ → Index → Mat} {dA : ℝ → Mat}
    (hg : ∀ k i j, LinearAlong (fun t => dG t k i j))
    (ha : ∀ i j, LinearAlong (fun t => dA t i j))
    (G I : Mat) (p A : Coord) (B : GaugeData)

include hg in
lemma inverse (x i j : Index) :
    LinearAlong (fun t => dInv I (dG t) x i j) := by
  simp only [dInv, Matrix.neg_apply, Matrix.mul_apply]
  exact (LinearAlong.sum fun k =>
    (LinearAlong.sum fun l => (hg x l k).smul (I i l)).mul_const (I k j)).neg

include hg in
lemma connection (k i j : Index) : LinearAlong (fun t => gamma I (dG t) k i j) := by
  simp only [gamma, Matrix.of_apply]
  exact (LinearAlong.sum fun l =>
    (((hg i l j).add (hg j l i)).sub (hg l i j)).smul (I k l)).div 2

include hg in
lemma connectionVariation (x k i j : Index) :
    QuadraticAlong (fun t => gamma (dInv I (dG t) x) (dG t) k i j) := by
  simp only [gamma, Matrix.of_apply]
  exact (QuadraticAlong.sum fun l => (inverse hg I x k l).mul
    (((hg i l j).add (hg j l i)).sub (hg l i j))).div 2

include hg in
lemma ricci (i j : Index) : QuadraticAlong (fun t => ricciFirst I (dG t) i j) := by
  simp only [ricciFirst, quadratic, Matrix.of_apply, RadialChart.contraction]
  exact ((QuadraticAlong.sum fun k => connectionVariation hg I k k i j).sub
    (QuadraticAlong.sum fun k => connectionVariation hg I j k k i)).add
    (QuadraticAlong.sum fun k =>
      ((connection hg I k i j).mul (LinearAlong.sum fun l => connection hg I l l k)).sub
        (QuadraticAlong.sum fun l => (connection hg I k j l).mul (connection hg I l i k)))

include ha in
lemma field (i j : Index) :
    LinearAlong (fun t => (dA t - (dA t)ᵀ) i j) :=
  (ha i j).sub (ha j i)

lemma stress {F : ℝ → Mat} (hf : ∀ i j, LinearAlong (fun t => F t i j)) (i j : Index) :
    QuadraticAlong (fun t => stressFirst G I (F t) i j) := by
  have hFI (i j : Index) : LinearAlong (fun t => (F t * I) i j) := by
    simp only [Matrix.mul_apply]
    exact LinearAlong.sum fun l => (hf i l).mul_const _
  have hIFI (i j : Index) : LinearAlong (fun t => (I * F t * Iᵀ) i j) := by
    simp only [Matrix.mul_apply]
    exact LinearAlong.sum fun k =>
      (LinearAlong.sum fun l => (hf l k).smul _).mul_const _
  have hFIF (i j : Index) : QuadraticAlong (fun t => (F t * I * (F t)ᵀ) i j) := by
    change QuadraticAlong (fun t => ∑ k, (F t * I) i k * F t j k)
    exact QuadraticAlong.sum fun k => (hFI i k).mul (hf j k)
  simp only [stressFirst, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  exact ((hFIF i j).sub (((QuadraticAlong.sum fun k => QuadraticAlong.sum fun l =>
    (hf k l).mul (hIFI k l)).div 4).mul_const _)).smul _

include hg ha in
lemma maxwell (i : Index) :
    QuadraticAlong (fun t => maxwellFirst I (dG t) (dA t - (dA t)ᵀ) i) := by
  unfold maxwellFirst
  exact QuadraticAlong.sum fun x => QuadraticAlong.sum fun y =>
    (QuadraticAlong.sum fun m =>
      ((connection hg I m x y).mul (field ha m i)).add
        ((connection hg I m x i).mul (field ha y m))).smul (I x y)

include hg in
lemma metric (k l i : Index) :
    LinearAlong (fun t => B.Dg p G (dG t) k l i) :=
  (hg k l i).sub (LinearAlong.const _)

include ha in
lemma potential (k l : Index) :
    LinearAlong (fun t => B.Da p A (dA t) k l) :=
  (ha k l).sub (LinearAlong.const _)

include hg in
lemma correctionG (x k l i : Index) :
    LinearAlong (fun t => B.connectionG p G (dG t) x k l i) := by
  unfold connectionG
  exact (LinearAlong.sum fun m =>
    ((LinearAlong.const _).add ((hg x m i).smul _)).add
      ((LinearAlong.const _).add ((hg x l m).smul _))).neg

include ha in
lemma correctionA (x k l : Index) :
    LinearAlong (fun t => B.connectionA p A (dA t) x k l) := by
  unfold connectionA
  exact (LinearAlong.sum fun m =>
    (LinearAlong.const _).add ((ha x m).smul _)).neg

include hg in
lemma wave (i : Index) :
    LinearAlong (fun t => B.waveGauge p G I (dG t) i) := by
  unfold waveGauge
  exact (LinearAlong.sum fun k => LinearAlong.sum fun l =>
    ((metric hg G p B k l i).sub ((metric hg G p B i k l).div 2)).smul _).sub
      (LinearAlong.const _)

include hg in
lemma cov (x i : Index) :
    QuadraticAlong (fun t => B.covFirst p G I (dG t) x i) := by
  unfold covFirst waveFirst
  exact ((QuadraticAlong.sum fun k => QuadraticAlong.sum fun l =>
    ((inverse hg I x k l).mul
      ((metric hg G p B k l i).sub ((metric hg G p B i k l).div 2))).add
      (((correctionG hg G p B x k l i).sub
        ((correctionG hg G p B x i k l).div 2)).quadratic.smul _)).sub
          (LinearAlong.const _).quadratic).sub (QuadraticAlong.sum fun k =>
            (connection hg I k x i).mul (wave hg G I p B k))

include hg ha in
lemma scalar (x : Index) :
    QuadraticAlong (fun t => B.lorenzFirst p I A (dG t) (dA t) x) := by
  unfold lorenzFirst
  exact (QuadraticAlong.sum fun k => QuadraticAlong.sum fun l =>
    ((inverse hg I x k l).mul (potential ha p A B k l)).add
      ((correctionA ha p A B x k l).quadratic.smul _)).sub
        (LinearAlong.const _).quadratic

include hg ha in
lemma einstein (ν : ℝ) (i j : Index) :
    QuadraticAlong (fun t => B.rhsG ν p G I A (dG t) (dA t) i j) := by
  unfold rhsG
  exact (((((ricci hg I i j).add (LinearAlong.const _).quadratic).sub
    (stress G I (F := fun t => dA t - (dA t)ᵀ) (field ha) i j)).smul _).sub
      (cov hg G I p B i j)).sub (cov hg G I p B j i)

end Degree

variable (B : GaugeData) (p : Coord) (G I : Mat) (A : Coord)
  (dG eG : Index → Mat) (dA eA : Mat)

/-- Degree at most two on any affine line in the joint first derivative variables. -/
theorem rhsG_quadratic (ν : ℝ) (i j : Index) :
    QuadraticAlong (fun t => B.rhsG ν p G I A (dG + t • eG) (dA + t • eA) i j) :=
  Degree.einstein (dG := fun t => dG + t • eG) (dA := fun t => dA + t • eA)
    (fun _ _ _ => LinearAlong.line _ _) (fun _ _ => LinearAlong.line _ _) G I p A B ν i j

theorem rhsA_quadratic (i : Index) :
    QuadraticAlong (fun t => B.rhsA p G I A (dG + t • eG) (dA + t • eA) i) := by
  have hg (x i j : Index) : LinearAlong (fun t => (dG + t • eG) x i j) :=
    LinearAlong.line _ _
  have ha (i j : Index) : LinearAlong (fun t => (dA + t • eA) i j) :=
    LinearAlong.line _ _
  exact (Degree.maxwell (dG := fun t => dG + t • eG) (dA := fun t => dA + t • eA)
    hg ha I i).sub (Degree.scalar (dG := fun t => dG + t • eG) (dA := fun t => dA + t • eA)
      hg ha I p A B i)

end GaugeData

end NullPenrose.ShearedFit.RN.Pulse.Development
