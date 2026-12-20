module

public import NullPenrose.Characteristic.LegTarget

/-!
# The low transverse equations follow from the ordinary target constraints
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

variable {u v i : Index} {B : GaugeData} {p : Coord} {g : Coord → Mat}
    {a : Coord → Coord} {ν : ℝ} {Ω : Set Coord}

section

variable (hg : matrixSmooth g) (hs : ∀ z, (g z).IsSymm)
  (hL : ∀ z ∈ Ω, Prescription u v B g a z) (ht : ∀ z ∈ Ω, Through u Ω z)
  (hp : p ∈ Ω)
include hg hs hL ht hp

lemma target_cov (i j : Index) (hi : i ≠ u) : covDeriv g (B.C g) p i j = 0 := by
  have h := ht p hp
  have he (z : Coord) (hz : z ∈ Ω) := (target_errors hg hs hL hz (ht z hz)).1
  have hd := h.constant hi (wave_directional B hg (hL p hp).block.unit i j)
    (c := 0) (fun z hz => congrFun (he z hz) j) hp
  simp only [covDeriv, hd, he p hp, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]

lemma target_pd (ha : ContDiff ℝ ∞ a) (i : Index) (hi : i ≠ u) : pd i (B.Υ g a) p = 0 :=
  (ht p hp).constant hi (scalar_directional B hg ha (hL p hp).block.unit i)
    (fun z hz => (target_errors hg hs hL hz (ht z hz)).2) hp

theorem target_metric (h : Constraints u v g a ν p) (i : Index) (hi : i ≠ u) :
    ∑ x, ∑ y, (g p)⁻¹ x y * pd x (pd y (fun z => g z v i)) p =
      B.rhsG ν p (g p) (g p)⁻¹ (a p) (pdM g p) (pdA a p) v i := by
  have F := (hL p hp).block
  have hc : EinsteinResidual g a ν p v i = 0 := by
    by_cases hh : i = v
    · rw [hh]; exact h.focus
    · exact h.momentum i (mem_screen.mpr ⟨hi,hh⟩)
  have hj : Gauge.Ctwo g p := fun i j => (hg i j).contDiffAt.of_le (by simp)
  apply (B.einstein_iff ν a hj F.unit F.symm v i).mp
  rw [target_cov hg hs hL ht hp _ _ F.distinct.symm, target_cov hg hs hL ht hp _ _ hi]
  unfold EinsteinResidual at hc
  linarith only [hc]

theorem target_potential (ha : ContDiff ℝ ∞ a) (h : Constraints u v g a ν p) :
    ∑ x, ∑ y, (g p)⁻¹ x y * pd x (pd y (fun z => a z v)) p =
      B.rhsA p (g p) (g p)⁻¹ (a p) (pdM g p) (pdA a p) v := by
  have F := (hL p hp).block
  have hj : Gauge.Ctwo g p := fun i j => (hg i j).contDiffAt.of_le (by simp)
  apply (B.maxwell_iff hj (ha.contDiffAt.of_le (by simp)) F.unit v).mp
  rw [target_pd hg hs hL ht hp ha v F.distinct.symm, h.gauss, neg_zero]

end

lemma scalar_step (F : NullBlock u v (g p)) {f : Coord → ℝ} (hf : ContDiff ℝ ∞ f)
    {r : ℝ} (he : (∑ x, ∑ y, (g p)⁻¹ x y * pd x (pd y f) p) = r) :
    pd v (pd u f) p =
      (angularTrace u v (g p) (fun i j => pd i (pd j f) p) - r) / 2 := by
  rw [F.contract (fun x y => pd x (pd y f) p),
    Directional.commute (hf.contDiffAt.of_le (by simp)) u v] at he
  linarith only [he]

def strip (u v : Index) (L : ℝ) : Set Coord := {p | p u = 0 ∧ p v ∈ Icc 0 L}

lemma through_strip {L : ℝ} (hl : 0 < L) (p : Coord) (hp : p ∈ strip u v L) :
    Through u (strip u v L) p := by
  intro k hk
  by_cases h : k = v
  · subst k
    have he : {t | update p v t ∈ strip u v L} = Icc 0 L := by
      ext t; simp [strip,update_of_ne hk.symm,hp.1]
    rw [he]
    exact uniqueDiffOn_Icc hl (p v) hp.2
  · have he : {t | update p k t ∈ strip u v L} = Set.univ := by
      ext t; simp only [strip,Set.mem_ofPred_eq,update_of_ne hk.symm,update_of_ne (Ne.symm h),
        hp.1,hp.2,true_and,Set.mem_univ]
    rw [he]
    exact uniqueDiffWithinAt_univ

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
