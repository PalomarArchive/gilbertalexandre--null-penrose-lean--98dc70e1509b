module

public import NullPenrose.Restart.CornerEinsteinAtlas

/-!
# Charge conjugation of the reduced Einstein–Maxwell system
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix

namespace Einstein

open scoped Matrix.Norms.Operator

namespace Conjugation

open GaugeData

theorem stress (G I H : Mat) : stressFirst G I (-H) = stressFirst G I H := by
  simp [stressFirst,Matrix.neg_apply]

theorem neg_comb (x y : ℝ) : -x + -y = -(x+y) := by abel

theorem maxwell (I H : Mat) (dG : Index → Mat) (i : Index) :
    maxwellFirst I dG (-H) i = -maxwellFirst I dG H i := by
  simp only [Matrix.neg_apply,mul_neg,maxwellFirst,neg_comb,Finset.sum_neg_distrib]

theorem skew (H : Mat) : -H - (-H)ᵀ = -(H-Hᵀ) := by
  rw [Matrix.transpose_neg]; abel

theorem metric_rhs (B : GaugeData) (ν : ℝ) (p : Coord) (G I : Mat) (A : Coord)
    (dG : Index → Mat) (dA : Mat) (i j : Index) :
    B.rhsG ν p G I (-A) dG (-dA) i j = B.rhsG ν p G I A dG dA i j := by
  simp only [rhsG,skew,stress]

variable {B : GaugeData} {ν : ℝ} {p : Slice} {f : Slice → Value}

theorem potential_rhs (hψ : B.ψ = 0) (x : Coord) (G I : Mat) (A : Coord)
    (dG : Index → Mat) (dA : Mat) (i : Index) :
    B.rhsA x G I (-A) dG (-dA) i = -B.rhsA x G I A dG dA i := by
  have h₁ (k l : Index) : B.Da x (-A) (-dA) k l = -B.Da x A dA k l := by
    simp [Da,Finset.sum_neg_distrib]; abel
  have h₂ (k l : Index) :
      B.connectionA x (-A) (-dA) i k l = -B.connectionA x A dA i k l := by
    simp only [Matrix.neg_apply,Pi.neg_apply,mul_neg,connectionA,neg_comb,Finset.sum_neg_distrib]
  have h₃ : RadialChart.pd i B.ψ x = 0 := by
    simp [hψ,RadialChart.pd]
  simp only [mul_neg,sub_zero,rhsA,skew,maxwell,lorenzFirst,h₁,h₂,h₃,neg_comb,Finset.sum_neg_distrib]
  abel

/-- Reversing only the electromagnetic potential. -/
def flip : Value →L[ℝ] Value :=
  (ContinuousLinearMap.fst ℝ _ _).prod (-potentialL)

theorem value (x : Value) : flip x = (x.1,-x.2) := rfl

theorem first_map (hf : ContDiff ℝ ∞ f) (p : Slice) :
    first (flip ∘ f) p = flip ∘ first f p := by
  funext i
  rw [first,Transverse.D,fderiv_comp _ flip.differentiableAt (hf.differentiable (by simp) _),flip.fderiv]
  rfl

theorem second_map (hf : ContDiff ℝ ∞ f) (p : Slice) (i j : Slot) :
    second (flip ∘ f) p i j = flip (second f p i j) := by
  have eh : Transverse.D (axis j) (flip ∘ f) = flip ∘ Transverse.D (axis j) f :=
    funext fun q => congrFun (first_map hf q) j
  rw [second,eh,Transverse.D,
    fderiv_comp _ flip.differentiableAt ((D_smooth hf _).differentiable (by simp) _),flip.fderiv]
  rfl

theorem source_map (hψ : B.ψ = 0) (ν : ℝ) (x : Value) (y : Slot → Value) :
    source B ν (p,flip x,flip ∘ y) = flip (source B ν (p,x,y)) := by
  have he : da (flip ∘ y) = -da y := rfl
  ext j
  · induction j using Sym2.ind with
    | _ i k =>
      change rhsMetric B ν (p,flip x,flip ∘ y) i k = rhsMetric B ν (p,x,y) i k
      unfold rhsMetric
      simp only [he]
      exact metric_rhs B ν (toChart p) (metricL x) (metricL x)⁻¹ (potentialL x) (dg y) (da y) i k
  change rhsPotential B (p,flip x,flip ∘ y) j = -rhsPotential B (p,x,y) j
  unfold rhsPotential
  simp only [he]
  exact potential_rhs hψ (toChart p) (metricL x) (metricL x)⁻¹ (potentialL x) (dg y) (da y) j

theorem op_map (hψ : B.ψ = 0) (ν : ℝ) (hf : ContDiff ℝ ∞ f) (p : Slice) :
    (formula B ν).op (flip ∘ f) p = flip ((formula B ν).op f p) := by
  change contract (symbol (p,f p)) (second (flip ∘ f) p) -
      source B ν (p,flip (f p),first (flip ∘ f) p) = flip
      (contract (symbol (p,f p)) (second f p) - source B ν (p,f p,first f p))
  rw [map_sub,first_map hf,source_map hψ]
  simp only [contract,second_map hf,map_sum,map_smul]

theorem local_map (hψ : B.ψ = 0) {Z : Set Slice} (hf : ContDiff ℝ ∞ f)
    (h : LocalSolution (formula B ν) Z f) :
    LocalSolution (formula B ν) Z (flip ∘ f) := by
  refine ⟨fun _ _ => (flip.contDiff.comp hf).contDiffAt,h.domain,fun q hq => ?_⟩
  rw [op_map hψ ν hf,h.equation q hq,map_zero]

theorem no_potential {U V V' : ℝ} {K D : Set Plane}
    (hψ : B.ψ = 0) (hf : ContDiff ℝ ∞ f)
    (hU : 0 < U) (hV : 0 < V') (hv : V' < V)
    (hk : IsCompact K) (ho : IsOpen D) (hsub : K ⊆ D)
    (h : LocalSolution (formula B ν) (slab U V D) f)
    (hc : ∀ q ∈ slab U V D, q ∈ axes → Canonical (symbol (q,f q)))
    (ha : ∀ q ∈ slab U V D, q ∈ axes → (f q).2 = 0) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ q ∈ slab d V' K, (f q).2 = 0 := by
  have he (q) (hq : q ∈ slab U V D) (hvq : q ∈ axes) : f q = (flip ∘ f) q := by
    refine Prod.ext rfl ?_
    change (f q).2 = -(f q).2
    rw [ha q hq hvq,neg_zero]
  filter_upwards [compact_agreement hU hV hv hk ho hsub h (local_map hψ hf h) hc he]
    with d hd q hq
  have hs : (f q).2 = -(f q).2 := congrArg Prod.snd (hd hq)
  funext i
  have ht : (f q).2 i = -(f q).2 i := congrFun hs i
  exact show (f q).2 i = 0 by linarith

end Conjugation

end Einstein

end Chart

end

end NullPenrose.Characteristic.Goursat
