module

public import NullPenrose.Restart.ExtensionForce

/-!
# Propagation and uniqueness along each fixed generator
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)
open GaugeData.Leg
open TransverseFamily

namespace Continuation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Force E} {O I : Set ℝ} {D K : Set Plane}


def Along (F : Force E) (x : Plane) (I : Set ℝ) (γ : ℝ → E) :=
  ∀ t ∈ I, HasDerivAt γ (F (atPoint x t) (γ t)) t

theorem Smooth.unique (h : Smooth F O D) {x : Plane} (hx : x ∈ D)
    (hc : IsPreconnected I) (hi : I ⊆ O)
    {u v : ℝ → E} (hu : Along F x I u) (hv : Along F x I v)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (he : u s = v s) : u t = v t := by
  let P := fun (w : ℝ → E) (r : ℝ) => ((r,x),w r)
  have hp {w : ℝ → E} (hw : Along F x I w) :
      ∀ r ∈ I, HasDerivAt (P w) (autonomize F (P w r)) r :=
    fun r hr => (clock_rate x r).prodMk (hw r hr)
  have hd (r : ℝ) (hr : r ∈ I) : ContDiffAt ℝ 1 (autonomize F) (P u r) :=
    (h.autonomous (z := P u r) (hi hr) hx).of_le (by simp)
  exact congrArg Prod.snd (unique_path (hp hu) (hp hv) hc hd hs ht
    (show P u s = P v s by simp [P,he]))

lemma time_eq {G : Base → Base × E} {x : Plane} (hc : IsPreconnected I)
    (hi : 0 ∈ I) (hg : G (0,x) = ((0,x),0))
    (hd : ∀ t ∈ I, HasDerivAt (fun s => G (s,x)) (autonomize F (G (t,x))) t)
    (t : ℝ) (ht : t ∈ I) : (G (t,x)).1 = (t,x) := by
  have h₁ (r : ℝ) (hr : r ∈ I) :
      HasDerivAt (fun s => (G (s,x)).1) (1,0) r :=
    (ContinuousLinearMap.fst ℝ Base E).hasFDerivAt.comp_hasDerivAt r (hd r hr)
  exact unique_path (f := fun _ : Base => ((1,0) : Base)) h₁ (fun r _ => clock_rate x r)
    hc (fun _ _ => contDiffAt_const) hi ht (congrArg Prod.fst hg)

lemma interval {r : ℝ} (hr : 0 < r) : 0 ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
