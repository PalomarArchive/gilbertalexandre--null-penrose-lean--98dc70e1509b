module

public import NullPenrose.Restart.ExtensionLinear

/-!
# The nonlinear affine focusing equation for the conformal factor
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

variable {O I : Set ℝ} {D K : Set Plane} {ν : ℝ}
variable {G H J : MetricFamily} {A T W : PotentialFamily}
variable {p : Coord} {i j : Bool}


def acceleration (a b c : Reading) (i : Bool) (p : Coord) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.2,(a i p - (Real.exp (-2*y.1) - 1) * c i p) / 2 - y.2 ^ 2 - b i p * y.2)

variable {a b c : Reading}

lemma smooth_acceleration (ha : Profile O D a) (hb : Profile O D b) (hc : Profile O D c)
    (i : Bool) : Smooth (acceleration a b c i) O D := by
  intro z hz y
  have h₁ := (ha.smooth i z hz).comp (z,y) contDiffAt_fst
  have h₂ := (hb.smooth i z hz).comp (z,y) contDiffAt_fst
  have h₃ := (hc.smooth i z hz).comp (z,y) contDiffAt_fst
  have he : ContDiffAt ℝ ∞ (fun w : Coord × ℝ × ℝ => Real.exp (-2*w.2.1) - 1) (z,y) := by fun_prop
  have hv : ContDiffAt ℝ ∞ (fun w : Coord × ℝ × ℝ => w.2.2) (z,y) := by fun_prop
  exact hv.prodMk ((((h₁.sub (he.mul h₃)).div_const 2).sub (hv.pow 2)).sub (h₂.mul hv))

lemma angular_acceleration (ha : Profile O D a) (hb : Profile O D b) (hc : Profile O D c) :
    NaturalForce O (acceleration a b c) := by
  intro i j z hz hu ht y
  simp only [acceleration,ha.natural hz hu ht,hb.natural hz hu ht,hc.natural hz hu ht]

lemma initial_acceleration (hz : ZeroPast O D a) : StartsFlat O D (acceleration a b c) := by
  intro i z hs
  simp [acceleration,hz i z hs]

theorem initial_focus (ha : Profile O D a) (hb : Profile O D b) (hc : Profile O D c)
    (w : Window O D) :
    ∃ I K f, Window I K ∧ I ⊆ O ∧ K ⊆ D ∧ Start I K f ∧
      (∀ i, ∀ p ∈ strip {0} K, pd 1 (f i) p = 0) ∧ (ZeroPast O D a → ScalarSolution I K f) ∧
      ∀ i, ∀ p ∈ strip I K,
        a i p - 2 * (pd 1 (pd 1 (f i)) p + pd 1 (f i) p ^ 2 + b i p * pd 1 (f i) p) -
          (Real.exp (-2 * f i p) - 1) * c i p = 0 := by
  have h := smooth_acceleration ha hb hc
  obtain ⟨I,K,u,hw,hv,hi,hk,P⟩ := w.paths h
  have h' := fun i => (h i).restrict hi hk
  have hn := (angular_acceleration ha hb hc).restrict hi
  have hn' := P.overlap h' hw hv hn
  let f := fun i z => (u i z).1
  have hf : Start I K f :=
    ⟨fun i => (P.smooth i).fst,fun _ _ _ hp ht => congrArg Prod.fst (hn' hp ht),
      fun i _ hp => congrArg Prod.fst (P.zero_face i hp)⟩
  have first (i : Bool) (z : Coord) (hs : z ∈ strip I K) : pd 1 (f i) z = (u i z).2 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (z 1)
      (P.equation i z hs)).deriv
  refine ⟨I,K,f,hw,hi,hk,hf,?_,?_,?_⟩
  · intro i p hp
    have h₁ : p 1 = 0 := hp.2.1
    rw [first i p ⟨hp.1,h₁.symm ▸ hw.zero,hp.2.2⟩]
    exact congrArg Prod.snd (P.zero_face i (show p ∈ face K from ⟨h₁,hp.2.2⟩))
  · intro h₀
    have hz := (initial_acceleration (b := b) (c := c) h₀).restrict hi hk
    exact ⟨hf.smooth,hf.natural,
      fun i _ hp => congrArg Prod.fst (P.vanish h' hz hv hw.zero i hp)⟩
  intro i p hp
  have second : pd 1 (pd 1 (f i)) p = (acceleration a b c i p (u i p)).2 := by
    have eqn : (fun t => pd 1 (f i) (update p 1 t)) =ᶠ[𝓝 (p 1)]
        fun t => (u i (update p 1 t)).2 := by
      filter_upwards [hw.opened.eventually_mem hp.2.1] with t ht
      apply first i
      rw [← point_eq hp.1,point_update]
      exact point_mem ht hp.2.2
    exact eqn.deriv_eq.trans ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt
      (p 1) (P.equation i p hp)).deriv
  rw [second,first i p hp]
  simp only [acceleration,f]
  ring

theorem profile_focus (ha : Profile O D a) (hb : Profile O D b) (hc : Profile O D c)
    (h₀ : ZeroPast O D a) (w : Window O D) :
    ∃ I K f, Window I K ∧ I ⊆ O ∧ K ⊆ D ∧ ScalarSolution I K f ∧
      ∀ i, ∀ p ∈ strip I K,
        a i p - 2 * (pd 1 (pd 1 (f i)) p + pd 1 (f i) p ^ 2 + b i p * pd 1 (f i) p) -
          (Real.exp (-2 * f i p) - 1) * c i p = 0 := by
  obtain ⟨I,K,f,hw,hi,hk,_,_,hf,he⟩ := initial_focus ha hb hc w
  exact ⟨I,K,f,hw,hi,hk,hf h₀,he⟩

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
