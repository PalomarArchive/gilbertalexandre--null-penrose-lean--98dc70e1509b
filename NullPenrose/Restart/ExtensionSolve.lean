module

public import NullPenrose.Restart.ExtensionPaths

/-!
# Correction of smooth residuals, with compatibility on the known side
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
variable {F : Bool → Force E} {O I : Set ℝ} {D K : Set Plane}
variable {u : Bool → Coord → E}


lemma Smooth.restrict {f : Force E} (h : Smooth f O D) (hi : I ⊆ O) (hk : K ⊆ D) :
    Smooth f I K := fun p hp => h p (strip_mono _ _ hi hk hp)

omit [NormedSpace ℝ E] in
lemma StartsFlat.restrict (h : StartsFlat O D F) (hi : I ⊆ O) (hk : K ⊆ D) :
    StartsFlat I K F :=
  fun i p hp => h i p ⟨hp.1,⟨hi hp.2.1.1,hp.2.1.2⟩,hk hp.2.2⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma NaturalForce.restrict (h : NaturalForce O F) (hi : I ⊆ O) :
    NaturalForce I F := fun _ _ _ hp hz ht => h hp hz (hi ht)

lemma Window.inner (w : Window O D) (b : Bool → ℝ) (hb : ∀ i, 0 < b i) :
    ∃ I : Set ℝ, IsOpen I ∧ 0 ∈ I ∧ Convex ℝ I ∧ I ⊆ O ∧ ∀ i, I ⊆ Ioo (-b i) (b i) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (w.opened.mem_nhds w.zero)
  let a := min r (min (b false) (b true))
  have ha : 0 < a := lt_min hr (lt_min (hb _) (hb _))
  refine ⟨Ioo (-a) a,isOpen_Ioo,interval ha,convex_Ioo _ _,?_,?_⟩
  · intro x hx
    apply h
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact lt_of_lt_of_le (abs_lt.mpr hx) (min_le_left _ _)
  · intro i
    have hi : a ≤ b i := by cases i <;> simp [a]
    exact Ioo_subset_Ioo (neg_le_neg hi) hi

variable [FiniteDimensional ℝ E]

theorem Window.paths (w : Window O D) (h : ∀ i, Smooth (F i) O D) :
    ∃ I K u, Window I K ∧ Convex ℝ I ∧ I ⊆ O ∧ K ⊆ D ∧ Paths I K F u := by
  obtain ⟨K,hk,hi,hc⟩ := w.compact
  choose g b hb hs hz ht using fun i => (h i).solution w.opened w.zero w.window hk hi
  obtain ⟨I,ho,h₀,hv,hu,he⟩ := w.inner b hb
  refine ⟨I,interior K,fun i p => g i (p 1,angular p),⟨ho,h₀,isOpen_interior,hc⟩,hv,
    hu,interior_subset.trans hi,?_,?_,?_,?_⟩
  · exact fun i => (hs i).comp
      ((show ContDiff ℝ ∞ (fun p : Coord => p 1) by fun_prop).prodMk angular_smooth)
  · intro i p
    rw [point_angle]
    rfl
  · intro i x hx
    rw [point_angle]
    exact hz i _ (interior_subset hx)
  · intro i x hx t h₁
    simp only [point_angle]
    exact ht i x (interior_subset hx) t (he i h₁)

theorem Window.solve (w : Window O D) (h : ∀ i, Smooth (F i) O D)
    (hz : StartsFlat O D F) (hn : NaturalForce O F) :
    ∃ I K u, Window I K ∧ I ⊆ O ∧ K ⊆ D ∧ Correction I K F u := by
  obtain ⟨I,K,u,hw,hc,hi,hk,P⟩ := w.paths h
  exact ⟨I,K,u,hw,hi,hk,P.correction (fun i => (h i).restrict hi hk)
    hw hc (hz.restrict hi hk) (hn.restrict hi)⟩

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
