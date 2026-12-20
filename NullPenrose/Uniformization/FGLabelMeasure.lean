module

public import NullPenrose.Uniformization.FGLabelOrientation

/-!
# Differentiated square roots of angular Jacobians

The factor multiplying an area radius under relabeling is the square
root of the area Jacobian. Extend it to a differentiable ambient field,
recover its tangent gradient and obtain a common bound on the sphere.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open NullPenrose.SphereGreenOperator
open NullPenrose.Uniformization.Bondi.AngularMeasure

namespace AngularFlow


open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.ShearedComplete

lemma smooth_extension {u : V3 → ℝ} (h : ∀ x : Sph, ContDiffAt ℝ 1 u (pt x)) :
    ∃ g : V3 → ℝ, ContDiff ℝ 1 g ∧ ∀ x : Sph, g (pt x) = u (pt x) := by
  let U := {p | ContDiffAt ℝ 1 u p}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp =>
    (show ContDiffAt ℝ 1 u p from hp).eventually (by simp)
  have hw := isCompact_range continuous_pt
  have hs : range pt ⊆ U := by
    rintro _ ⟨x,rfl⟩
    exact h x
  obtain ⟨D,hD,hK,hU⟩ := exists_compact_between hw ho hs
  obtain ⟨χ,hχ,_,he,h₁⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 1) isOpen_interior hw.isClosed hK
  refine ⟨χ * u,?_,fun x => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hd : p ∈ D
    · exact (hχ.contDiffAt (x := p)).mul (hU hd)
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hD.isClosed.isOpen_compl.mem_nhds hd] with q hq
      have hz : χ q = 0 := by
        apply Function.notMem_support.mp
        rw [he]
        exact fun h => hq (interior_subset h)
      rw [Pi.mul_apply,hz,zero_mul]
  · rw [Pi.mul_apply,(h₁ _).mp (mem_range_self x),one_mul]

namespace Diffeo
namespace Oriented

variable {f : Diffeo} (h : f.Oriented)
include h

lemma sqrt_regular (x : Sph) :
    ContDiffAt ℝ 1 (Real.sqrt ∘ f.jacobian) (pt x) :=
  (f.jacobian_regular x).sqrt (h x).ne'

def measure : V3 → ℝ := (smooth_extension h.sqrt_regular).choose

lemma measure_regular : ContDiff ℝ 1 h.measure :=
  (smooth_extension h.sqrt_regular).choose_spec.1

lemma measure_eq (x : Sph) : h.measure (pt x) = Real.sqrt (f.jacobian (pt x)) :=
  (smooth_extension h.sqrt_regular).choose_spec.2 x

lemma measure_pos (x : Sph) : 0 < h.measure (pt x) :=
  (h.measure_eq x).symm ▸ Real.sqrt_pos.mpr (h x)

lemma measure_sq (x : Sph) : h.measure (pt x) ^ 2 = f.jacobian (pt x) := by
  rw [h.measure_eq,Real.sq_sqrt (h x).le]

lemma jacobian_eq (w : ℝ × ℝ) :
    let x := nVec w.1 w.2
    let d := fderiv ℝ f.F x
    (d (axes w 0) ⨯₃ d (axes w 1)) ⬝ᵥ f.F x = h.measure x ^ 2 := by
  dsimp only
  rw [← oriented_triple]
  change triple (fderiv ℝ f.F (pt (skyPt w)) (axes w 0))
    (fderiv ℝ f.F (pt (skyPt w)) (axes w 1)) (f.F (pt (skyPt w))) = _
  rw [← f.jacobian_apply (skyPt w) (axes_frame w),← h.measure_sq]
  rfl

end Oriented
end Diffeo

lemma tgrad_component (u : V3 → ℝ) (x : Sph) (i : J) :
    tgrad u (pt x) i = fderiv ℝ u (pt x) (project (pt x) (basis i)) := by
  rw [← tgrad_dot_tan ((dotProduct_comm _ _).trans (project_tan x (basis i))) u,
    project_apply,dotProduct_sub,dotProduct_smul,tgrad_tan _ _ (pt_dot_self x),smul_zero,sub_zero]
  simp [basis]

lemma Along.gradient {u : Field ℝ} {u₀ : V3 → ℝ} (h : Along u u₀)
    {ι : Type} {l : Filter ι} {n : ι → ℕ} {x : ι → Sph} {y}
    (hn : Tendsto n l atTop) (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => tgrad (u (n i)) (pt (x i))) l (𝓝 (tgrad u₀ (pt y))) := by
  refine tendsto_pi_nhds.mpr (fun j => ?_)
  simp only [tgrad_component]
  have ht := (Diffeo.smooth_project.continuous.tendsto _).comp ((continuous_pt.tendsto _).comp hx)
  exact h.tangent hn hx (app_limit ht tendsto_const_nhds)
    (fun i => project_tan (x i) (basis j)) (project_tan y (basis j))

namespace Converges
variable {f : ℕ → Diffeo} (h : Converges f Diffeo.identity)
    (hp : ∀ n, (f n).Oriented)
include h hp

lemma measure : Along (fun n => (hp n).measure) (fun _ => 1) := by
  have ht := h.jacobian.map (g := Real.sqrt) (fun n x => Real.contDiffAt_sqrt (hp n x).ne')
    (fun x => Real.contDiffAt_sqrt (by simp))
  exact ht.congr (fun n _ => (hp n).measure_regular.differentiable one_ne_zero _)
    (fun _ => differentiableAt_const _) (fun n x => ((hp n).measure_eq x).symm)
    (fun x => by simp)

lemma measure_gradient (x : Sph) :
    Tendsto (fun n => tgrad (hp n).measure (pt x)) atTop (𝓝 0) := by
  simpa only [tgrad_const,Pi.zero_apply] using
    (h.measure hp).gradient (n := id) tendsto_id (tendsto_const_nhds (x := x))

lemma measure_bounded :
    ∀ᶠ n in atTop, ∀ x : Sph, 1/2 ≤ (hp n).measure (pt x) ∧
      (hp n).measure (pt x) ≤ 2 ∧ ‖tgrad (hp n).measure (pt x)‖ ≤ 1 := by
  refine uniform_sky (fun x => ?_)
  have hv := (h.measure hp).value (l := atTop ×ˢ 𝓝 x) tendsto_fst tendsto_snd
  have hg := ((h.measure hp).gradient (l := atTop ×ˢ 𝓝 x) tendsto_fst tendsto_snd).norm
  simp only [tgrad_const,Pi.zero_apply,norm_zero] at hg
  filter_upwards [hv.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    hv.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    hg.eventually (gt_mem_nhds zero_lt_one)] with p ha hb hc
  exact ⟨le_of_lt ha,le_of_lt hb,le_of_lt hc⟩

end Converges
end AngularFlow

end NullPenrose.Uniformization.FG
end
