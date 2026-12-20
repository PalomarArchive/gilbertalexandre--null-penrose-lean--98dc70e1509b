module

public import NullPenrose.Uniformization.BondiAffineLapse

/-!
# Joint limits from bounds on angular derivatives

A uniform angular derivative bound and convergence on one generator
give a joint limit there by the mean value inequality. This applies
also to amplitudes and differentiated fields. The argument requires
no rate of convergence of the limiting coefficient.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {k n : ℕ} {F : Base3 → Y}

lemma ScaledOrder.pi {ι : Type*} [Fintype ι] {H : Base3 → ι → Y}
    (h : ∀ i, ScaledOrder n k (fun z => H z i)) :
    ScaledOrder n k H := by
  classical
  have he : H = fun z => ∑ i, ContinuousLinearMap.single ℝ (fun _ : ι => Y) i (H z i) :=
    funext fun z => (Finset.univ_sum_single (H z)).symm
  rw [he]
  exact ScaledOrder.sum _ fun i => (h i).linear _

lemma ScaledOrder.joint (h : ScaledOrder 0 1 F) {x : V3} {v : Y}
    (hv : Tendsto (fun t : ℝ => F (t,x)) atTop (𝓝 v)) :
    Tendsto F (skyEnd x) (𝓝 v) := by
  obtain ⟨U,hU,C,_,R,_,hb⟩ := h.ambient.value x
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hU
  have hr := (hv.comp (radius_limit x))
  have hs := ((sky_limit x).sub (tendsto_const_nhds (x := x))).norm.const_mul C
  rw [sub_self,norm_zero,mul_zero] at hs
  have ht : Tendsto (fun z : Base3 => F z - F (z.1,x)) (skyEnd x) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hs
    filter_upwards [(radius_limit x).eventually (eventually_ge_atTop R),
      (sky_limit x).eventually (Metric.ball_mem_nhds x hδ)] with z hz hx
    let V := Ici R ×ˢ Metric.ball x δ
    have hV : Convex ℝ V := (convex_Ici _).prod (convex_ball _ _)
    have hu : (z.1,x) ∈ V := ⟨hz,Metric.mem_ball_self hδ⟩
    have hw : z ∈ V := ⟨hz,hx⟩
    have hi (u : Base3) (hu : u ∈ V) : ‖fderiv ℝ F u‖ ≤ C := by
      simpa using hb _ (hd hu.2) _ hu.1
    simpa [Prod.norm_def] using hV.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => h.diff u) hi hu hw
  simpa using ht.add hr

lemma tendsto_linear {I : Type*} {l : Filter I} {f : I → V3 →L[ℝ] Y} {g : V3 →L[ℝ] Y}
    (h : ∀ v : V3, Tendsto (fun i => f i v) l (𝓝 (g v))) :
    Tendsto f l (𝓝 g) := by
  let L : (Fin 3 → Y) → V3 →L[ℝ] Y :=
    fun a => ∑ i, (CK.coord i).smulRight (a i)
  have hc : Continuous L := by
    apply continuous_clm_apply.mpr
    intro v
    simp only [L,sum_apply,ContinuousLinearMap.smulRight_apply]
    fun_prop
  have he (a : V3 →L[ℝ] Y) : L (fun i => a (Pi.single i 1)) = a := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [L,sum_apply,ContinuousLinearMap.smulRight_apply, ← map_smul,← map_sum]
    exact congrArg a (by ext j; simp [Pi.single_apply,CK.coord])
  have ht := (hc.tendsto _).comp (tendsto_pi_nhds.mpr fun i => h (Pi.single i 1))
  rw [he] at ht
  exact ht.congr fun i => he _

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
