module

public import NullPenrose.Uniformization.FGAngularCharts
public import NullPenrose.Uniformization.FGGeneratorFlow
public import NullPenrose.Uniformization.BondiRest
public import NullPenrose.Uniformization.FGRestFrame

/-!
# Generator labels between the finite and limiting rest frames

Construct the change of labels by tracing generators of the null graph.
The smooth null flow and the estimates of the aligned charts give
convergence of these changes to the identity through order two.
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
open AngularFlow NullPenrose.SphereGreenOperator
open NullPenrose.Characteristic NullPenrose.ShearedFit

namespace Data
namespace GeneratorFlow

variable {A : Data} (G : A.GeneratorFlow 1)

def backward (t : ℝ) : Diffeo where
  φ := (G.remap t).symm
  F u := G.toWall (t,u)
  G u := G.fromWall (t,u)
  fC _ := (G.to_regular.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by norm_num)
  gC _ := (G.from_regular.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by norm_num)
  f_eq _ := rfl
  g_eq _ := rfl

/-- The endomorphism extending the tangent derivative of the map
taking generators back to the conformal boundary. -/
def transportFrame (p : X) : End3 :=
  ((fderiv ℝ G.toWall p).comp (ContinuousLinearMap.inr ℝ ℝ V3)).comp (project p.2) +
    (dotLV p.2).smulRight (G.toWall p)

lemma transportFrame_regular : ContDiff ℝ 1 G.transportFrame := by
  have h := G.to_regular.fderiv_right (m := 1) (by norm_num)
  exact ((h.clm_comp contDiff_const).clm_comp
    ((Diffeo.smooth_project.of_le (by simp)).comp contDiff_snd)).add
    ((Diffeo.lower.contDiff.comp contDiff_snd).smulRight (G.to_regular.of_le (by norm_num)))

lemma backward_frame (t : ℝ) (v : V3) :
    (G.backward t).frame v = G.transportFrame (t,v) := by
  have hp : HasFDerivAt (fun w : V3 => (t,w)) (ContinuousLinearMap.inr ℝ ℝ V3) v :=
    (hasFDerivAt_const t v).prodMk (hasFDerivAt_id v)
  have hf := ((G.to_regular.differentiable (by norm_num) (t,v)).hasFDerivAt.comp v hp).fderiv
  rw [Diffeo.frame,show (G.backward t).F = G.toWall ∘ (fun w : V3 => (t,w)) from rfl,hf]
  rfl

lemma backward_zero (x : Sph) : (G.backward 0).φ x = Diffeo.identity.φ x :=
  sph_ext (G.to_zero _)

lemma converges {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    Converges (fun n => G.backward (s n)) Diffeo.identity := by
  have h : Along (fun n => (G.backward (s n)).frame) Diffeo.identity.frame := by
    exact (Along.joint hs G.transportFrame_regular).congr
      (fun n x => ((G.backward (s n)).frame_regular x).differentiableAt one_ne_zero)
      (fun x => (Diffeo.identity.frame_regular x).differentiableAt one_ne_zero)
      (fun n x => (G.backward_frame _ _).symm)
      (fun x => (G.backward_frame _ _).symm.trans (Diffeo.frame_congr G.backward_zero x))
  exact ⟨points_of_frames (f := fun n => G.backward (s n)) (f₀ := Diffeo.identity) h.value,h⟩

end GeneratorFlow
end Data

namespace Rest

def celestial (O : Observer) : Diffeo :=
  ⟨Bondi.Rest.sky O,O.y,O.x,
    fun _ => (Boost.act_C2 O.v O.t).contDiffAt,
    fun _ => (Boost.act_C2 O.v (-O.t)).contDiffAt,
    fun _ => rfl,fun _ => rfl⟩

namespace Exhaustion

variable {A : Data} {B : A.Atlas} {a : ℝ} (D : Exhaustion B a) (O : Observer)
  (G : A.GeneratorFlow 1)

/-- Labels of the finite boosted sky in the limiting observer's sky.
Undo the observer change and the angular uniformization, follow the
actual null generator to its endpoint and reapply the same observer. -/
def labels (n : ℕ) : Diffeo :=
  (celestial O).comp ((G.backward (D.z n)).comp
    ((D.chart n).diffeo.symm.comp (celestial O).symm))

lemma labels_apply (n : ℕ) (x : Sph) :
    (D.labels O G n).φ x = Bondi.Rest.sky O ((G.remap (D.z n)).symm
      ((B.angle (D.z n)).symm ((Bondi.Rest.sky O).symm x))) := rfl

lemma along_ray (n : ℕ) (x : Sph) :
    (D.labels O G n).φ (Bondi.Rest.sky O (B.angle (D.z n) (G.remap (D.z n) x))) =
    Bondi.Rest.sky O x := by
  rw [labels_apply,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply]

theorem label_convergence (h : B.AlignedJets) :
    Converges (D.labels O G) Diffeo.identity := by
  have ht := G.converges (D.wall_limit.mono_right nhdsWithin_le_nhds)
  have hc := (Data.Atlas.converges h D.wall_limit D.chart).inverse
  have hs := (Converges.const (celestial O)).comp
    (ht.comp (hc.comp (Converges.const (celestial O).symm)))
  exact hs.congr (fun _ _ => rfl) (fun x => (celestial O).φ.apply_symm_apply x)

end Exhaustion
end Rest

end NullPenrose.Uniformization.FG
end
