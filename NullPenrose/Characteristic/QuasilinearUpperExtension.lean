module

public import NullPenrose.Characteristic.QuasilinearUpperPull

/-!
# A coherent smooth extension agreeing with the adapted pullbacks
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Chart Chart.TransverseFamily Chart.Einstein Chart.Stereo Matrix
open Leg (Parameters)
open NullPenrose.ShearedFit.RN NullPenrose.Curvature
open Pulse.Development
open RadialChart (Index Mat Event)
open scoped Matrix.Norms.Operator

variable {ν W H : ℝ} {I : Set ℝ} {w : Bool → Slice → Value}
    {L R : Bool → LegJet Spacetime} {i j : Bool} {x : Plane} {q : Slice}
    {z : Parameters} {p : Spacetime} {s t : ℝ}

open Quasilinear.Wave
variable {d : ℝ}
variable {K : Set ℝ} {f : Bool → Slice → Value}

def angularWindow : Set Plane := ball 0 3

theorem covers_window (i : Bool) : closure (cover.angle i).target ⊆ angularWindow :=
  closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num : (2:ℝ) < 3))

theorem window_disk : closure angularWindow ⊆ disk :=
  closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num : (3:ℝ) < 4))

theorem compact_window : IsCompact (closure angularWindow) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall

def surface (K : Set ℝ) : Set Slice := {0} ×ˢ K ×ˢ closure angularWindow

theorem surface_compact (hk : IsCompact K) : IsCompact (surface K) :=
  isCompact_singleton.prod (hk.prod compact_window)

theorem surface_supported (hq : q ∈ surface K) (hx : point i q.2.2 ∈ tsupport (weight j)) :
    q.2.2 ∈ Global.overlap i j ∧ cover.change i j q ∈ surface K := by
  have hs := core_inside _ (interior_subset (weight_support j hx))
  exact ⟨hs.1,hq.1,hq.2.1,subset_closure (covers_window j
    (subset_closure ((angle j).map_source hs)))⟩

/-- A globally smooth coherent extension of the geometric field near
the compact long leg. The equality in the last field is a germ. -/
structure Extension (w f : Bool → Slice → Value) (L R : Bool → LegJet Spacetime) (K : Set ℝ) :
    Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  coherent : Global.Coherent f
  agrees : ∀ i, ∀ q ∈ surface K, f i =ᶠ[𝓝 q] raw w L R i

namespace Short

variable (h : Short w L R d) (hw : Window ν W H I w L) (hK : K ⊆ I)

include h hK in
theorem surface_patch (i : Bool) : surface K ⊆ patch L R I d i := by
  rintro ⟨u,z⟩ ⟨h₀,hv,hx⟩
  change u = 0 at h₀
  subst u
  exact h.patch_long (z := z) i (hK hv) (window_disk hx)

include h hK hw

theorem local_extension (hk : IsCompact K) (i : Bool) :
    ∃ g, ContDiff ℝ ∞ g ∧ ∀ q ∈ surface K, g =ᶠ[𝓝 q] raw w L R i :=
  extend_near (surface_compact hk) (h.patch_open hw i) (h.surface_patch hK i)
    (fun _ hq => (h.raw_smooth hw hq).contDiffWithinAt)

theorem term_agrees (hf : ∀ i, ∀ q ∈ surface K, f i =ᶠ[𝓝 q] raw w L R i)
    (hq : q ∈ surface K) (i j : Bool) :
    Global.term f i j =ᶠ[𝓝 q] fun z => weight j (point i z.2.2) • raw w L R i z := by
  by_cases hx : point i q.2.2 ∈ tsupport (weight j)
  · obtain ⟨ha,hj⟩ := surface_supported hq hx
    have ht := (Global.smooth_change ha).continuousAt
    filter_upwards [ht.eventually (hf j _ hj),
      (h.patch_open hw i).eventually_mem (h.surface_patch hK _ hq),
      ht.eventually ((h.patch_open hw j).eventually_mem (h.surface_patch hK _ hj)),
      continuous_snd.snd.continuousAt.eventually ((Global.overlap_open i j).eventually_mem ha)]
      with z he hi hj ha
    rw [Global.term,h.raw_change hw ha hi hj,transfer,transfer,he]
  have hc : Continuous (fun z : Slice => point i z.2.2) :=
    (point_cont i).comp continuous_snd.snd
  filter_upwards [hc.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hx)] with z hz
  simp only [Global.term,hz,Pi.zero_apply,zero_smul]

theorem extension (hk : IsCompact K) : ∃ f, Extension w f L R K := by
  choose g hg he using h.local_extension hw hK hk
  refine ⟨Global.globalField g,Global.globalField_smooth hg,Global.globalField_coherent g,?_⟩
  intro i q hq
  filter_upwards [h.term_agrees hw hK he hq i false,h.term_agrees hw hK he hq i true]
    with z hf ht
  rw [Global.globalField,Pi.add_apply,hf,ht,← add_smul,weight_sum,one_smul]

end Short

end NullPenrose.Characteristic.Goursat.Crossing.Upper
