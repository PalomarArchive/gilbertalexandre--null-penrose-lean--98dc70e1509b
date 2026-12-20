module

public import NullPenrose.Characteristic.MaxwellStar

/-!
# Source-free Maxwell fields under changes of gauge

Only the exterior equations on the given sheet and duality in one
oriented tetrad are needed. Their consequences persist through
arbitrary angular relabeling and affine normalization.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace EM

structure SourceFree (W U : TwoForm) (M : Raw) (T : V3 → ℝ) : Prop where
  faraday : ∀ z ∈ tube T, W.ClosedAt (atH z)
  gauss : ∀ z ∈ tube T, U.ClosedAt (atH z)
  hodge : ∀ z ∈ tube T, W.DualAt U M (atH z)

structure PairedAt (W U : TwoForm) (M : Raw) (y : Event) : Prop where
  faraday : W.ClosedAt y
  gauss : U.ClosedAt y
  hodge : ∀ T : Tetrad, T.Valid M y → ∃ σ, W.Complement U T y σ

def Paired (W U : TwoForm) (M : Raw) (T : V3 → ℝ) : Prop :=
  ∀ z ∈ tube T, PairedAt W U M (atH z)

namespace SourceFree

variable {W U : TwoForm} {M : Raw} {T : V3 → ℝ}

theorem paired (h : SourceFree W U M T) : Paired W U M T := fun z hz =>
  ⟨h.faraday z hz,h.gauss z hz,fun _ ht => (h.hodge z hz).complement ht⟩

end SourceFree

namespace PairedAt

variable {W U : TwoForm} {M : Raw} {y : Event} {P : Change}

lemma map_valid (hp : P.At y) {T : Tetrad} (h : T.Valid (P.pullback M) y) :
    (T.map (P.D y)).Valid M (P.f y) := by
  have hx : (P.f y).2.2 ∈ S2 := hp.angular.self_of_nhds hp.hx
  exact ⟨hx,hp.tangent h.hl,hp.tangent h.hn,hp.tangent h.hu,hp.tangent h.hv,
    (P.metric M h.hl h.hl).symm.trans h.ll,(P.metric M h.hl h.hn).symm.trans h.ln,
    (P.metric M h.hl h.hu).symm.trans h.lu,(P.metric M h.hl h.hv).symm.trans h.lv,
    (P.metric M h.hn h.hn).symm.trans h.nn,(P.metric M h.hn h.hu).symm.trans h.nu,
    (P.metric M h.hn h.hv).symm.trans h.nv,(P.metric M h.hu h.hu).symm.trans h.uu,
    (P.metric M h.hu h.hv).symm.trans h.uv,(P.metric M h.hv h.hv).symm.trans h.vv⟩

theorem pullback (h : PairedAt W U M (P.f y)) (hp : P.At y) :
    PairedAt (W.pull P) (U.pull P) (P.pullback M) y := by
  refine ⟨h.faraday.pullback hp,h.gauss.pullback hp,fun T ht => ?_⟩
  obtain ⟨σ,hσ⟩ := h.hodge _ (map_valid hp ht)
  exact ⟨σ,hσ.unit,hσ.ln,hσ.uv,hσ.lu,hσ.lv,hσ.nu,hσ.nv⟩

end PairedAt

open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

def OnChart (W : TwoForm) (C : Chart) (ν : ℝ) : Prop :=
  ∀ z ∈ tube C.S.T, ∀ u v, Frame u v z.2 → ∀ a, C.Future z a →
    0 ≤ W.residual C.M (Tetrad.standard (C.B z u) (C.B z v)) ν (atH z) ell a

variable (I : Input) {W U : TwoForm} {ν : ℝ}

theorem paired_input (h : Paired W U I.M I.endTime) :
    Paired (W.pull I.map) (U.pull I.map) I.chart.M I.chart.S.T := by
  intro z hz
  apply PairedAt.pullback _ (I.map_at hz.1)
  rw [I.map_center]
  exact h _ (I.old_mem hz)

theorem remaining_input (h : W.Remaining I.M I.endTime ν) :
    OnChart (W.pull I.map) I.chart ν := by
  intro z hz u v F a ha
  have ht : z ∈ tube I.A.screen.T := hz
  let T := Tetrad.standard (I.chart.B z u) (I.chart.B z v)
  have hm : (W.pull I.map).stress I.chart.M T (atH z) ell a =
      W.stress I.M (I.frameAt z u v) (I.center z) (I.frameAt z u v).l (I.L z a) := by
    refine (W.pull_stress I.map I.M T (y := atH z) (b := a) (ell_tan _) ha.1).trans ?_
    rw [I.map_center,I.derivative_eq z a]
    rfl
  rw [TwoForm.residual,hm,Tetrad.einstein_standard]
  change 0 ≤ I.chart.stress ν z u v a - _
  rw [I.stress ht F ν ha.1]
  exact h _ (I.old_mem ht) _ (I.valid ht F) _ (I.α_pos z) (I.frame_l z u v)
    _ (I.future ht u v ha)

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
