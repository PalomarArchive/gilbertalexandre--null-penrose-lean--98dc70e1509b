module

public import NullPenrose.Characteristic.GaugeInitial

/-!
# Transporting the physical signs

The source inequalities are conditions on the Einstein tensor of the
given metric and on the second fundamental form of the original cut.
All choices of null tetrad aligned with the given generator are allowed.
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

namespace Affine

def Future (T : Tetrad) (M : Raw) (y a : Event) : Prop :=
  Tan y.2.2 a ∧ M.g y T.l a ≤ 0 ∧ M.g y T.n a ≤ 0 ∧ M.g y a a ≤ 0

def Dominant (M : Raw) (r : V3 → ℝ) (ν : ℝ) : Prop :=
  ∀ z ∈ tube r, ∀ T : Tetrad, T.Valid M (atH z) → ∀ c : ℝ, 0 < c → T.l = c • ell →
    ∀ a, Future T M (atH z) a → 0 ≤ T.einstein M ν (atH z) T.l a

def Trapped (M : Raw) : Prop :=
  ∀ x ∈ S2, ∀ u v : Event, (Tetrad.standard u v).Valid M (atH (0,x)) →
    0 ≤ M.K (atH (0,x)) u other u + M.K (atH (0,x)) v other v

namespace Input

variable (I : Input)

def frameAt (z : Base) (u v : V3) :=
  I.map.frame (atH z) (I.chart.B z u) (I.chart.B z v)

lemma frame_l (z : Base) (u v : V3) : (I.frameAt z u v).l = I.α z • ell := by
  change I.map.D (atH z) ell = _
  rw [I.derivative_eq,I.L_ell]

lemma frame_n (z : Base) (u v : V3) : (I.frameAt z u v).n = I.n z := I.derivative_other z

lemma valid {z : Base} (hz : z ∈ tube I.A.screen.T) {u v : V3} (F : Frame u v z.2) :
    (I.frameAt z u v).Valid I.M (I.center z) := by
  rw [← I.map_center]
  exact (I.map_at hz.1).valid I.M (I.chart.valid hz F)

lemma metric_eq (z : Base) {a b : Event} (ha : Tan z.2 a) (hb : Tan z.2 b) :
    I.M.g (I.center z) (I.L z a) (I.L z b) = I.chart.M.g (atH z) a b := by
  rw [← I.map_center,← I.derivative_eq,← I.derivative_eq]
  exact (I.map.metric I.M (y := atH z) ha hb).symm

lemma frame_metric {z : Base} (hz : z ∈ tube I.A.screen.T) (u v : V3)
    {a : Event} (ha : Tan z.2 a) :
    I.M.g (I.center z) (I.frameAt z u v).l (I.L z a) = -a.2.1 ∧
    I.M.g (I.center z) (I.frameAt z u v).n (I.L z a) = -a.1 := by
  rw [I.frame_l,I.frame_n,← I.L_ell,← I.L_other,
    I.metric_eq z (ell_tan _) ha,I.metric_eq z (other_tan _) ha]
  exact I.chart.null_product hz a

lemma future {z : Base} (hz : z ∈ tube I.A.screen.T) (u v : V3)
    {a : Event} (ha : I.chart.Future z a) :
    Future (I.frameAt z u v) I.M (I.center z) (I.L z a) := by
  obtain ⟨hl,hn⟩ := I.frame_metric hz u v ha.1
  exact ⟨L_tan hz.1 ha.1, hl.trans_le (neg_nonpos.mpr ha.2.2.1),
    hn.trans_le (neg_nonpos.mpr ha.2.1),(I.metric_eq z ha.1 ha.1).trans_le ha.2.2.2⟩

lemma stress {z : Base} (hz : z ∈ tube I.A.screen.T) {u v : V3} (F : Frame u v z.2)
    (ν : ℝ) {a : Event} (ha : Tan z.2 a) :
    I.chart.stress ν z u v a = (I.frameAt z u v).einstein I.M ν
      (I.center z) (I.frameAt z u v).l (I.L z a) := by
  have he : I.M.Split (I.map.f (atH z)) := by rw [I.map_center]; exact split hz
  rw [Chart.stress,I.chart.einstein_map hz F (I.map_at hz.1) rfl he ν (ell_tan _) ha,
    I.map_center,I.derivative_eq,I.derivative_eq,I.L_ell,I.frame_l]
  rfl

lemma dominant {ν : ℝ} (hd : Dominant I.M I.endTime ν) : I.chart.Dominant ν := by
  intro z hz u v F a ha
  have ht : z ∈ tube I.A.screen.T := hz
  rw [I.stress ht F ν ha.1]
  exact hd _ (old_mem ht) _ (I.valid ht F) _ (I.α_pos z) (I.frame_l z u v) _ (I.future ht u v ha)

/-- All input signs precede the time change and angular relabeling. -/
theorem admissible {ν : ℝ} (hd : Dominant I.M I.endTime ν) (ht : Trapped I.M) :
    I.chart.Admissible ν := by
  refine ⟨I.dominant hd,?_⟩
  intro x hx u v F
  rw [I.expansion_zero hx]
  exact mul_nonneg (inv_pos.mpr (I.α_pos _)).le (ht _ (I.sky hx) _ _ (I.initialValid hx F))

end Input

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
