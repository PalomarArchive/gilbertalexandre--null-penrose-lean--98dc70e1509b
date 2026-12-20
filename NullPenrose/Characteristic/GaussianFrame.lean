module

public import NullPenrose.Characteristic.GaussianRiemann

/-!
# A null tetrad for taking traces

Construct the screen frame from the induced metric without any sign
hypothesis on the curvature. In particular the dominant energy condition
below refers solely to the full Einstein tensor of the given metric.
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

namespace Chart

variable (C : Chart)

def E (z : Base) := tangentPart z.2 (C.S.Q z)
def I (z : Base) := screenInverse z.2 (C.E z)
def B (z : Base) (u : V3) := horizontal (C.I z u)

lemma E_plane {z : Base} (hx : z.2 ∈ S2) : PlaneMap z.2 (C.E z) := plane_project hx _
lemma I_plane {z : Base} (hx : z.2 ∈ S2) : PlaneMap z.2 (C.I z) := screen_plane hx _
lemma B_tan {z : Base} (hx : z.2 ∈ S2) (u : V3) : Tan z.2 (C.B z u) :=
  (C.I_plane hx).tangent _

lemma E_block (ω : ℝ × ℝ) (s : ℝ) : skyBlock C.E ω s = skyBlock C.S.Q ω s :=
  block_tangentPart (axes_frame ω) _

lemma I_block (ω : ℝ × ℝ) (s : ℝ) :
    skyBlock C.I ω s = inverse (skyBlock C.S.Q ω s) := by
  rw [← C.E_block]
  exact screen_block (axes_frame ω) (C.E_plane (z := (s,nVec ω.1 ω.2)) (nVec_dot_self _ _))

lemma level {z : Base} (hz : z ∈ tube C.S.T) :
    tangentPart z.2 (C.S.q z) = (dual (C.E z)).comp (C.E z) := by
  rcases z with ⟨s,x⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  let ω := (θ,φ)
  have he := C.E_plane (z := (s,nVec θ φ)) hz.1
  refine map_ext (axes_frame ω) (plane_project hz.1 _) (plane_comp (plane_dual he) he) ?_
  rw [block_tangentPart (axes_frame ω), block_comp (axes_frame ω) _ _ (fun _ => he.tangent _),
    block_dual]
  change skyBlock C.S.q ω s = (skyBlock C.E ω s)ᵀ * skyBlock C.E ω s
  rw [C.E_block, C.S.Q_metric ω hz.2]

lemma det_pos {z : Base} (hz : z ∈ tube C.S.T) : 0 < Screen.det z.2 (C.E z) := by
  rcases z with ⟨s,x⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  rw [map_det (axes_frame (θ,φ)) (C.E_plane hz.1)]
  change 0 < (skyBlock C.E (θ,φ) s).det
  rw [C.E_block]
  exact C.S.Q_positive (θ,φ) hz.2

lemma frame_inverse {z : Base} (hz : z ∈ tube C.S.T) {v : V3} (hv : v ⬝ᵥ z.2 = 0) :
    C.E z (C.I z v) = v :=
  screen_right hz.1 (C.E_plane hz.1) (C.det_pos hz).ne' hv

lemma inverse_frame {z : Base} (hz : z ∈ tube C.S.T) {v : V3} (hv : v ⬝ᵥ z.2 = 0) :
    C.I z (C.E z v) = v :=
  screen_left hz.1 (C.E_plane hz.1) (C.det_pos hz).ne' hv

lemma metric {z : Base} (hz : z ∈ tube C.S.T) (a b : Event) :
    C.M.g (atH z) a b = -(a.1 * b.2.1 + a.2.1 * b.1) +
      C.E z a.2.2 ⬝ᵥ C.E z b.2.2 := by
  rw [C.origin z hz, C.level hz, ContinuousLinearMap.comp_apply, dual_dot]

lemma orthogonal {z : Base} (hz : z ∈ tube C.S.T) {u v : V3} (hu : u ⬝ᵥ z.2 = 0)
    (hv : v ⬝ᵥ z.2 = 0) : C.M.g (atH z) (C.B z u) (C.B z v) = u ⬝ᵥ v := by
  rw [C.metric hz]
  simp [B, horizontal, C.frame_inverse hz hu, C.frame_inverse hz hv]

lemma null_product {z : Base} (hz : z ∈ tube C.S.T) (a : Event) :
    C.M.g (atH z) ell a = -a.2.1 ∧ C.M.g (atH z) other a = -a.1 := by
  simp [C.metric hz, ell, other]

lemma lorentz {z : Base} (hz : z ∈ tube C.S.T) (a : Event) :
    C.M.g (atH z) a a =
      -((a.1+a.2.1)^2 / 2) + (a.1-a.2.1)^2 / 2 + C.E z a.2.2 ⬝ᵥ C.E z a.2.2 := by
  rw [C.metric hz]
  ring

def Future (z : Base) (a : Event) : Prop :=
  Tan z.2 a ∧ 0 ≤ a.1 ∧ 0 ≤ a.2.1 ∧ C.M.g (atH z) a a ≤ 0

def stress (ν : ℝ) (z : Base) (u v : V3) (a : Event) :=
  C.M.einstein ν (atH z) (C.B z u) (C.B z v) ell a

def expansion (z : Base) (u v : V3) :=
  C.M.K (atH z) (C.B z u) other (C.B z u) + C.M.K (atH z) (C.B z v) other (C.B z v)

def Dominant (ν : ℝ) : Prop :=
  ∀ z ∈ tube C.S.T, ∀ u v, Frame u v z.2 → ∀ a, C.Future z a → 0 ≤ C.stress ν z u v a

structure Admissible (ν : ℝ) : Prop where
  dominant : C.Dominant ν
  trapped : ∀ x ∈ S2, ∀ u v, Frame u v x → 0 ≤ C.expansion (0,x) u v

variable (h : C.S.NullConvergence)
local notation "D" => C.data h

lemma E_eq {z : Base} (hx : z.2 ∈ S2) : C.E z = (D).frameE z :=
  ((D).frame_restrict hx z.1).symm

lemma B_eq {z : Base} (hz : z ∈ tube C.S.T) {v : V3} (hv : v ⬝ᵥ z.2 = 0) :
    C.B z v = (D).basis z v := by
  have he := C.frame_inverse hz hv
  rw [C.E_eq h hz.1] at he
  have hd := congrArg ((D).invE z) he
  rw [(D).inv_frame hz ((C.I_plane hz.1).tangent _)] at hd
  exact congrArg horizontal hd

lemma future_eq {z : Base} (hz : z ∈ tube C.S.T) (a : Event) :
    C.Future z a ↔ (D).Future z a := by
  rw [Future, C.metric_eq h hz]
  rfl

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
