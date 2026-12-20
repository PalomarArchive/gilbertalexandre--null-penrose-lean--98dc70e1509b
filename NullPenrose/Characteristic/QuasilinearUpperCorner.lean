module

public import NullPenrose.Characteristic.QuasilinearUpperProject
public import NullPenrose.Restart.CornerActualCongrConservation

/-!
# The mixed coordinate derivative from vanishing corner connection
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Chart Chart.TransverseFamily Matrix
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open scoped Matrix.Norms.Operator

variable {g : Spacetime → Mat} {x : Plane} {L R : LegJet Spacetime}

namespace LegJet

def angular (L : LegJet Spacetime) (z : Parameters) (w : Plane) : Spacetime :=
  fderiv ℝ L.point z (0,w)

def normalDerivative (L : LegJet Spacetime) (g : Spacetime → Mat) (x : Plane) :=
  L.mixed x + transport g (L.point (0,x)) (L.tangent (0,x)) (L.normal (0,x))

def torsion (L : LegJet Spacetime) (g : Spacetime → Mat) (x : Plane) (w : Plane) :=
  pair (g (L.point (0,x))) (L.normal (0,x))
    (fderiv ℝ L.tangent (0,x) (0,w) +
      transport g (L.point (0,x)) (L.angular (0,x) w) (L.tangent (0,x)))

/-- Pointwise hypotheses on one leg at its corner. The normal is taken
with pairing minus one against that leg's affine generator. -/
structure Corner (L : LegJet Spacetime) (g : Spacetime → Mat) (x : Plane) : Prop where
  smooth : L.Smooth (0,x)
  metric : Gauge.Regular g (L.point (0,x))
  affine : HasDerivAt (fun t => L.tangent (t,x))
    (-transport g (L.point (0,x)) (L.tangent (0,x)) (L.tangent (0,x))) 0
  null : ∀ᶠ t in 𝓝 (0:ℝ), pair (g (L.point (t,x))) (L.normal (t,x)) (L.normal (t,x)) = 0
  normalized : ∀ᶠ t in 𝓝 (0:ℝ),
    pair (g (L.point (t,x))) (L.tangent (t,x)) (L.normal (t,x)) = -1
  transverse : ∀ w : Plane, ∀ᶠ t in 𝓝 (0:ℝ),
    pair (g (L.point (t,x))) (L.normal (t,x)) (L.angular (t,x) w) = 0

theorem Smooth.tangent {z : Parameters} (h : L.Smooth z) : ContDiffAt ℝ ∞ L.tangent z :=
  (h.point.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem Smooth.angular {z : Parameters} (h : L.Smooth z) (w : Plane) :
    ContDiffAt ℝ ∞ (fun r => L.angular r w) z :=
  (h.point.fderiv_right (by simp)).clm_apply contDiffAt_const

namespace Corner

variable (h : L.Corner g x)
include h

theorem generator :
    HasDerivAt (fun t => L.point (t,x)) (L.tangent (0,x)) 0 := along h.smooth.point

theorem transverse_velocity :
    HasDerivAt (fun t => L.normal (t,x)) (L.mixed x) 0 := along h.smooth.normal

theorem angular_velocity (w : Plane) : HasDerivAt (fun t => L.angular (t,x) w)
    (fderiv ℝ L.tangent (0,x) (0,w)) 0 := by
  have hd := along (h.smooth.angular w)
  exact hd.congr_deriv (variation_comm h.smooth.point (0,w) (1,0))

theorem normal_pair :
    pair (g (L.point (0,x))) (L.normal (0,x)) (L.normalDerivative g x) = 0 := by
  have hd := energy_deriv (g := g) h.metric h.generator h.transverse_velocity
  have he := hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq h.null)
  exact (mul_eq_zero.mp he).resolve_left two_ne_zero

theorem tangent_pair :
    pair (g (L.point (0,x))) (L.tangent (0,x)) (L.normalDerivative g x) = 0 := by
  have hd := geodesic_pair_deriv (g := g) (γ := fun t => L.point (t,x)) (t := 0)
    (W := fun t => L.tangent (t,x)) (Z := fun t => L.normal (t,x)) h.metric h.generator
    h.affine h.transverse_velocity
  rw [transport_symm h.metric] at hd
  exact hd.unique ((hasDerivAt_const (0:ℝ) (-1:ℝ)).congr_of_eventuallyEq h.normalized)

theorem angular_pair (w : Plane) :
    pair (g (L.point (0,x))) (L.angular (0,x) w) (L.normalDerivative g x) +
      L.torsion g x w = 0 := by
  have hd := pair_deriv (g := g) h.metric h.generator h.transverse_velocity
    (h.angular_velocity w)
  rw [transport_symm h.metric (L.tangent (0,x)) (L.angular (0,x) w),
    pair_swap h.metric _ (L.angular (0,x) w)] at hd
  exact hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (h.transverse w))

end Corner


theorem along_angle {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Parameters → F} (h : ContDiffAt ℝ ∞ A (0,x)) (w : Plane) :
    HasDerivAt (fun t : ℝ => A (0,x + t • w)) (fderiv ℝ A (0,x) (0,w)) 0 := by
  have hw : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x)
  have hp := (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk hw
  have hs : DifferentiableAt ℝ A (0,x + (0:ℝ) • w) := by
    simpa using h.differentiableAt (by simp)
  simpa only [Function.comp_def,zero_smul,add_zero] using
    hs.hasFDerivAt.comp_hasDerivAt _ hp

theorem angular_agree {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : Parameters → F} (ha : ContDiffAt ℝ ∞ A (0,x)) (hb : ContDiffAt ℝ ∞ B (0,x))
    (he : ∀ᶠ y in 𝓝 x, A (0,y) = B (0,y)) (w : Plane) :
    fderiv ℝ A (0,x) (0,w) = fderiv ℝ B (0,x) (0,w) := by
  have ht : Tendsto (fun t : ℝ => x + t • w) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • w) by fun_prop).tendsto 0
  exact (along_angle ha w).unique ((along_angle hb w).congr_of_eventuallyEq (ht.eventually he))

structure Paired (L R : LegJet Spacetime) (g : Spacetime → Mat) (x : Plane) : Prop where
  left : L.Corner g x
  right : R.Corner g x
  position : ∀ᶠ y in 𝓝 x, L.point (0,y) = R.point (0,y)
  forward : ∀ᶠ y in 𝓝 x, L.tangent (0,y) = R.normal (0,y)
  backward : ∀ᶠ y in 𝓝 x, R.tangent (0,y) = L.normal (0,y)
  normalized : ∀ᶠ y in 𝓝 x,
    pair (g (L.point (0,y))) (L.tangent (0,y)) (L.normal (0,y)) = -1

namespace Paired

variable (h : L.Paired R g x)
include h

theorem angular (w : Plane) : L.angular (0,x) w = R.angular (0,x) w :=
  angular_agree h.left.smooth.point h.right.smooth.point h.position w

theorem torsion (w : Plane) : L.torsion g x w + R.torsion g x w = 0 := by
  have ht : Tendsto (fun t : ℝ => x + t • w) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • w) by fun_prop).tendsto 0
  have hh := pair_deriv (g := g)
    (show Gauge.Regular g (L.point (0,x+(0:ℝ) • w)) by simpa using h.left.metric)
    (along_angle h.left.smooth.point w)
    (along_angle h.left.smooth.tangent w) (along_angle h.left.smooth.normal w)
  have he := hh.unique ((hasDerivAt_const (0:ℝ) (-1:ℝ)).congr_of_eventuallyEq
    (ht.eventually h.normalized))
  simp only [zero_smul,add_zero] at he
  rw [pair_swap h.left.metric _ (L.normal (0,x))] at he
  unfold LegJet.torsion
  rw [← h.position.self_of_nhds,← h.forward.self_of_nhds,h.backward.self_of_nhds,
    ← h.angular,angular_agree h.right.smooth.tangent h.left.smooth.normal h.backward]
  exact he


end Paired

def Spans (L : LegJet Spacetime) (x : Plane) : Prop :=
  ∀ z : Spacetime, ∃ a b : ℝ, ∃ w : Plane,
    z = a • L.tangent (0,x) + b • L.normal (0,x) + L.angular (0,x) w

theorem Spans.zero {v : Spacetime} (h : L.Spans x)
    (hg : Gauge.Regular g (L.point (0,x)))
    (ht : pair (g (L.point (0,x))) (L.tangent (0,x)) v = 0)
    (hn : pair (g (L.point (0,x))) (L.normal (0,x)) v = 0)
    (hw : ∀ w, pair (g (L.point (0,x))) (L.angular (0,x) w) v = 0) :
    v = 0 := by
  have hz (z : Spacetime) : pair (g (L.point (0,x))) z v = 0 := by
    obtain ⟨a,b,w,rfl⟩ := h z
    unfold RadialChart.pair at ht hn hw ⊢
    simp only [add_dotProduct,smul_dotProduct,ht,hn,hw,smul_zero,add_zero]
  have hm : g (L.point (0,x)) *ᵥ v = 0 := by
    funext i
    simpa [RadialChart.pair] using hz (Pi.single i 1)
  have he := congrArg (fun w => (g (L.point (0,x)))⁻¹ *ᵥ w) hm
  have hh : (g (L.point (0,x)))⁻¹ * g (L.point (0,x)) = 1 := hg.metricNear.inv_mul
  simpa only [Matrix.mulVec_mulVec,hh,one_mulVec,mulVec_zero] using he

theorem Corner.normalDerivative_zero (h : L.Corner g x) (hs : L.Spans x)
    (hw : ∀ w, L.torsion g x w = 0) : L.normalDerivative g x = 0 := by
  refine hs.zero h.metric h.tangent_pair h.normal_pair ?_
  intro w
  simpa only [hw,add_zero] using h.angular_pair w

theorem Paired.compatible (h : L.Paired R g x) (hs : L.Spans x)
    (hw : ∀ w, L.torsion g x w = 0) : Compatible L R x := by
  have h₀ := h.position.self_of_nhds
  have h₁ := h.forward.self_of_nhds
  have h₂ := h.backward.self_of_nhds
  have hs' : R.Spans x := by
    intro z
    obtain ⟨a,b,w,he⟩ := hs z
    exact ⟨b,a,w,by rw [h₂,← h₁,← h.angular,add_comm (b • _),← he]⟩
  have hl := h.left.normalDerivative_zero hs hw
  have hr := h.right.normalDerivative_zero hs' (fun w => by
    simpa only [hw,zero_add] using h.torsion w)
  refine ⟨h.left.smooth,h.right.smooth,h₀,h₁,h₂,?_⟩
  unfold normalDerivative at hl hr
  rw [← h₀,← h₁,h₂,transport_symm h.left.metric] at hr
  exact add_right_cancel (hl.trans hr.symm)

end LegJet

end NullPenrose.Characteristic.Goursat.Crossing.Upper
