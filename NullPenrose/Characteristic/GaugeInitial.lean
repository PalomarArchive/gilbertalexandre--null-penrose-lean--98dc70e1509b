module

public import NullPenrose.Characteristic.GaugeChart

/-!
# The trapped sign at the initial cut

Both clocks start at zero, so the angular shift vanishes there.
The initial conjugate null expansion transforms by the inverse boost.
No sign condition on a transformed metric is imposed.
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

namespace Input

variable (I : Input)

lemma β_zero (x v : V3) : I.β (0,x) v = 0 := by
  have hd := along (I.τ_C5.of_le (by norm_num)) (0,x) (0,v)
  exact hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => by simp [axis,τ,I.A.clock.lapse.old_zero]))

lemma shift_zero (x : V3) : I.shift (0,x) = 0 := by
  have hh : read (I.β (0,x)) = 0 := funext fun _ => I.β_zero _ _
  rw [shift,hh,map_zero]

lemma n_zero (x : V3) : I.n (0,x) = (I.α (0,x))⁻¹ • other := by
  have he : I.drift (0,x) = other := by simp [drift,I.shift_zero,I.β_zero,other]
  rw [n,he]

lemma horizontal_zero (x v : V3) :
    I.map.D (atH (0,x)) (horizontal v) = horizontal (I.ψ x v) := by
  rw [I.derivative_eq,L,E,I.τ_split]
  simp [horizontal,I.β_zero]

lemma H_zero (x v : V3) : ∃ a : ℝ,
    I.map.H (atH (0,x)) (horizontal v) other = a • other := by
  have hh := (along ((I.α_C5.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 5)).inv
    (fun z => (I.α_pos z).ne')) (0,x) (0,v)).smul_const other
  refine ⟨_, (I.map.line_derivative _ _ _).unique (hh.congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_))⟩
  dsimp only
  rw [show affineLine (atH (0,x)) (horizontal v) t = atH (0, x + t • v) by
    simp [affineLine,horizontal,atH],I.derivative_other,I.n_zero]
  simp [axis]

lemma K_zero {x v : V3} (hx : x ∈ S2) (hv : v ⬝ᵥ x = 0) :
    I.chart.M.K (atH (0,x)) (horizontal v) other (horizontal v) =
      (I.α (0,x))⁻¹ * I.M.K (atH (0,I.φ x)) (horizontal (I.ψ x v)) other
        (horizontal (I.ψ x v)) := by
  have hp := I.map_at (z := (0,x)) hx
  have ht : Tan (atH (0,x)).2.2 (horizontal v) := hv
  have hn := other_tan (atH (0,x)).2.2
  have hz : (0,I.φ x) ∈ tube I.endTime :=
    ⟨I.sky hx,le_rfl,(I.frame.pos _ (I.sky hx)).le⟩
  obtain ⟨a,ha⟩ := I.H_zero x v
  change (I.map.pullback I.M).K _ _ _ _ = _
  rw [hp.koszul I.M ht hn ht,hp.hessian ht hn,ha,I.initial,
    I.horizontal_zero,I.derivative_other,I.n_zero,show inner (horizontal v) other = 0 by
      simp [inner,other],zero_smul,sub_zero,map_smul,smul_apply,(I.frame.basis _ hz).hn]
  simp only [Raw.K,Raw.d,map_smul,smul_apply,smul_eq_mul,show (horizontal (I.ψ x v)).1 = 0 from rfl]
  ring

def initialVector (x v : V3) := horizontal (I.ψ x (I.chart.I (0,x) v))

lemma initialVector_eq (x v : V3) :
    I.map.D (atH (0,x)) (I.chart.B (0,x) v) = I.initialVector x v := I.horizontal_zero _ _

lemma initialValid {x u v : V3} (hx : x ∈ S2) (F : Frame u v x) :
    (Tetrad.standard (I.initialVector x u) (I.initialVector x v)).Valid I.M (atH (0,I.φ x)) := by
  have hz : (0,x) ∈ tube I.chart.S.T := ⟨hx,le_rfl,(I.chart.S.hT _ hx).le⟩
  have hq : (Tetrad.standard (I.chart.B (0,x) u) (I.chart.B (0,x) v)).Valid
      (I.map.pullback I.M) (atH (0,x)) := I.chart.valid hz F
  have h := (I.map_at hx).valid I.M hq
  have hm : (0,I.φ x) ∈ tube I.endTime :=
    ⟨I.sky hx,le_rfl,(I.frame.pos _ (I.sky hx)).le⟩
  have hs := I.frame.basis _ hm
  rw [I.initial] at h
  have hu := h.hu
  have hv := h.hv
  have huu := h.uu
  have huv := h.uv
  have hvv := h.vv
  simp only [Change.frame,Tetrad.map,Tetrad.standard,I.initialVector_eq] at hu hv huu huv hvv
  exact ⟨I.sky hx,ell_tan _,other_tan _,hu,hv,
    (hs.hl ell).trans neg_zero,hs.hl other,
    (hs.hl (I.initialVector x u)).trans neg_zero,(hs.hl (I.initialVector x v)).trans neg_zero,
    (hs.hn other).trans neg_zero,
    (hs.hn (I.initialVector x u)).trans neg_zero,(hs.hn (I.initialVector x v)).trans neg_zero,
    huu,huv,hvv⟩

lemma expansion_zero {x u v : V3} (hx : x ∈ S2) :
    I.chart.expansion (0,x) u v = (I.α (0,x))⁻¹ *
      (I.M.K (atH (0,I.φ x)) (I.initialVector x u) other (I.initialVector x u) +
        I.M.K (atH (0,I.φ x)) (I.initialVector x v) other (I.initialVector x v)) := by
  rw [Chart.expansion,Chart.B,Chart.B,I.K_zero hx ((I.chart.I_plane hx).tangent _),
    I.K_zero hx ((I.chart.I_plane hx).tangent _),mul_add]
  rfl

end Input

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
