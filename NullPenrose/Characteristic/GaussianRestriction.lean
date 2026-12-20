module

public import NullPenrose.Characteristic.GaussianTransport

/-!
# From the four-dimensional Riemann tensor to the horizon commutator

The first two slots are tangent to the horizon. The remaining two slots
are unrestricted tangent vectors of the four-dimensional spacetime.
No assumption on the transverse curvature is needed.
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

variable (C : Chart) (h : C.S.NullConvergence)
local notation "D" => C.data h

lemma symbol_eq {z : Base} (hz : z ∈ tube C.S.T) {b : Event} (hb₀ : b.2.1 = 0)
    (c e : Event) :
    C.M.symbol b c e z =
      flat ((D).cov b ((D).sectionV c) z) ((D).sectionV e z) +
      (c.2.2 ⬝ᵥ z.2) * C.M.Q (atH z) b e := by
  have hf (a : Event) := field_tangent a z hz.1
  have he : (D).lift (atH z) (field e z) = (D).sectionV e z := (D).section_proj hz.1 e
  rw [Raw.symbol, C.koszul h hz (hf b) (hf c) (hf e), he,
    (D).connection_proj hz hb₀, flat_add, flat_smul,
    ← C.angular_metric hz, C.metric_eq h hz]
  rfl

lemma symbol_rate {z : Base} (hz : z ∈ tube C.S.T) {a b c e : Event}
    (ha : Tan z.2 a) (hb : Tan z.2 b) (hc : Tan z.2 c) (hb₀ : b.2.1 = 0) (ha₀ : a.2.1 = 0) :
    fderiv ℝ (C.M.symbol b c e) z (foot a) =
      flat ((D).cov a ((D).cov b ((D).sectionV c)) z) ((D).sectionV e z) +
      flat ((D).connection z b c) ((D).connection z a e) +
      inner a c * C.M.Q (atH z) b e := by
  have hh := (D).cov_C1 b ((D).section_C2 c)
  have hu := (D).section_C1 e
  have hq : ContDiff ℝ 1 (fun z => C.M.Q (atH z) b e) :=
    ((C.M.component_C2 (horizontal b.2.2) (horizontal e.2.2)).of_le
      (by norm_num)).comp atH_smooth
  have hv : ContDiff ℝ 1 (fun z : Base => c.2.2 ⬝ᵥ z.2) :=
    contDiff_dot contDiff_const contDiff_snd
  have hp := hv.mul hq
  have hd := tube_diff (C.M.symbol_C1 b c e) ((flat_C1 hh hu).add hp)
    C.S.time.continuous C.S.hT (fun _ h' => C.symbol_eq h h' hb₀ c e) hz (a := foot a) ha
  rw [hd, fderiv_fun_add ((flat_C1 hh hu).differentiable one_ne_zero z)
    (hp.differentiable one_ne_zero z), add_apply,
    (D).cov_flat hh hu ha ((D).cov_tangent _ _ z hz.1) ((D).section_tangent _ z hz.1),
    (D).cov_section _ ha ha₀, (D).cov_section _ hb hb₀, flat_symm ((D).connection z a e)]
  congr 1
  have h₁ := hasDerivAt_dot (hasDerivAt_const (0:ℝ) c.2.2) (axis_deriv z (foot a)).snd
  rw [along_unique hp (h₁.mul (along hq z (foot a)))]
  change c.2.2 ⬝ᵥ z.2 = 0 at hc
  simp [axis_zero, hc, inner, foot, dotProduct_comm c.2.2 a.2.2]

lemma contraction_eq {z : Base} (hz : z ∈ tube C.S.T) {u v : V3} (F : Frame u v z.2)
    {a b c e : Event} (ha : Tan z.2 a) (hb : Tan z.2 b) (hc : Tan z.2 c) (he : Tan z.2 e) :
    C.M.contraction (atH z) (C.B z u) (C.B z v) a b c e =
      flat ((D).connection z a b) ((D).connection z c e) := by
  have hk (s t : Event) (hs : Tan z.2 s) (ht : Tan z.2 t) {w : V3} (hw : w ⬝ᵥ z.2 = 0) :
      C.M.K (atH z) s t (C.B z w) = ((D).connection z s t).2.2 ⬝ᵥ w := by
    rw [C.koszul h hz hs ht (C.B_tan hz.1 w), C.B_eq h hz hw, (D).basis_lift hz hw]
    simp [Collar.Fields.flat, horizontal]
  have ht : ((D).connection z a b).2.2 ⬝ᵥ z.2 = 0 := (D).connection_tan hz.1 a b
  rw [Raw.contraction, hk a b ha hb F.hux, hk a b ha hb F.hvx, hk c e hc he F.hux,
    hk c e hc he F.hvx, C.koszul h hz ha hb (ell_tan _), C.koszul h hz ha hb (other_tan _),
    C.koszul h hz hc he (ell_tan _), C.koszul h hz hc he (other_tan _)]
  simp only [(D).lift_origin, ell, other, map_zero, Collar.Fields.flat, dotProduct_zero]
  rw [F.dot_eq ((D).connection z a b).2.2 ((D).connection z c e).2.2, ht]
  ring

theorem restriction {z : Base} (hz : z ∈ tube C.S.T) {u v : V3} (F : Frame u v z.2)
    {a b c e : Event} (ha : Tan z.2 a) (hb : Tan z.2 b) (hc : Tan z.2 c) (he : Tan z.2 e)
    (ha₀ : a.2.1 = 0) (hb₀ : b.2.1 = 0) :
    C.M.R (atH z) (C.B z u) (C.B z v) a b c e =
      flat ((D).curvature z a b ((D).sectionV c z)) ((D).sectionV e z) := by
  rw [C.R_diff hz _ _ ha hb hc he ha₀ hb₀, C.symbol_rate h hz ha hb hc hb₀ ha₀,
    C.symbol_rate h hz hb ha hc ha₀ hb₀, C.contraction_eq h hz F ha hc hb he,
    C.contraction_eq h hz F hb hc ha he,
    (D).curvature_eq hz ha hb ha₀ hb₀ ((D).section_C2 c) ((D).section_tangent c), flat_sub]
  ring

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
