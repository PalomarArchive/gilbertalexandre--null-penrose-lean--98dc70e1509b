module

public import NullPenrose.Uniformization.FGGaussianStress

/-!
# Continuity of frame contractions

These local statements allow a new orthonormal frame at each base point
when defining the scalar source fields on a Gaussian null sheet.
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
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace Local

local instance : NormedAddCommGroup (Event →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := Event) (F := Form) (σ₁₂ := RingHom.id ℝ)
local instance : NormedSpace ℝ (Event →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedSpace (E := Event) (F := Form) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
local instance : NormedAddCommGroup (Event →L[ℝ] Event →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := Event) (F := Event →L[ℝ] Form)
    (σ₁₂ := RingHom.id ℝ)


variable {X : Type*} [TopologicalSpace X] {p : X}
  {y a b c e u v : X → Event} (M : Raw)

lemma g (hy : ContinuousAt y p) (ha : ContinuousAt a p) (hb : ContinuousAt b p) :
    ContinuousAt (fun x => M.g (y x) (a x) (b x)) p :=
  ((M.smooth.continuous.continuousAt.comp hy).clm_apply ha).clm_apply hb

lemma d (hy : ContinuousAt y p) (ha : ContinuousAt a p) (hb : ContinuousAt b p)
    (hc : ContinuousAt c p) :
    ContinuousAt (fun x => M.d (y x) (a x) (b x) (c x)) p :=
  (((M.smooth_d.continuous.continuousAt.comp hy).clm_apply ha).clm_apply hb).clm_apply hc

lemma dd (hy : ContinuousAt y p) (ha : ContinuousAt a p) (hb : ContinuousAt b p)
    (hc : ContinuousAt c p) (he : ContinuousAt e p) :
    ContinuousAt (fun x => M.dd (y x) (a x) (b x) (c x) (e x)) p :=
  ((((M.smooth_d.continuous_fderiv (by norm_num) |>.continuousAt.comp hy).clm_apply ha).clm_apply
    hb).clm_apply hc).clm_apply he

lemma K (hy : ContinuousAt y p) (ha : ContinuousAt a p) (hb : ContinuousAt b p)
    (hc : ContinuousAt c p) :
    ContinuousAt (fun x => M.K (y x) (a x) (b x) (c x)) p :=
  (((d M hy ha hb hc).add (d M hy hb ha hc)).sub (d M hy hc ha hb)).div_const _

lemma horiz (ha : ContinuousAt a p) :
    ContinuousAt (fun x => horizontal (a x).2.2) p :=
  continuousAt_const.prodMk (continuousAt_const.prodMk ha.snd.snd)

lemma prod (ha : ContinuousAt a p) (hb : ContinuousAt b p) :
    ContinuousAt (fun x => Gaussian.inner (a x) (b x)) p := by
  have he (i : Fin 3) := (((continuous_apply i).continuousAt.comp ha.snd.snd).mul
    ((continuous_apply i).continuousAt.comp hb.snd.snd))
  simp only [Gaussian.inner,dot3]
  exact ((he 0).add (he 1)).add (he 2)

lemma Q (hy : ContinuousAt y p) (ha : ContinuousAt a p) (hb : ContinuousAt b p) :
    ContinuousAt (fun x => M.Q (y x) (a x) (b x)) p := g M hy (horiz ha) (horiz hb)

lemma G (hy : ContinuousAt y p) (ha : ContinuousAt a p) (hb : ContinuousAt b p)
    (hc : ContinuousAt c p) (he : ContinuousAt e p) :
    ContinuousAt (fun x => M.G (y x) (a x) (b x) (c x) (e x)) p :=
  (dd M hy ha hb hc he).sub ((prod ha hb).mul (d M hy (horiz hy) hc he))

lemma contraction (hy : ContinuousAt y p) (hu : ContinuousAt u p) (hv : ContinuousAt v p)
    (ha : ContinuousAt a p) (hb : ContinuousAt b p) (hc : ContinuousAt c p)
    (he : ContinuousAt e p) :
    ContinuousAt (fun x => (Tetrad.standard (u x) (v x)).contract
      (M.K (y x) (a x) (b x)) (M.K (y x) (c x) (e x))) p :=
  ((((K M hy ha hb hu).mul (K M hy hc he hu)).add ((K M hy ha hb hv).mul
    (K M hy hc he hv))).sub ((K M hy ha hb continuousAt_const).mul
      (K M hy hc he continuousAt_const))).sub ((K M hy ha hb continuousAt_const).mul
        (K M hy hc he continuousAt_const))

lemma R (hy : ContinuousAt y p) (hu : ContinuousAt u p) (hv : ContinuousAt v p)
    (ha : ContinuousAt a p) (hb : ContinuousAt b p) (hc : ContinuousAt c p)
    (he : ContinuousAt e p) :
    ContinuousAt (fun x => (Tetrad.standard (u x) (v x)).R M (y x)
      (a x) (b x) (c x) (e x)) p := by
  have h₁ := ((((G M hy ha hc hb he).add (G M hy hb he ha hc)).sub
    (G M hy ha he hb hc)).sub (G M hy hb hc ha he)).div_const (2:ℝ)
  have h₂ := ((((prod hb hc).mul (Q M hy ha he)).sub ((prod ha hc).mul
    (Q M hy hb he))).add ((prod ha he).mul (Q M hy hb hc))).sub ((prod hb he).mul (Q M hy ha hc))
  exact ((h₁.add h₂).add (contraction M hy hu hv ha hc hb he)).sub
    (contraction M hy hu hv hb hc ha he)

lemma ricci (hy : ContinuousAt y p) (hu : ContinuousAt u p) (hv : ContinuousAt v p)
    (ha : ContinuousAt a p) (hb : ContinuousAt b p) :
    ContinuousAt (fun x => (Tetrad.standard (u x) (v x)).ricci M (y x) (a x) (b x)) p :=
  (((R M hy hu hv hu ha hb hu).add (R M hy hu hv hv ha hb hv)).sub
    (R M hy hu hv continuousAt_const ha hb continuousAt_const)).sub
      (R M hy hu hv continuousAt_const ha hb continuousAt_const)

lemma scalar (hy : ContinuousAt y p) (hu : ContinuousAt u p) (hv : ContinuousAt v p) :
    ContinuousAt (fun x => (Tetrad.standard (u x) (v x)).scalar M (y x)) p :=
  (((ricci M hy hu hv hu hu).add (ricci M hy hu hv hv hv)).sub
    (ricci M hy hu hv continuousAt_const continuousAt_const)).sub
      (ricci M hy hu hv continuousAt_const continuousAt_const)

lemma einstein (hy : ContinuousAt y p) (hu : ContinuousAt u p) (hv : ContinuousAt v p)
    (ν : ℝ) :
    ContinuousAt (fun x => (Tetrad.standard (u x) (v x)).einstein M ν (y x) ell other) p :=
  (ricci M hy hu hv continuousAt_const continuousAt_const).sub
    ((((scalar M hy hu hv).div_const 2).add continuousAt_const).mul
      (g M hy continuousAt_const continuousAt_const))

end Local
end GaussianEnd

end NullPenrose.Uniformization.FG
end
