module

public import NullPenrose.Uniformization.BondiMaxwellFlux
public import NullPenrose.Uniformization.FGObserverMetric
public import NullPenrose.Characteristic.MaxwellExterior
public import NullPenrose.Characteristic.RadiationWork

/-!
# Pullback of Maxwell fields to the complete affine chart

The angular change and affine clock form a genuine spacetime change of
variables. Along the sheet its derivative sends the radial vector to a
positive luminosity generator and each angular vector to a graph tangent.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Bondi

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky
open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.ShearedFit NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.Characteristic.RotRay NullPenrose.NonzeroImpactAndBalance
open Tensor Horizon Horizon.Gaussian RN
open Collar (atH ell horizontal Tan)
open NullPenrose.ShearedSkyTransport (divZS)

namespace Rest.Affine.Transport

open Luminosity



namespace Light

variable (O : Observer) (D : Gauge) (hc : ContDiff ℝ 4 D.chart)

lemma sky_smooth : ContDiff ℝ 4 O.x := by
  let R : Observer := ⟨O.v,-O.t,O.unit⟩
  have hF : ContDiff ℝ 4 R.f := by simpa using boost_smooth (k := 4) R
  have hN : ContDiff ℝ 4 (Boost.num R.v R.t) :=
    contDiff_id.add (((contDiff_const.mul
      (contDiff_dot contDiff_const contDiff_id)).add contDiff_const).smul contDiff_const)
  exact (hF.inv (fun x => (R.fpos x).ne')).smul hN

def chart : Change where
  f y := (D.fullRadius (y.1,O.x y.2.2) / O.f (O.x y.2.2),y.2.1,O.x y.2.2)
  smooth := by
    have hF : ContDiff ℝ 4 O.f := by simpa using boost_smooth (k := 4) O
    have hx : ContDiff ℝ 4 (fun y : Event => O.x y.2.2) :=
      (sky_smooth O).comp (contDiff_snd.comp contDiff_snd)
    exact (((D.extension_smooth hc).fst.comp (contDiff_fst.prodMk hx)).div
      (hF.comp hx) (fun _ => (O.fpos _).ne')).prodMk ((contDiff_fst.comp contDiff_snd).prodMk hx)

variable {s : ℝ}

lemma at_sky {z : Screen.Base} (hz : z.2 ∈ S2) : (chart O D hc).At (atH z) :=
  ⟨hz,Eventually.of_forall fun _ hp => O.xp hp⟩

lemma on_sheet (hs : 0 ≤ s) (y : V3) :
    (chart O D hc).f (atH (s,y)) = atH (D.tilted O s (O.x y),O.x y) := by
  change (D.fullRadius (s,O.x y) / O.f (O.x y),(0:ℝ),O.x y) = _
  rw [D.full_eq (z := (s,O.x y)) hs]
  rfl

lemma generator (hs : 0 < s) (y : V3) :
    (chart O D hc).D (atH (s,y)) ell = (D.scale O s (O.x y))⁻¹ • ell := by
  let F := chart O D hc
  have h₀ : HasDerivAt (fun t => atH (t,y)) ell s :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const s ((0:ℝ),y))
  have h₁ := ((F.smooth.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt s h₀
  apply h₁.unique
  have h₂ := (D.affine_speed O s (O.x y)).prodMk (hasDerivAt_const s ((0:ℝ),O.x y))
  refine (h₂.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hs] with t ht
    exact on_sheet O D hc (le_of_lt ht) y
  · simp [ell]; rfl

def graphTangent (s : ℝ) (x v : V3) :=
  (fderiv ℝ (D.tilted O s) x v) • ell + horizontal v

lemma angular (hs : 0 ≤ s) (y v : V3) :
    (chart O D hc).D (atH (s,y)) (horizontal v) =
      graphTangent O D s (O.x y) (fderiv ℝ O.x y v) := by
  let F := chart O D hc
  have h₀ := (hasFDerivAt_const (𝕜 := ℝ) s y).prodMk
    ((hasFDerivAt_const (0:ℝ) y).prodMk (hasFDerivAt_id _))
  have h₁ := ((F.smooth.differentiable (by norm_num) _).hasFDerivAt).comp y h₀
  have hx := ((sky_smooth O).differentiable (by norm_num) y).hasFDerivAt
  have h₂ := (((D.tilted_smooth O hs).differentiable (by norm_num) _).hasFDerivAt.comp y hx).prodMk
    ((hasFDerivAt_const (0:ℝ) y).prodMk hx)
  have he := h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall (on_sheet O D hc hs)))
  have hh := congrArg (fun L : V3 →L[ℝ] Event => L v) he
  change F.D (atH (s,y)) (horizontal v) = _ at hh
  rw [show chart O D hc = F from rfl,hh]
  simp [graphTangent,ell,horizontal]

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
