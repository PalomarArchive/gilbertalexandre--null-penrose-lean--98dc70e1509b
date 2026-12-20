module

public import NullPenrose.Uniformization.BondiGraphReading
public import NullPenrose.Uniformization.BondiIntrinsic

/-!
# Locality of the affine level sets above a luminosity graph

The recovered levels and the logarithmic derivative of the affine lapse are
independent of the smooth extension behind the initial cut. Only the values of
the nonaffinity along each outgoing generator enter the inverse integral.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

open Reading Luminosity NullPenrose.Potential.Schauder

namespace Locality

variable {X Y : Luminosity.Fields} {C : Cut} (O : Observer)
  {s : ℝ} {x : Sph} (d : SkyFamily.Differentiated X) (e : SkyFamily.Differentiated Y)

def gauge (C : Cut) (O : Observer) (X : Luminosity.Fields) (d : SkyFamily.Differentiated X) :
    Gauge where
  origin := C.origin O
  positive y := mul_pos (O.fpos y) (C.positive y)
  smooth := O.f_C2.mul (C.smooth.of_le (by norm_num))
  κ z := (O.f z.2)⁻¹ * X.kappa (z.1 / O.f z.2) z.2
  order := ((d.toOrders.kappa.divided O).of_le (by decide : 2 ≤ 4)).second

include d in
lemma radius (C : Cut) : (gauge C O X d).R = levelR C O X := by
  funext s x
  let B := (gauge C O X d).rays x
  change B.radius s = Function.invFun B.coordinate s
  exact B.coordinate_strict.injective ((B.coord_radius s).trans
    (Function.invFun_eq ⟨_,B.coord_radius s⟩).symm)

def primitiveLog (C : Cut) (O : Observer) (X : Luminosity.Fields) (s : ℝ) (x : V3) :=
  log (lapse C O X x (levelR C O X s x))

include d

lemma radius_diff (C : Cut) (hs : 0 ≤ s) : Differentiable ℝ (levelR C O X s) := by
  rw [←radius O d]
  exact ((gauge C O X d).radius_smooth hs).differentiable (by norm_num)

lemma primitiveLog_diff (C : Cut) (hs : 0 ≤ s) :
    Differentiable ℝ (primitiveLog C O X s) := by
  let D := gauge C O X d
  have he : primitiveLog C O X s = D.logLapse s := by
    unfold primitiveLog
    rw [←radius O d]
    rfl
  rw [he,D.logLapse_eq hs]
  exact (((D.order.integrate (by decide : 0 < 2)).smooth.differentiable
    (by norm_num)).comp ((D.graph_smooth hs).differentiable (by norm_num))).neg

lemma tilted_diff (C : Cut) (hs : 0 ≤ s) : Differentiable ℝ (Reading.Tilt C O X s) := by
  unfold Reading.Tilt
  rw [←radius O d]
  exact ((gauge C O X d).tilted_smooth O hs).differentiable (by norm_num)

lemma covered (C : Cut) (hs : 0 ≤ s) (x : V3) : C.radius x ≤ Reading.Tilt C O X s x := by
  unfold Reading.Tilt
  rw [←radius O d]
  apply (le_div_iff₀ (O.fpos _)).mpr
  rw [mul_comm]
  exact ((gauge C O X d).rays _).radius_ge hs

omit d

variable (h : X.IdenticalAbove Y C)
include h

lemma lapse_eq (x : Sph) (R : ℝ) :
    lapse C O X (pt x) R = lapse C O Y (pt x) R := by
  unfold lapse
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have lt : O.f (pt x) * C.radius (pt x) < t :=
    (le_max_left _ R).trans_lt ht
  have hl : C.radius (pt x) ≤ t / O.f (pt x) :=
    (le_div_iff₀ (O.fpos _)).mpr ((mul_comm _ _).trans_le lt.le)
  dsimp only
  rw [h.kappa _ x hl]

lemma level_eq (s : ℝ) (x : Sph) :
    levelR C O X s (pt x) = levelR C O Y s (pt x) := by
  unfold levelR
  rw [funext (lapse_eq O h x)]

lemma tilt_eq (s : ℝ) (x : Sph) : Reading.Tilt C O X s (pt x) = Reading.Tilt C O Y s (pt x) := by
  rw [Reading.Tilt,Reading.Tilt,level_eq O h]

lemma factor_eq (s : ℝ) (x : Sph) : Factor C O X s (pt x) = Factor C O Y s (pt x) := by
  rw [Factor,Factor,level_eq O h,lapse_eq O h]

include d e

lemma primitiveLog_deriv (hs : 0 ≤ s) {u : V3} (hu : u ⬝ᵥ pt x = 0) :
    fderiv ℝ (primitiveLog C O X s) (pt x) u =
      fderiv ℝ (primitiveLog C O Y s) (pt x) u := by
  apply tangent_congr _ (primitiveLog_diff O d C hs _) (primitiveLog_diff O e C hs _) hu
  intro y
  rw [primitiveLog,primitiveLog,level_eq O h,lapse_eq O h]

lemma graphFlux_eq (W : EM.TwoForm) (hs : 0 ≤ s) (x : Sph) :
    graphFlux W (Reading.Tilt C O X s) (pt x) =
      graphFlux W (Reading.Tilt C O Y s) (pt x) := by
  unfold graphFlux
  dsimp only
  rw [tilt_eq O h]
  have he : W.current (Reading.Tilt C O Y s (pt x),pt x) ⬝ᵥ pt x = 0 := by
    rw [W.current_dot]
    simp [Collar.horizontal]
    exact map_zero _
  rw [tangent_congr (tilt_eq O h s) (tilted_diff O d C hs _) (tilted_diff O e C hs _)
    he]

lemma slope_eq (hs : 0 ≤ s) (x : Sph) :
    logSlope O (levelR C O X) s (pt x) = logSlope O (levelR C O Y) s (pt x) := by
  rw [logSlope,logSlope,level_eq O h]
  suffices he : tgrad (levelR C O X s) (pt x) = tgrad (levelR C O Y s) (pt x) by rw [he]
  obtain ⟨u,v,F⟩ := CK.frame_at (pt_dot_self x)
  have he {w : V3} (hw : w ⬝ᵥ pt x = 0) :
      tgrad (levelR C O X s) (pt x) ⬝ᵥ w = tgrad (levelR C O Y s) (pt x) ⬝ᵥ w := by
    rw [tgrad,tgrad,tproj_dot_tan hw,tproj_dot_tan hw,grad_dot,grad_dot]
    exact tangent_congr (level_eq O h s) (radius_diff O d C hs _) (radius_diff O e C hs _) hw
  rw [F.decomp (tgrad _ _),F.decomp (tgrad (levelR C O Y s) _),
    he F.hux,he F.hvx,tgrad_tan _ _ (pt_dot_self x),tgrad_tan _ _ (pt_dot_self x)]

omit d e

lemma shape_eq {r : ℝ} (hr : C.radius (pt x) ≤ r) (u : V3) :
    Reading.shape X r (pt x) u = Reading.shape Y r (pt x) u := by
  let F (A : Luminosity.Fields) (z : Base3) := Smooth.deviation A z u
  have hF (A : Luminosity.Fields) : ContDiff ℝ 1 (F A) := by
    have he : ContDiff ℝ 1 (Smooth.deviation A) :=
      Smooth.matrix.contDiff.comp (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
        Luminosity.Fields.MatchesAbove.perturb_smooth A i j 1)
    exact he.clm_apply contDiff_const
  have hh (A : Luminosity.Fields) : HasDerivWithinAt (fun t => F A (t,pt x))
      (fderiv ℝ (F A) (r,pt x) (1,0)) (Ici r) r :=
    (((hF A).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r (pt x)))).hasDerivWithinAt
  have hi := (hh Y).congr (f₁ := fun t => F X (t,pt x))
    (fun t ht => congrArg (· u) (h.screen _ x (hr.trans ht))) (congrArg (· u) (h.screen _ x hr))
  have he := ((hh X).derivWithin (uniqueDiffWithinAt_Ici r)).symm.trans
    (hi.derivWithin (uniqueDiffWithinAt_Ici r))
  change r⁻¹ • u + (1/2:ℝ) • (fderiv ℝ (F X) (r,pt x) (1,0) -
    (Smooth.deviation X (r,pt x) (fderiv ℝ (F X) (r,pt x) (1,0)) -
      (∑ i, Smooth.deviation X (r,pt x) (Pi.single i 1) i) • (fderiv ℝ (F X) (r,pt x) (1,0)))) = _
  rw [h.screen _ x hr,he]
  rfl

variable {θ : Voltage} (Z : Test θ) (ω : RN.Angle)

include d

lemma cutMetric_eq (hs : 0 ≤ s) :
    cutMetric C O X Z ω s = cutMetric C O Y Z ω s := by
  let x := sourceAt O ω
  have hf := h _ x (covered O d C hs (pt x))
  have hv (v : V3) : angularMetric X (pt x) (Reading.Tilt C O X s (pt x)) v =
      angularMetric Y (pt x) (Reading.Tilt C O X s (pt x)) v := by
    simp only [angularMetric,hf.metric]
  ext i j
  change levelR C O X s (pt x) ^ 2 *
      (angularMetric X (pt x) (Reading.Tilt C O X s (pt x)) (axesBack O Z ω j) ⬝ᵥ
      axesBack O Z ω i) = _
  rw [hv,level_eq O h,tilt_eq O h]
  rfl

include e

lemma cutConnection_eq (hs : 0 ≤ s) :
    cutConnection C O X Z ω s = cutConnection C O Y Z ω s := by
  let x := sourceAt O ω
  let r := Reading.Tilt C O X s (pt x)
  have hr := covered O d C hs (pt x)
  have hw : Smooth.connection X (r,pt x) = Smooth.connection Y (r,pt x) :=
    funext (h _ x hr).connection
  ext i
  let u := axesBack O Z ω i
  let v := r • logSlope O (levelR C O X) s (pt x)
  change O.f (pt x) * (Smooth.connection X (r,pt x) ⬝ᵥ u +
    X.kappa r (pt x) * (v ⬝ᵥ u) - (v ⬝ᵥ Reading.shape X r (pt x) u) - (O.b (pt x) ⬝ᵥ u) -
    fderiv ℝ (primitiveLog C O X s) (pt x) u) = _
  rw [hw,h.kappa _ x hr,shape_eq h hr,primitiveLog_deriv O d e h hs (back_tangent O Z ω i)]
  dsimp only [v,r]
  rw [slope_eq O d e h hs x,tilt_eq O h s x]
  rfl

lemma matching (ψ : V3 → ℝ) : Matches C O X Z ψ ↔ Matches C O Y Z ψ := by
  simp only [Matches]
  refine and_congr_right fun _ => forall_congr' fun η => forall_congr' fun t =>
    forall_congr' fun ht => ?_
  rw [cutMetric_eq O d h Z η ht,cutConnection_eq O d e h Z η ht]

lemma signal (W U : EM.TwoForm) (ψ : V3 → ℝ) (hs : 0 < s) :
    Signal C O X Z W U ψ ω s ↔ Signal C O Y Z W U ψ ω s := by
  let x := sourceAt O ω
  have hr := covered O d C hs.le (pt x)
  have hf := h _ x hr
  have hi (u : V3) : inverseAt X (Reading.Tilt C O X s (pt x)) (pt x) u =
      inverseAt Y (Reading.Tilt C O X s (pt x)) (pt x) u := by
    simp only [inverseAt,hf.metric]
  have hY : O.x (RN.sky ω) = pt x := rfl
  simp only [Signal,Reading.Star,Reading.Focus,Reading.Energy,hY,graphFlux_eq O d e h _ hs.le x,
    Locality.factor_eq O h s x,hi,hf.incoming,hf.mixed,hf.outgoing,slope_eq O d e h hs.le x]
  rw [tilt_eq O h s x]

omit d e in
lemma vacuum : Vacuum X C ↔ Vacuum Y C := by
  refine forall_congr' fun y => forall_congr' fun r => forall_congr' fun hr => ?_
  have hh := h _ y hr
  change X.j.val (r,pt y) = 0 ∧ X.e.val (r,pt y) = 0 ∧
      (∀ i, (X.J i).val (r,pt y) = 0) ↔ _
  simp only [hh.outgoing,hh.incoming,hh.mixed]
  rfl

lemma charged (P : Four) (W U : EM.TwoForm)
    (hg : ∀ x : Sph, Compact.graphPressure X C (pt x) = Compact.graphPressure Y C (pt x)) :
    OnGraph.SmoothPullback C X P W U ↔ OnGraph.SmoothPullback C Y P W U := by
  simp only [OnGraph.SmoothPullback,hg,matching _ d e h]
  refine exists_congr fun c => exists_congr fun k => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun B =>
    and_congr_right fun _ => exists_congr fun t => exists_congr fun Z => exists_congr fun ψ => ?_
  repeat' (apply and_congr_right; intro)
  exact forall_congr' fun η => forall_congr' fun _ => forall_congr' fun hs =>
    signal B d e h Z η _ _ ψ hs

end Locality

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
