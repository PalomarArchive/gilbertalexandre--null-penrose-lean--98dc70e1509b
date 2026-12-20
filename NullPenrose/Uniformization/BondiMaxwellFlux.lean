module

public import NullPenrose.Uniformization.BondiMaxwellWave
public import NullPenrose.Characteristic.MaxwellTrace

/-!
# Charge of a two-form through a boosted cut

The tangential part of the two-form and the graph-speed term
transform together. Dividing by the squared luminosity radius
gives an observer-independent scalar at the same point of a cut.
Its full area-weighted integral is unchanged by the sky map.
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

open Luminosity NullPenrose.Potential.Schauder

def graphFlux (W : EM.TwoForm) (r : V3 → ℝ) (x : V3) :=
  let z := (r x,x)
  (W.density z + fderiv ℝ r x (W.current z)) / r x ^ 2

def initialFlux (C : Cut) (W : EM.TwoForm) := graphFlux W C.radius

def flux (O : Observer) (D : Gauge) (W : EM.TwoForm) (u : Base3) :=
  graphFlux W (D.tilted O u.1) (O.x u.2)

lemma initialFlux_continuous (C : Cut) (W : EM.TwoForm) : Continuous (initialFlux C W) := by
  have hh := C.smooth.continuous.prodMk continuous_id
  exact ((W.density_C2.continuous.comp hh).add
    ((C.smooth.continuous_fderiv (by norm_num)).clm_apply
      (W.current_C2.continuous.comp hh))).div
        (C.smooth.continuous.pow 2) (fun x => (sq_pos_of_pos (C.positive x)).ne')

lemma flux_continuous (O : Observer) (D : Gauge) (W : EM.TwoForm) :
    ContinuousOn (flux O D W) (Ici 0 ×ˢ S2) := by
  rintro ⟨s,y⟩ ⟨hs,-⟩
  let x := O.x y
  have h := D.tilted_section O hs x
  have h₁ := h.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have hz := h₁.prod SectionAt.point
  have hF : SectionAt 1 (fun t => graphFlux W (D.tilted O t)) (s,x) := by
    have hL := (hz.comp (W.density_C2.of_le (by norm_num))).add
      ((h.spatial_deriv (by norm_num)).clm (hz.comp (W.current_C2.of_le (by norm_num))))
    exact (hL.div (h₁.mul h₁) hs (mul_self_ne_zero.mpr (D.tilted_positive O hs _).ne')).congr
      (by intro t ht z; simp only [graphFlux,pow_two])
  obtain ⟨f,hf,he⟩ := hF
  have hb := (backwards_smooth O).continuous
  have hc := hf.continuousAt.comp (f := backwards O) (x := (s,y)) hb.continuousAt
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (he.self_of_nhds hs)
  filter_upwards [self_mem_nhdsWithin, ((hb.tendsto (s,y)).eventually he).filter_mono
    nhdsWithin_le_nhds] with p hp hq
  exact hq hp.1

variable {X : Luminosity.Fields} {p : Ex} {a : ℝ} (C : Cut) (O : Observer)
  (Y : Smooth.Orders X) (h : X.Solves p a) (d : SkyFamily.Differentiated X)
  (ha : ∀ x : Sph, a < C.radius (pt x))

theorem charge_eq {F : Base3 → ℝ} {G : V3 → ℝ} (hg : Continuous G)
    (hF : ∀ ω, F (0,RN.sky ω) = G (pt (sourceAt O ω))) :
    (∫ ω, ((data C O Y h d ha).X ω).ρ 0 * F (0,RN.sky ω) ∂skyProb) =
      ∫ x, C.radius (pt x) ^ 2 * G (pt x) ∂skyMeasure := by
  let D := SkyFamily.affine C O Y h d
  have hm : Avg (fun y => D.radius O 0 y ^ 2 * G (pt ((Rest.sky O).symm y)))
      (∫ x, C.radius (pt x) ^ 2 * G (pt x) ∂skyMeasure) := by
    rw [weighted_average_iff O]
    have hi := integrable_of_cont (((C.smooth.continuous.comp continuous_pt).pow 2).mul
      (hg.comp continuous_pt))
    refine (Avg.of_int hi).congr (fun x => ?_) rfl
    rw [Gauge.radius,Homeomorph.symm_apply_apply,Gauge.R,Bundle.sectionRadius,Ray.radius_zero]
    change C.radius (pt x)^2 * G (pt x) = weight O x * ((C.origin O (pt x))^2 * G (pt x))
    rw [Cut.origin,weight,factor,mul_pow,←mul_assoc,inv_mul_cancel_left₀
      (sq_pos_of_pos (O.fpos _)).ne']
  have he := hm.eq
  rw [integral_skyMeasure hm.int.aestronglyMeasurable] at he
  change (∫ ω, ((rays_of_fields C O Y h d ha).ray ω).ρ 0 * F (0,RN.sky ω) ∂skyProb) = _
  simp_rw [(rays_of_fields C O Y h d ha).ray_density _ le_rfl,hF]
  exact he

lemma boost_flux (W : EM.TwoForm) :
    (∫ ω, ((data C O Y h d ha).X ω).ρ 0 *
      flux O (SkyFamily.affine C O Y h d) W (0,RN.sky ω) ∂skyProb) =
      ∫ x, C.radius (pt x) ^ 2 * initialFlux C W (pt x) ∂skyMeasure := by
  apply charge_eq C O Y h d ha (initialFlux_continuous C W)
  intro ω
  have he : (SkyFamily.affine C O Y h d).tilted O 0 = C.radius :=
    funext (C.initial O (S := Y.expansion h) d.toOrders.kappa)
  change graphFlux W ((SkyFamily.affine C O Y h d).tilted O 0) (O.x (RN.sky ω)) = _
  rw [he,sourceAt_pt]
  rfl

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
