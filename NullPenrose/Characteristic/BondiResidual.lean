module

public import NullPenrose.Characteristic.BondiDuality

/-!
# Source-free luminosity data imply the residual cone in every affine sky

Only original luminosity variables occur in the physical input. Both the
density and the radiative part are obtained by restriction of spacetime
two-forms, with the screen Hodge equations in the original orientation.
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

def density (W : EM.TwoForm) (z : Base3) := W.density z / z.1^2

/-- The intrinsic duality and residual energy conditions in the given chart. -/
structure Source (S : Expansion) (T : Radiation) (W U : EM.TwoForm) (a : ℝ) : Prop where
  field : ∀ r, a < r → ∀ x : Sph, W.ClosedAt (atH (r,pt x))
  companion : ∀ r, a < r → ∀ x : Sph, U.ClosedAt (atH (r,pt x))
  paired : ∀ r, a < r → ∀ x : Sph,
    let z := (r,pt x)
    Dual (reciprocal (S.A z)) (pt x) (U.radiation z) (W.radiation z)
  remaining : ∀ r, a < r → ∀ x : Sph,
    let z := (r,pt x)
    let B := reciprocal (S.A z)
    let p := density U z
    let b := density W z
    Matter.Cone B r (T.j z - focus B r (U.radiation z))
      (T.e z - (p^2 + b^2)) (T.J z - momentum p b (U.radiation z) (W.radiation z))
  radiative : ScaledOrder 1 2 U.radiation
  dual_radiative : ScaledOrder 1 2 W.radiation

variable (O : Observer) (D : Gauge) (W U : EM.TwoForm) (ω : RN.Angle) {s : ℝ}

lemma flux_split (hs : 0 ≤ s) :
    let z := position O D ω s
    flux O D W (s,RN.sky ω) =
      density W z + logSlope O D.R s z.2 ⬝ᵥ W.current z / z.1 := by
  let x := sourceAt O ω
  let z := position O D ω s
  have ht : W.current z ⬝ᵥ pt x = 0 := by
    change crossProduct (W.radiation z) (pt x) ⬝ᵥ pt x = 0
    rw [dotProduct_comm]
    exact dot_cross_self _ _
  have hr : 0 < z.1 := radius_pos O D ω hs
  have hm := Mixed.gradient_height O D hs ht
  change (W.density z + fderiv ℝ (D.tilted O s) (pt x) (W.current z)) / z.1^2 =
    W.density z / z.1^2 + logSlope O D.R s (pt x) ⬝ᵥ W.current z / z.1
  rw [← hm,smul_dotProduct,smul_eq_mul]
  change (W.density z + z.1 * _) / z.1^2 = _
  field_simp

lemma projection (hs : 0 ≤ s) :
    Momentum.project (axes ω) ((radiation O D W U).star (s,RN.sky ω)) =
      screen O ω ((D.scale O s (pt (sourceAt O ω)))⁻¹ • U.radiation (position O D ω s)) := by
  dsimp only [radiation]
  rw [wave_eq O D _ _ hs]
  exact pushOne_project O
    (fun s x => (D.scale O s x)⁻¹ • U.radiation (D.tilted O s x,x)) ω s

variable {O D W U} {S : Expansion} {T : Radiation} {a : ℝ}

set_option maxHeartbeats 650000 in
theorem Source.cone (h : Source S T W U a) (H : Rays O D S T) (hs : 0 ≤ s)
    (hr : a < radius O D ω s) :
    (radiation O D W U).Cone H.smoothData.toComplete ω s := by
  let x := sourceAt O ω
  let z := position O D ω s
  let B := D.cometric O S s (pt x)
  let b := logSlope O D.R s (pt x)
  let L := D.scale O s (pt x)
  let v := U.radiation z
  let w := W.radiation z
  have hp : Matter.Positive B (pt x) := (H.normalized hs x).positive
  have hx := pt_dot_self x
  have hv : v ⬝ᵥ pt x = 0 := tproj_tangent hx _
  have hw : w ⬝ᵥ pt x = 0 := tproj_tangent hx _
  have ht : b ⬝ᵥ pt x = 0 := by
    unfold b
    rw [logSlope,add_dotProduct,neg_dotProduct,smul_dotProduct,
      O.btan hx,tgrad_tan _ _ hx,smul_zero,neg_zero,zero_add]
  have hh : Dual B (pt x) v w := h.paired z.1 hr x
  have hj : T.J z ⬝ᵥ pt x = 0 := (H.matter _ hs x).2
  have hφ : 0 < L := D.scale_pos O _ _
  have hd : 0 < z.1 := radius_pos O D ω hs
  have h₁ : flux O D U (s,RN.sky ω) = electric B b w z.1 (density U z) := by
    rw [flux_split O D U ω hs]
    change density U z + b ⬝ᵥ crossProduct v (pt x) / z.1 = _
    rw [hh.current_electric,dotProduct_comm b,hp.symm]
    rfl
  have h₂ : flux O D W (s,RN.sky ω) = magnetic B b v z.1 (density W z) := by
    rw [flux_split O D W ω hs]
    change density W z + b ⬝ᵥ crossProduct w (pt x) / z.1 = _
    rw [hh.current_magnetic,dotProduct_neg,neg_div,dotProduct_comm b,hp.symm,← sub_eq_add_neg]
    rfl
  have he := hh.transform hp hx ht hv hw hd hj hφ (h.remaining z.1 hr x)
  change Maxwell.Dominant ((H.ray ω).M s)
    (Momentum.project (axes ω) ((radiation O D W U).star (s,RN.sky ω)))
    (H.smoothData.mixed ω s) _ _ (flux O D U (s,RN.sky ω)) (flux O D W (s,RN.sky ω))
  rw [H.projected_mixed,projection O D W U ω hs,h₁,h₂]
  refine dominant ω H hs (v := L⁻¹ • v) (w := L⁻¹ • w) (J := D.mixedFlux O T s (pt x))
    (by rw [smul_dotProduct,hv,smul_zero]) (by rw [smul_dotProduct,hw,smul_zero]) ?_ he
  change crossProduct (L⁻¹ • v) (pt x) = B (L⁻¹ • w)
  simp [hh.current_electric]

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
