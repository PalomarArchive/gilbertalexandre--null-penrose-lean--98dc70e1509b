module

public import NullPenrose.Characteristic.MaxwellCovariance

/-!
# The equality criterion in the fixed affine sky

A fixed-sky extremizer has constant delay and no angular drift.
Keeping the electric and magnetic means separate preserves the
original field throughout the equality theorem.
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

open EM RN.Maxwell
open NullPenrose.ChargedPenrose

namespace EM

def center : Observer := ⟨nVec 0 0,0,nVec_dot_self _ _⟩

lemma center_factor {x : V3} (hx : x ∈ S2) : center.f x = 1 :=
  Boost.fac_zero center.unit hx

lemma center_drift (x : V3) : center.b x = 0 := by
  simp [Observer.b,center,Boost.drift]

theorem center_iff (S : Physical) (D : Field) :
    D.Dyonic S ↔ D.Rest S center := by
  constructor
  · intro h
    refine ⟨h.saturation,?_,h.pressure,?_,?_,h.radiation,?_,?_⟩
    · intro x hx
      rw [center_factor hx,one_mul,h.delay x hx]
    · intro x hx s hs
      rw [center_drift,smul_zero,h.connection x hx s hs]
    · intro x hx s hs
      rw [center_factor hx,one_mul,h.delay x hx,h.energy x hx s hs]
    · intro x hx s hs
      rw [center_factor hx,one_mul,h.delay x hx,h.electric x hx s hs]
    · intro x hx s hs
      rw [center_factor hx,one_mul,h.delay x hx,h.magnetic x hx s hs]
  · intro h
    have he (x : V3) (hx : x ∈ S2) : S.u x = S.aC := by
      rw [← h.delay x hx,center_factor hx,one_mul]
    refine ⟨h.saturation,he,h.pressure,?_,?_,h.radiation,?_,?_⟩
    · intro x hx s hs
      rw [h.connection x hx s hs,center_drift,smul_zero]
    · intro x hx s hs
      rw [h.energy x hx s hs,center_factor hx,one_mul,he x hx]
    · intro x hx s hs
      rw [h.electric x hx s hs,center_factor hx,one_mul,he x hx]
    · intro x hx s hs
      rw [h.magnetic x hx s hs,center_factor hx,one_mul,he x hx]

theorem fixed_charge (S : ScreenMetric) (W : Base → V3) (e p : Base → ℝ)
    (hW : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p)
    (hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x))
    {ν : ℝ} (hc : S.Cross S.intrinsicGauss W e p ν) (D : Field) (hν : 0 ≤ ν)
    (hf : S.ClosedFields D)
    (hm : ∀ w : RN.Angle, ∀ t ∈ Icc 0 (S.T (RN.sky w)), S.remaining W e D w t) :
    SkyMomentum.energy (S.chargedAspect W p D ν) = mCharged ν (S.charge D) S.aC ↔
      ChargedPenrose.ae ν (S.charge D) ≤ S.aC ∧
      S.ChargedFields W e p D ν center.v center.t := by
  have hd := S.dominant_of_remaining W e D hm
  let P := S.induced W e p hW he hp hd hp₀
  have heq : D.Equations P := S.induced_equations W e p hW he hp hd hp₀ D hf hm
  have hh := Field.dyonic_iff heq hν
  rw [← Gauge.energy_eq,Gauge.threshold,center_iff] at hh
  dsimp only [P] at hh
  rw [S.induced_aspect W e p hW he hp hd hp₀ D ν hc,S.induced_charge,S.induced_area] at hh
  rw [hh]
  exact and_congr_right' ⟨S.fields_of_RN W e p hW he hp hd hp₀ hc D center,
    S.RN_of_fields W e p hW he hp hd hp₀ D center⟩

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
