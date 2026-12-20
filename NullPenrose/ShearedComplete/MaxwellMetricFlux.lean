module

public import NullPenrose.ShearedComplete.MaxwellMetric

/-!
# The two Maxwell equations and fluxes on a metric sheet
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality



namespace ScreenMetric

open RN.Maxwell
open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)
open RN.Maxwell.Field
open RN
open Observer (n_unit)

variable (S : ScreenMetric) (W : Base → V3) (e p : Base → ℝ)
    (hW : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p)
    (hd : S.Dominant W e) (hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x))
    (D : Maxwell.Field) (ω : RN.Angle) {s : ℝ}

local notation "P" => S.induced W e p hW he hp hd hp₀

def fieldFlux (z : Base) := crossProduct (D.t z) z.2

def ClosedFields : Prop :=
  ∀ ω : RN.Angle, ∀ s ∈ Ioo 0 (S.T (sky ω)),
    HasDerivAt (fun t => S.rawVolume (t,sky ω) * D.p (t,sky ω))
      (jdiv (S.rawJ D.t) s ω.1 ω.2) s ∧
    HasDerivAt (fun t => S.rawVolume (t,sky ω) * D.b (t,sky ω))
      (jdiv (fieldFlux D) s ω.1 ω.2) s

lemma induced_electric (hs : s ∈ Icc 0 (S.T (sky ω))) :
    Maxwell.current (D.star (P)) s (sky ω) = S.rawJ D.t (s,sky ω) :=
  (D.raised (P) s (n_unit ω)).trans (S.induced_raised W e p hW he hp hd hp₀ ω hs D.t)

lemma div_electric (hs : s ∈ Ioo 0 (S.T (sky ω))) :
    divZS (Maxwell.current (D.star (P))) s ω = jdiv (S.rawJ D.t) s ω.1 ω.2 := by
  obtain ⟨A,hA,hnear⟩ := S.extend_flux D.t (D.ht.of_le (by norm_num))
  have hc : ContDiff ℝ 1 (Maxwell.current (D.star (P)) s) :=
    Horizon.cross_smooth (contDiff_slice ((D.smooth_star (P)).of_le (by norm_num)) s)
      contDiff_id
  have he : ∀ θ φ, s < S.T (nVec θ φ) →
      Maxwell.current (D.star (P)) s (nVec θ φ) = A (s,nVec θ φ) :=
    fun θ φ ht => (S.induced_electric W e p hW he hp hd hp₀ D (θ,φ) ⟨hs.1.le,ht.le⟩).trans
      (hnear (s,nVec θ φ) ⟨nVec_dot_self _ _,hs.1.le,ht.le⟩).eq_of_nhds.symm
  have hz : (s,nVec ω.1 ω.2) ∈ tube S.T := ⟨nVec_dot_self _ _,Ioo_subset_Icc_self hs⟩
  have hh : jdiv A s ω.1 ω.2 = jdiv (S.rawJ D.t) s ω.1 ω.2 := by
    rw [jdiv,jdiv,(hnear _ hz).fderiv_eq (𝕜 := ℝ)]
  rw [← hh,jdiv_slice hA]
  exact divS_cap hc (contDiff_slice hA s) S.time.continuous he hs.2

lemma div_magnetic :
    divZS (Maxwell.current D.t) s ω = jdiv (fieldFlux D) s ω.1 ω.2 := by
  have hc : ContDiff ℝ 1 (fieldFlux D) :=
    Horizon.cross_smooth (D.ht.of_le (by norm_num)) contDiff_snd
  exact (jdiv_slice hc s ω.1 ω.2).symm

lemma induced_density (f : Base → ℝ) (hs : s ∈ Ioo 0 (S.T (sky ω))) :
    (fun t => density (P) f t (sky ω)) =ᶠ[𝓝 s]
      fun t => S.rawVolume (t,sky ω) * f (t,sky ω) := by
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  rw [density,S.induced_volume W e p hW he hp hd hp₀ ω (Ioo_subset_Icc_self ht)]

theorem induced_equations (hf : S.ClosedFields D)
    (hm : ∀ w : RN.Angle, ∀ t ∈ Icc 0 (S.T (sky w)), S.remaining W e D w t) :
    D.Equations (P) := by
  refine ⟨?_,?_,?_⟩
  · intro w t ht hp'
    have hs : t ∈ Ioo 0 (S.T (sky w)) := ⟨ht,hp'⟩
    rw [S.div_electric W e p hW he hp hd hp₀ D w hs]
    exact (hf w t hs).1.congr_of_eventuallyEq
      (S.induced_density W e p hW he hp hd hp₀ w D.p hs)
  · intro w t ht hp'
    have hs : t ∈ Ioo 0 (S.T (sky w)) := ⟨ht,hp'⟩
    rw [div_magnetic]
    exact (hf w t hs).2.congr_of_eventuallyEq
      (S.induced_density W e p hW he hp hd hp₀ w D.b hs)
  · intro w t ht
    rw [S.induced_graph W e p hW he hp hd hp₀ w] at ht
    exact (S.induced_DEC W e p hW he hp hd hp₀ D w ht).mpr (hm w t ht)

def fluxMean (f : Base → ℝ) :=
  ∫ w : RN.Angle, S.rawVolume (0,sky w) * f (0,sky w) ∂skyProb

def charge := √(S.fluxMean D.p ^ 2 + S.fluxMean D.b ^ 2)

lemma induced_mean (f : Base → ℝ) :
    (∫ w, density (P) f 0 (sky w) ∂skyProb) = S.fluxMean f := by
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  dsimp only [density]
  rw [S.induced_volume W e p hW he hp hd hp₀ w ⟨le_rfl,(S.hT _ (n_unit w)).le⟩]

lemma induced_charge : D.totalCharge (P) = S.charge D := by
  rw [totalCharge,Maxwell.Field.Q,magneticCharge,charge,S.induced_mean,S.induced_mean]

def fieldTrace (f : Base → ℝ) (V : Base → V3) (x : V3) :=
  let z := (S.T x,x)
  S.rawVolume z * f z + fderiv ℝ S.T x (V z)

def potential (x : V3) :=
  (S.fieldTrace D.p (S.rawJ D.t) x ^ 2 + S.fieldTrace D.b (fieldFlux D) x ^ 2) / S.R x

theorem induced_potential :
    Maxwell.Gauge.tail (P) D ω.1 ω.2 = S.potential D (sky ω) := by
  have ht : S.T (sky ω) ∈ Icc 0 (S.T (sky ω)) := ⟨(S.hT _ (n_unit ω)).le,le_rfl⟩
  have h : (P).T (sky ω) + (P).u (sky ω) = S.R (sky ω) := by
    change S.T _ + (S.R _ - S.T _) = _
    ring
  change D.H (P) (sky ω) / _ = _
  erw [h,Maxwell.Field.H,ge,gm,Maxwell.Field.trace,Maxwell.Field.trace,density,density]
  change ( ((P).q (S.T (sky ω),sky ω) * D.p _ +
            fderiv ℝ S.T _ (Maxwell.current (D.star (P)) (S.T (sky ω)) (sky ω))) ^ 2 +
           ((P).q (S.T (sky ω),sky ω) * D.b _ + _) ^ 2) / _ = _
  rw [S.induced_volume W e p hW he hp hd hp₀ ω ht,S.induced_electric W e p hW he hp hd hp₀ D ω ht]
  rfl

def chargedAspect (ν θ φ : ℝ) := S.rawMeasured W p ν θ φ + S.potential D (nVec θ φ)

lemma induced_aspect (ν : ℝ) (hc : S.Cross S.intrinsicGauss W e p ν) :
    Maxwell.Gauge.measured (P) D ν = S.chargedAspect W p D ν := by
  funext θ φ
  rw [Maxwell.Gauge.measured,S.intrinsic_measured W e p hW he hp hd hp₀ ν hc,chargedAspect]
  exact congrArg (_ + ·) (S.induced_potential W e p hW he hp hd hp₀ D (θ,φ))

end ScreenMetric

end

end NullPenrose.ShearedFit
