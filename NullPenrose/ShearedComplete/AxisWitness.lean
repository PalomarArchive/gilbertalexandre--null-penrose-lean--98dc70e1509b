module

public import NullPenrose.ShearedComplete.AxisFit

/-!
# A simultaneous sheared, nonzero-impact, two-current example

The same polynomial metric and angular connection work for every
nonnegative cosmological parameter. Every fitted comparison has nonzero
impact on rays with nonzero shear and both components of the mixed Ricci
current. The corresponding mass inequality is strict.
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


namespace AxisSheet

theorem active_squares {e p : Base → ℝ} (he : Continuous e) (hp : Continuous p)
    (hd : metric.Dominant W e) (hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x)) :
    let P := metric.induced W e p W_smooth he hp hd hp₀
    (∃ Q ζ, P.Fits Q ζ) ∧
    ∀ (Q : Trial) (ζ : ℂ) (h : P.Fits Q ζ),
      (∀ s ∈ Ico (0:ℝ) 1, ∃ ω ∈ skyDomain, Active Q ω s) ∧
      Integrable (P.assemble Q ζ h).density skyProb ∧
      P.Estar2 - metric.aC = (Q.a - metric.aC)^2 / (2*Q.a) + Q.a/2 * Complex.normSq ζ +
        ∫ ω, (P.assemble Q ζ h).density ω ∂skyProb := by
  let P := metric.induced W e p W_smooth he hp hd hp₀
  refine ⟨⟨_,_,P.fits⟩,?_⟩
  intro Q ζ h
  refine ⟨fun s hs => (active_frequent Q ζ h.plus hs).exists,(P.assemble Q ζ h).int_density,?_⟩
  have ha := P.squares_for Q ζ h
  rw [show P.aC = metric.aC from metric.induced_area W e p W_smooth he hp hd hp₀] at ha
  exact ha

theorem simultaneous :
    ∃ c : ℝ, ∃ hd : metric.Dominant W (fun _ => c),
      0 < c ∧ metric.StrictDominant W (fun _ => c) ∧
      ∀ ν : ℝ, 0 ≤ ν →
        ∃ (p : Base → ℝ) (hp : Continuous p) (hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x)),
          let P := metric.induced W (fun _ => c) p W_smooth continuous_const hp hd hp₀
          (∀ x, p (0,x) = 0) ∧ metric.Cross metric.intrinsicGauss W (fun _ => c) p ν ∧
          Integrable (fun ω : ℝ × ℝ => metric.rawMeasured W p ν ω.1 ω.2) skyProb ∧
          Real.sqrt (‖SkyMomentum.dipole (metric.rawMeasured W p ν)‖ ^ 2 +
            mν ν metric.aC ^ 2) < SkyMomentum.energy (metric.rawMeasured W p ν) ∧
          ∃ (Q : Trial) (ζ : ℂ) (h : P.Fits Q ζ),
            (∀ s ∈ Ico (0:ℝ) 1, ∃ ω ∈ skyDomain, Active Q ω s) ∧
            Integrable (P.assemble Q ζ h).density skyProb ∧
            P.Estar2 - metric.aC = (Q.a - metric.aC)^2 / (2*Q.a) + Q.a/2 * Complex.normSq ζ +
              ∫ ω, (P.assemble Q ζ h).density ω ∂skyProb := by
  obtain ⟨c,hc,hd⟩ := metric.exists_strict_energy W W_smooth focusing
  refine ⟨c,hd.weak,hc,hd,?_⟩
  intro ν hν
  let e : Base → ℝ := fun _ => c
  let p := metric.prescribed W e (fun _ => 0) ν
  have he : Continuous e := continuous_const
  have hp : Continuous p :=
    metric.prescribed_cont W e _ W_smooth he continuous_const ν
  have hz (x : V3) : p (0,x) = 0 := metric.prescribed_initial W e _ ν x
  have hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x) := fun x _ => (hz x).ge
  have hcross : metric.Cross metric.intrinsicGauss W e p ν :=
    metric.prescribed_cross W e _ W_smooth he ν
  obtain ⟨⟨Q,ζ,h⟩,hall⟩ := active_squares he hp hd.weak hp₀
  exact ⟨p,hp,hp₀,hz,hcross,metric.energy_integrable W e p W_smooth he hp hd.weak hp₀ hcross,
    metric.strict_invariant W W_smooth focusing he hp hd.weak hp₀ hcross hν,Q,ζ,h,hall Q ζ h⟩

end AxisSheet


end

end NullPenrose.ShearedFit
