module

public import NullPenrose.ShearedComplete.AtomProbe

/-!
# Integrating the finite C¹ correction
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


namespace RN


namespace Atom


lemma Term.segment_int (P : Term) {a : ℝ} {p : Arg} (h : Sub uncharged a (impact p)) :
    IntervalIntegrable (P.dens a p) MeasureTheory.volume 0 P.R := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le P.hR]
  intro s hs
  exact ((P.regular h hs.1).smooth.continuousAt.comp
    (f := fun t => ((a,p),t)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma Band.correction_int (B : Band) (P : Probe) {a : ℝ} {p : Arg}
    (h : Sub uncharged a (impact p)) :
    IntegrableOn (fun s => P.weight a p s (B.D (s,p.1))) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), P.weight a p s (B.D (s,p.1))) =
      2 * Lker uncharged a (impact p) * B.correction P a p := by
  have hi : IntervalIntegrable ((B.termI P).dens a p) MeasureTheory.volume 0 B.R :=
    (B.termI P).segment_int h
  have hj : IntervalIntegrable ((B.termJ P).dens a p) MeasureTheory.volume 0 B.R :=
    (B.termJ P).segment_int h
  have he (s) (_ : s ∈ Ioc 0 B.R) :
      P.weight a p s (B.D (s,p.1)) =
      2 * Lker uncharged a (impact p) *
        ((B.termI P).dens a p s + (B.termJ P).dens a p s) := by
    have hp := h.L_pos
    simp only [Probe.weight_apply,Term.dens,termI,termJ,amplitude,isotropic,anisotropic]
    field_simp
  obtain ⟨hk,hK⟩ := Probe.clipped B.positive.le ((hi.add hj).const_mul _) he
    (fun s hs => by rw [B.zero _ hs.le,map_zero])
  refine ⟨hk,hK.trans ?_⟩
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_of_le B.positive.le,intervalIntegral.integral_of_le B.positive.le]
  rfl

namespace Atlas

variable (A : Atlas)

def perturbation (s : ℝ) (x : V3) := A.base.D (s,x) + A.band.D (s,x)

lemma total_int (P : Probe) {a : ℝ} {p : Arg} (h : Sub uncharged a (impact p)) :
    IntegrableOn (fun s => P.weight a p s (A.perturbation s p.1)) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), P.weight a p s (A.perturbation s p.1)) =
      2 * Lker uncharged a (impact p) * A.total P a p := by
  obtain ⟨hc,he⟩ := P.center_int A.base h
  obtain ⟨hi,hj⟩ := A.band.correction_int P h
  simp only [perturbation,map_add]
  refine ⟨hc.fun_add hi,?_⟩
  rw [integral_add hc hi,he,hj,total,mul_add]

end Atlas

end Atom

end RN


end

end NullPenrose.ShearedFit
