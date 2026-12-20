module

public import NullPenrose.ShearedComplete.ResolutionAngular
public import NullPenrose.ShearedComplete.ResolutionPressure

/-!
# The Maxwell and cross-focusing equations on the entire cylinder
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


open NullPenrose.ShearedComplete NullPenrose.Characteristic.ChargedResolution
open scoped ContDiff

namespace Resolution

namespace Lens

variable (A : Lens)

lemma gauss (s θ φ : ℝ) (hs : s ∈ Ioo 0 A.R) :
    A.S.intrinsicGauss s θ φ =
      (1 + jdiv (A.S.rawJ A.W) s θ φ) / (s + A.u (nVec θ φ))^2 := by
  change A.family.metric.intrinsicGauss s θ φ = _
  rw [A.family.metric.intrinsicGauss_eq A.family.convergence s θ φ hs]
  rw [A.cancel ⟨hs.1.le,hs.2⟩,← sub_eq_add_neg]
  apply congrArg (fun d => (1 - jdiv A.auxiliaryCone.fitted.H s θ φ)/d)
  exact (A.family.metric.q_volume A.family.convergence (θ,φ) (Ioo_subset_Icc_self hs)).trans
    (A.volume (θ,φ) s)

lemma electric (w : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    A.S.rawVolume (s,nVec w.1 w.2) * A.P (s,nVec w.1 w.2) = A.G (nVec w.1 w.2) := by
  rw [A.volume]
  have h := A.P_flux (s,nVec w.1 w.2)
  rw [A.rad_eq (by linarith [(A.inside w.1 w.2).1])] at h
  exact h

lemma forcing (s θ φ : ℝ) (hs : s ∈ Ioo 0 A.R) :
    A.S.rawCross A.S.intrinsicGauss A.W (fun z => A.P z ^ 2) A.ν s θ φ =
      -1 - 3 * A.ν * (s+A.u (nVec θ φ))^2 + A.intensity (nVec θ φ) / (s+A.u (nVec θ φ))^2 := by
  have hx := SphereGreenOperator.RotFamily.nVec_mem_S2 θ φ
  have hp := add_pos hs.1 (A.positive hx)
  have he : A.ρ / 2 < s + A.u (nVec θ φ) := by linarith [hs.1,(A.inside θ φ).1]
  dsimp only [ScreenMetric.rawCross]
  rw [A.volume (θ,φ),A.gauss s θ φ hs,A.slot hx (Ioo_subset_Icc_self hs),
    A.W_value he,Cuts.P,A.rad_eq he,intensity,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

lemma derivative {s u : ℝ} (hs : 0 < s+u) (ν I : ℝ) :
    HasDerivAt (fun t => -t + ν*(u^3 - (t+u)^3) + I*(1/u - 1/(t+u)))
      (-1 - 3*ν*(s+u)^2 + I/(s+u)^2) s := by
  have ht := (hasDerivAt_id' s).add_const u
  apply (((hasDerivAt_id' s).neg.add (((ht.pow 3).const_sub (u^3)).const_mul ν)).add
    ((((hasDerivAt_const s (1:ℝ)).div ht hs.ne').const_sub (1/u)).const_mul I)).congr_deriv
  ring

theorem cross : A.S.Cross A.S.intrinsicGauss A.W (fun z => A.P z ^ 2) A.pressure A.ν := by
  intro s θ φ hs
  have hx := SphereGreenOperator.RotFamily.nVec_mem_S2 θ φ
  have h : s ∈ Ioo 0 A.R := ⟨hs.1,hs.2.trans (sub_lt_self _ (A.positive hx))⟩
  rw [A.forcing s θ φ h]
  refine (derivative (add_pos hs.1 (A.positive hx)) _ _).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hs.1] with t ht
  rw [A.volume (θ,φ), A.pressure_value hx ht.le,
    mul_div_cancel₀ _ (pow_ne_zero 2 (add_pos ht (A.positive hx)).ne')]

end Lens

end Resolution

end

end NullPenrose.ShearedFit
