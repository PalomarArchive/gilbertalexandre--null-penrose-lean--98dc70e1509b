module

public import NullPenrose.ShearedComplete.D3SkyConversion

/-!
# Integral representation of the two sky sources

Evaluate the trace and twist directly from the affine coframe perturbation
and the Schwarzschild ray. The improper integral exists for every
subcritical continuous field, including at zero impact.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set Matrix
open NullPenrose.Potential NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator

noncomputable section

set_option maxHeartbeats 500000

namespace SkyInput

abbrev Component := V3 →L[ℝ] V3

/-- Trace and rotation of the perturbation of the adjugate coframe. -/
def density (D : ℝ → V3 → Component) (z : State) (x : Sph) (s : ℝ) : ℝ × ℝ :=
  let y := pt x
  let b := WithLp.ofLp (z.2 x)
  let d := ‖z.2 x‖
  let a := z.1
  let M := D s y
  let r := Function.invFun (fun r => Schwarzschild.travel a d (max (20*a/21) r)) s
  let k := a/r^3
  let h := 3*a*Schwarzschild.D a d r*Schwarzschild.lker a d r/r^4
  (k * divA M y + h * (M b ⬝ᵥ b), k * -curlA M y + h * -(M b ⬝ᵥ (y ⨯₃ b)))

variable {z : State} (S : SkyInput)

theorem sub_at (hz : z ∈ admissible uncharged) (x : Sph) :
    Sub uncharged z.1 (‖z.2 x‖^2) := by
  have h := hz x
  rw [show impact (pt x,WithLp.ofLp (z.2 x)) = ‖z.2 x‖ ^ 2 from
    Theorem12Fit.dot_ofLp _] at h
  exact h

theorem density_eq (hz : z ∈ admissible uncharged) (x : Sph) {s : ℝ} (hs : 0 ≤ s) :
    density S.atlas.perturbation z x s =
      (Probe.trace.weight z.1 (Window.arg z x) s (S.atlas.perturbation s (pt x)),
       Probe.twist.weight z.1 (Window.arg z x) s (S.atlas.perturbation s (pt x))) := by
  have hg := sub_at hz x
  have he : impact (Window.arg z x) = ‖z.2 x‖ ^ 2 := Theorem12Fit.dot_ofLp _
  rw [Probe.weight_apply,Probe.weight_apply,he,iso_zero,aniso_zero hg hs,radius_zero]
  simp only [density,divA,curlA,ContinuousLinearMap.fderiv]
  rfl

theorem integrated (hz : z ∈ admissible uncharged) (x : Sph) :
    IntegrableOn (density S.atlas.perturbation z x) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), density S.atlas.perturbation z x s) =
      (2 * Schwarzschild.Lker z.1 ‖z.2 x‖) •
        (term S.atlas Probe.trace z x,term S.atlas Probe.twist z x) := by
  let P := Window.arg z x
  have hd : Sub uncharged z.1 (impact P) := hz x
  have hp : P.1 ∈ S2 := pt_dot_self x
  let f := fun (Q : Probe) (s : ℝ) =>
    Q.weight z.1 P s (S.atlas.perturbation s P.1)
  have hc : EqOn (density S.atlas.perturbation z x)
      (fun s => (f Probe.trace s,f Probe.twist s)) (Ioi (0:ℝ)) :=
    fun s hs => S.density_eq hz x (le_of_lt hs)
  obtain ⟨hi,he⟩ := Probe.trace.total_int S.atlas hd hp
  obtain ⟨hj,hf⟩ := Probe.twist.total_int S.atlas hd hp
  refine ⟨IntegrableOn.congr_fun (Integrable.prodMk hi hj) hc.symm measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hc]
  dsimp only [f]
  rw [integral_pair hi hj,he,hf,
    term,term,(normalized Probe.trace S.atlas).field.eq _ hz,
    (normalized Probe.twist S.atlas).field.eq _ hz,show impact P = ‖z.2 x‖^2 from
      Theorem12Fit.dot_ofLp _,terminal_length_zero (sub_at hz x) (norm_nonneg _)]
  rfl

theorem upper_length (hz : z ∈ admissible uncharged) (x : Sph) :
    0 < Schwarzschild.Lker z.1 ‖z.2 x‖ :=
  (terminal_length_zero (sub_at hz x) (norm_nonneg _)) ▸ (sub_at hz x).L_pos

theorem inverse_eq (hz : z ∈ admissible uncharged) (x : Sph) :
    invLength z x = 1 / Schwarzschild.Lker z.1 ‖z.2 x‖ := by
  rw [invLength,(inverse uncharged).field.eq _ hz,
    show impact (Window.arg z x) = ‖z.2 x‖^2 from Theorem12Fit.dot_ofLp _,
    terminal_length_zero (sub_at hz x) (norm_nonneg _)]

theorem intercept_eq (hz : z ∈ admissible uncharged) (x : Sph) :
    intercept z x = Schwarzschild.intercept z.1 ‖z.2 x‖ := by
  rw [intercept,(BanachFit.delay uncharged).field.eq _ hz,
    show impact (Window.arg z x) = ‖z.2 x‖^2 from Theorem12Fit.dot_ofLp _,
    intercept_zero (sub_at hz x) (norm_nonneg _)]

/-- Real and imaginary parts of the perturbation divided by the
comparison length, before the constant Fourier mode is removed. -/
def response (u : V3 → ℝ) (D : ℝ → V3 → Component) (t : ℝ) (z : State)
    (x : Sph) : ℝ × ℝ :=
  let U := ∫ y, u (pt y) ∂skyMeasure
  (U + t*(u (pt x)-U) - Schwarzschild.intercept z.1 ‖z.2 x‖,0) +
    (t / (2 * Schwarzschild.Lker z.1 ‖z.2 x‖)) •
      ∫ s in Ioi (0:ℝ), density D z x s

theorem mean_eq : mean S.u = ∫ y, S.u (pt y) ∂skyMeasure := by
  exact (integral_skyMeasure (S.delay.continuous.comp continuous_pt).aestronglyMeasurable).symm

theorem response_eq (t : ℝ) (hz : z ∈ admissible uncharged) (x : Sph) :
    response S.u S.atlas.perturbation t z x =
      (realPart S t z x,imagPart S t z x) := by
  simp only [response, ← S.mean_eq, (S.integrated hz x).2,smul_smul,realPart,
    interpolant,imagPart,ContinuousMap.const_apply,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,ContinuousMap.sub_apply,intercept_eq hz]
  rw [div_mul_cancel₀ _ (mul_pos two_pos (upper_length hz x)).ne']
  exact Prod.ext rfl (zero_add _)

end SkyInput

end

end NullPenrose.ShearedFit.RN.BanachFit
