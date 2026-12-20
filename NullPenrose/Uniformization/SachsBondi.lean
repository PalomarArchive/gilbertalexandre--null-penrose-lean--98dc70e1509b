module

public import NullPenrose.Uniformization.SachsDominant
public import NullPenrose.Uniformization.SobolevTerminal

/-!
# The invariant bound in a normalized Bondi–Sachs collar

The three luminosity equations are conclusions of the curvature
calculation. The remaining hypotheses concern the Einstein current,
the distributional metric limit, the weighted energy integral,
the inertial normalization and the actual endpoints of the finite
sheets. The same vector is obtained in all aligned gauges and by
integrating the Bondi–Sachs mass coefficient.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff


namespace Sachs


namespace Metric


/-- Integral hypotheses on the exterior. -/
structure FiniteEnergy (X : Fields) (p : Ex) (a : ℝ) : Prop where
  distribution : ∀ i j (φ : Fit.E3 → ℝ), ContDiff ℝ ∞ φ →
    Tendsto (fun r => ∫ x : Sph,
      ((X.g i j).atPoint r x - sphere i j (pt x)) * φ (x:Fit.E3) ∂skyMeasure) atTop (𝓝 0)
  metric : IntegrableOn (fun r => r ^ 2 * X.g.dot.size p r ^ 2) (Ioi a)
  flux : IntegrableOn (fun r => r ^ 2 * X.j.size p r) (Ioi a)
  incoming : IntegrableOn (fun r => r ^ 2 * ∫ x, ‖X.e.atPoint r x‖ ∂skyMeasure) (Ioi a)

namespace Restriction

variable {M : Metric} {X : Fields} {a : ℝ} {p : Ex}
  (h : M.Restriction X a) (hd : M.Dominant a) (he : FiniteEnergy X p a)

include h hd he

theorem solves : X.Solves p a := by
  have hg : RegularMetric X.g a := h.metric.symm ▸ h.regular.metric
  exact ⟨hg.start,hg.symm,hg.normal,hg.determinant,
    fun _ hr => h.tangent hr,fun _ hr => h.mixed_tangent hr,
    fun _ hr x => (h.cone hr hd x).1,fun _ hr x => (h.cone hr hd x).2.1,
    fun _ hr x => (h.cone hr hd x).2.2,he.distribution,he.metric,he.flux,he.incoming,
    fun _ hr => h.connection_equation hr,fun _ hr => h.luminosity_equation hr⟩

/-- The four limits of Theorem 14 and the invariant bound.
The last assertion identifies them with the mass aspect whenever
that angular density converges in L¹. -/
theorem bondi_penrose {aC : ℝ} (ht : X.Terminal p (fun _ => aC)) (hn : M.profiles.Normalized) :
    ∃ P : ℝ × Fit.E3, Real.sqrt (‖P.2‖ ^ 2 + aC ^ 2 / 4) ≤ P.1 ∧
      Tendsto X.normalized atTop (𝓝 P) ∧ Tendsto M.profiles.moments atTop (𝓝 P) ∧
      (∃ e, X.AlignedFamily p e) ∧
      (∀ e, X.AlignedFamily p e → ∀ τ,
        Tendsto (X.physical (fun t => radiusAt (e t)) (fun t => skyAt (e t)) τ)
          atTop (𝓝 P)) ∧
      (∀ m : Sph → ℝ, Integrable m skyMeasure →
        Tendsto (fun r => ∫ x, ‖M.profiles.mass r x - m x‖ ∂skyMeasure) atTop (𝓝 0) →
        Avg m P.1 ∧ Avg (fun x => m x • (x:Fit.E3)) P.2) := by
  have hs := h.solves hd he
  obtain ⟨P,hb,hP,hg,hl⟩ := hs.bondi_penrose ht
  exact ⟨P,hb,hP,h.induces.identification hn hs hP,hg,hl,
    fun _ => h.induces.mass_aspect hn hs hP⟩

end Restriction

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
