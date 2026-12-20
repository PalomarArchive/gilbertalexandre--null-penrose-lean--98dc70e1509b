module

public import NullPenrose.Characteristic.MaxwellObservable
public import NullPenrose.Uniformization.BondiChargedLimit

/-!
# Source-free Maxwell fields on finite luminosity segments

Every observed quantity in the matching condition is evaluated in
the physical metric. The mixed Einstein contraction controls the
normal fields, and the charged finite theorem applies to exactly
the same measured cut.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Fields

structure Observed (X : Fields) (r : ℝ) {p : Ex} (e : GaugeAt p)
    {G : Geometry} (S : Affine.Sky G) : Prop where
  radius : ∀ x, S.R (skyAt e (pt x)) = r * radiusAt e x
  pressure : ∀ x θ φ, skyAt e (pt x) = nVec θ φ →
    S.expansion S.normal θ φ = radiusAt e x * X.pressure.atPoint r x
  connection : ∀ x v, pt x ⬝ᵥ v = 0 →
    (fun i => (X.w i).atPoint r x) ⬝ᵥ v =
      S.Z (skyAt e (pt x)) ⬝ᵥ fderiv ℝ (skyAt e) (pt x) v
  matter : ∀ x θ φ, skyAt e (pt x) = nVec θ φ →
    S.matter 0 θ φ = X.e.atPoint r x

def ChargedSegments (X : Fields) (p : Ex) (aC Q : ℝ) : Prop :=
  let _s := Sobolev.scale p
  ∀ K : ℝ, 0 < K → ∀ᶠ r in atTop, ∀ e : GaugeAt p,
    Uniformizes (X.g.sky p r) e → PositiveDiffeo (skyAt e) →
      ‖e‖ ≤ K * X.size p r → Aligned e (K * X.size p r) →
      ∃ (A : Affine.Segment) (S : Affine.Sky A.geometry) (W U : EM.TwoForm),
        EM.SourceFree W U A.geometry.M A.geometry.T ∧ W.ResidualEnergy A.geometry 0 ∧
        A.geometry.aC = aC ∧ EM.initialCharge A.geometry.M W = Q ∧ X.Observed r e S

theorem ChargedSegments.terminal {X : Fields} {p : Ex} {aC Q : ℝ}
    (h : X.ChargedSegments p aC Q) : X.ChargedTerminal p aC Q := by
  let _s := Sobolev.scale p
  intro K hK
  filter_upwards [h K hK] with r hr
  intro e hu hd hn ha
  obtain ⟨A,S,W,U,hs,hm,hA,hQ,hx⟩ := hr e hu hd hn ha
  let H := A.admissible hm.energy S
  have hy (x : Sph) : skyAt e (pt x) ∈ S2 := by
    obtain ⟨φ,_,_,he,_⟩ := hd.inverse
    rw [← he]
    exact pt_mem_S2 _
  refine ⟨S.sheet H,S.component W,S.component U,(S.sheet_area H).trans hA,?_,
    S.component_cont W,S.component_cont U,?_,?_⟩
  · refine ⟨fun x => (S.sheet_radius H (hy x)).trans (hx.radius x),?_,?_⟩
    · intro x θ φ he
      exact (S.sheet_pressure H θ φ).trans (hx.pressure _ _ _ he)
    · intro x v hv
      rw [S.sheet_Z H (hy x)]
      exact hx.connection x v hv
  · intro x θ φ he
    exact (S.component_bound hs hm θ φ).trans_eq (hx.matter _ _ _ he)
  · have he : chargedReading (S.sheet H) (S.component W) (S.component U) = S.charged W U 0 := by
      funext θ φ
      rw [chargedReading,S.sheet_aspect H,S.sheet_radius H (nVec_dot_self _ _)]
      rfl
    rw [he,← hQ,← hA]
    exact (A.charged S hs hm le_rfl).bound

/-- Charged Bondi inequality for finite spacetime segments carrying the
fields. The limiting four-vector is independent of the terminal gauge
and connection coefficient. -/
theorem Solves.maxwell_bondi {X : Fields} {p : Ex} {a aC Q : ℝ}
    (h : X.Solves p a) (ht : X.ChargedSegments p aC Q) :
    ∃ P : ℝ × Fit.E3, Real.sqrt (‖P.2‖ ^ 2 + mCharged 0 Q aC ^ 2) ≤ P.1 ∧
      Tendsto X.normalized atTop (𝓝 P) ∧
      (∃ e, X.AlignedFamily p e) ∧
      ∀ e, X.AlignedFamily p e → ∀ τ,
        Tendsto (X.physical (fun t => radiusAt (e t)) (fun t => skyAt (e t)) τ)
          atTop (𝓝 P) :=
  h.charged_bondi ht.terminal

end Fields

end NullPenrose.Uniformization.Bondi.Luminosity
