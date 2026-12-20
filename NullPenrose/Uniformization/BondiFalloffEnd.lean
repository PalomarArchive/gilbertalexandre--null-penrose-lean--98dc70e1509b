module

public import NullPenrose.Uniformization.BondiFalloffPressure
public import NullPenrose.Uniformization.BondiSmoothEnd

/-!
# Smooth Bondi inequality in a spacetime collar

The differentiated data give all four limiting moments and the
invariant bound for an arbitrary initial graph. The only curvature
inequality used here is dominance for the Einstein current on the
luminosity spheres. At equality its measured components vanish on the
portion of the sheet above the graph.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine

open MeasureTheory Set Filter Topology Asymptotics
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient
open scoped ContDiff ENNReal

open Real NullPenrose.ShearedFit

namespace Falloff

variable {X : Fields} {p : Ex} {a : ℝ} (P : Falloff X) (s : X.Solves p a)

theorem normalized : Tendsto X.normalized atTop (𝓝 (momentum (P.mass s))) := by
  rw [Compact.Profiles.moment_eq]
  have ht := (Compact.Profiles.moments.continuous.tendsto _).comp (P.mass_limit s)
  rw [map_smul,Compact.Profiles.moments,smul_apply,
    smul_inv_smul₀ (two_ne_zero' ℝ)] at ht
  exact ht

theorem physical (e : ℝ → GaugeAt p) (he : X.AlignedFamily p e) (τ : ℝ) :
    Tendsto (X.physical (fun t => radiusAt (e t)) (fun t => skyAt (e t)) τ)
      atTop (𝓝 (momentum (P.mass s))) := by
  obtain ⟨B,hB,h⟩ := s.common_limit
  rw [← tendsto_nhds_unique hB (P.normalized s)]
  exact h e he τ

variable {M : Sachs.Metric} (C : Cut) (h : M.Restriction X a)
  (hd : M.Dominant a) (ha : ∀ x : Sph, a < C.radius (pt x))
  (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x))

include h hd ha hp

theorem equality (p : Ex) :
    let S := P.solves p h hd
    let B := momentum (P.mass S)
    B.1 = √(‖B.2‖^2 + (C.areaRadius/2)^2) ↔
      ∃ O : Observer, (action O B).2 = 0 ∧
        Transport.AllExact C (P.orders S) S P.differentiated O ha :=
  Compact.End.equality C (P.orders (P.solves p h hd)) (P.solves p h hd) P.differentiated ha hp

theorem vacuum (p : Ex)
    (he : let B := momentum (P.mass (P.solves p h hd))
          B.1 = √(‖B.2‖^2 + (C.areaRadius/2)^2)) :
    (∀ x : Sph, Compact.graphPressure X C (pt x) = 0) ∧
      ∀ x : Sph, ∀ r ≥ C.radius (pt x),
        M.ricciLL r x = 0 ∧ M.einsteinLN r x = 0 ∧ ∀ i, M.ricciLA r x i = 0 := by
  let S := P.solves p h hd
  obtain ⟨h₁,h₂⟩ := Compact.End.rigidity C (P.orders S) S P.differentiated ha hp he
  refine ⟨h₁,fun x r hr => ?_⟩
  obtain ⟨hj,he,hJ⟩ := h₂ x r hr
  have ht := (ha x).trans_le hr
  rw [← h.outgoing r ht x,← h.incoming r ht x,hj,he,mul_zero]
  exact ⟨rfl,rfl,fun i => (h.mixed r ht x i).symm.trans (hJ i)⟩

include P in
theorem bondi_penrose (p : Ex) (hn : M.profiles.Normalized) :
    ∃ B : ℝ × Fit.E3, ‖B.2‖ < B.1 ∧ √(‖B.2‖^2 + (C.areaRadius/2)^2) ≤ B.1 ∧
      Tendsto X.normalized atTop (𝓝 B) ∧ Tendsto M.profiles.moments atTop (𝓝 B) ∧
      (∃ e, X.AlignedFamily p e) ∧
      (∀ e, X.AlignedFamily p e → ∀ τ,
        Tendsto (X.physical (fun t => radiusAt (e t)) (fun t => skyAt (e t)) τ)
          atTop (𝓝 B)) ∧
      (∀ m : Sph → ℝ, Integrable m skyMeasure →
        Tendsto (fun r => ∫ x, ‖M.profiles.mass r x - m x‖ ∂skyMeasure) atTop (𝓝 0) →
        Avg m B.1 ∧ Avg (fun x => m x • (x:Fit.E3)) B.2) ∧
      (B.1 = √(‖B.2‖^2 + (C.areaRadius/2)^2) →
        (∀ x : Sph, Compact.graphPressure X C (pt x) = 0) ∧
          ∀ x : Sph, ∀ r ≥ C.radius (pt x),
            M.ricciLL r x = 0 ∧ M.einsteinLN r x = 0 ∧ ∀ i, M.ricciLA r x i = 0) := by
  let S := P.solves p h hd
  have ht := P.normalized S
  have hb := Compact.End.bound C (P.orders S) S P.differentiated ha hp
  exact ⟨momentum (P.mass S),hb.1,hb.2,ht,h.induces.identification hn S ht,
    S.choose_aligned,P.physical S,fun _ => h.induces.mass_aspect hn S ht,
    P.vacuum C h hd ha hp p⟩

end Falloff

end NullPenrose.Uniformization.Bondi.Rest.Affine
end
