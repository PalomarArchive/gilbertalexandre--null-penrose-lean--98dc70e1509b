module

public import NullPenrose.Uniformization.BondiRNRows
public import NullPenrose.Uniformization.BondiClosedSphere
public import NullPenrose.ShearedComplete.D3Comparison

/-!
# The optical coframe and its potential on the sphere

The asymptotic off-diagonal entries of a D3 optical coframe coincide.
Comparing with the explicit rows gives zero curl of the fitted vector
field and a single potential, without any patchwise choice. The
positive area determinant transfers to every fixed areal radius.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

open Matrix NullPenrose.Uniformization NullPenrose.GeneralCoframeReduction

variable {θ : Voltage} {Z : Test θ} {S : Complete} {r s : ℝ}

/-- The explicit areal-radius coframe in the adapted frame. -/
def coframe (Z : Test θ) (ω : Angle) (r : ℝ) :=
  frame θ Z.a (Z.d ω) (Z.H ω) r

/-- A complete optical sheet with the indicated subcritical
Reissner–Nordström rows, allowing a tilted horizon. -/
def Realized (S : Complete) (Z : Test θ) :=
  ∀ ω s, 0 ≤ s →
    ((S.X ω).rotated (Z.angle ω)).M s = coframe Z ω (Z.radius s (sky ω))

lemma subcritical (Z : Test θ) (ω : Angle) : Sub θ Z.a (Z.d ω ^ 2) := by
  rw [Z.d_sq]
  exact Z.domain ω

lemma range_radius (Z : Test θ) (ω : Angle) (hr : Z.a ≤ r) :
    ∃ s ≥ 0, Z.radius s (sky ω) = r := by
  have h := (Z.domain ω).range
  refine ⟨travel θ Z.a (Z.y (sky ω)) r,?_,h.inverse (h.left.trans_le hr)⟩
  have h₀ : travel θ Z.a (Z.y (sky ω)) Z.a = 0 := by simp [travel]
  exact h₀.ge.trans (h.mono.monotoneOn h.left.le (h.left.le.trans hr) hr)

theorem Realized.density (h : Realized S Z) (ω : Angle) (hs : 0 ≤ s) :
    (coframe Z ω (Z.radius s (sky ω))).det = (S.X ω).ρ s := by
  rw [← h ω s hs,D3Ray.M_det,D3Ray.rotated_ρ]

theorem Realized.positive (h : Realized S Z) (ω : Angle) (hr : Z.a ≤ r) :
    0 < (coframe Z ω r).det := by
  obtain ⟨s,hs,rfl⟩ := range_radius Z ω hr
  rw [h.density ω hs]
  exact (S.X ω).ρ_pos hs

lemma intercept (h : Realized S Z) (ω : Angle) :
    ((S.X ω).rotated (Z.angle ω)).intercept =
      c θ Z.a (Z.d ω^2) • (1:M2) - Z.H ω := by
  ext i j
  have hh := ((S.X ω).rotated (Z.angle ω)).M_asym i j
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  have hs := subcritical Z ω
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · refine tendsto_nhds_unique hh (((longitudinal hs).mode_tends _ _).congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [h ω t ht,coframe,frame_first]
    simp only [Basis.mode,longitudinal,gY,Test.radius,Z.d_sq]
    ring
  refine tendsto_nhds_unique hh (((transverse hs).mode_tends _ _).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [h ω t ht,coframe,frame_second]
  simp only [Basis.mode,transverse,angularGrow,angularBound,Test.radius,Z.d_sq]
  ring

lemma Realized.curl (h : Realized S Z) (u v : ℝ) : curlS Z.b u v = 0 := by
  have he := congrArg plus (intercept h (u,v))
  rw [D3Ray.intercept,plus_ofPM,plus_sub,plus_smul,plus_one,Test.H,
    plus_Hadapt,plus_Hframe] at he
  have hi := congrArg Complex.im he
  simp at hi
  linarith

/-- A single potential, differentiable also through the critical
directions where the impact vanishes. -/
def Generates (Z : Test θ) (f : V3 → ℝ) : Prop :=
  ContDiff ℝ 3 f ∧ ∀ x : V3, x ⬝ᵥ x = 1 → ∀ v : V3, x ⬝ᵥ v = 0 →
    fderiv ℝ f x v = Z.b x ⬝ᵥ v

theorem Realized.potential (h : Realized S Z) :
    ∃ f, Generates Z f :=
  Global.potential_sphere (k := 2) (by norm_num) Z.hb (Global.ClosedForm.of_curl h.curl)

lemma realized_iff (N : Angle → Beam)
    (hx : ∀ ω, (N ω).X = (S.X ω).rotated (Z.angle ω))
    (hq : ∀ ω, (N ω).θ = θ)
    (ha : ∀ ω, (N ω).a = Z.a)
    (hd : ∀ ω, (N ω).d = Z.d ω)
    (hh : ∀ ω, (N ω).H = Z.H ω)
    (hp : ∀ ω, Polarized (N ω)) :
    Realized S Z ↔ ∀ ω, (N ω).moment = 0 ∧ (N ω).MatchedJacobi := by
  simp_rw [← reconstructed_iff _ (hp _)]
  unfold Reconstructed Beam.M Beam.r Beam.y Realized coframe Test.radius
  simp only [hx,hq,ha,hd,hh,Z.d_sq]

theorem schwarzschild_iff (S : Complete) (Z : Test uncharged) :
    Realized S Z ↔ ∀ ω, (S.beam Z ω).moment = 0 ∧ (S.beam Z ω).MatchedJacobi := by
  apply realized_iff (S := S) (Z := Z) (S.beam Z) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  intro ω s _ _
  have ht : (S.beam Z ω).inner s = 0 := rfl
  have hc : (S.beam Z ω).C s = 0 := by
    have hθ : (S.beam Z ω).θ = uncharged := rfl
    simp [Beam.C,C₀,charge,hθ,uncharged]
  rw [Beam.t,ht,hc,zero_smul]
  split <;> rfl

end Exterior

end NullPenrose.ShearedFit.RN
