module

public import NullPenrose.Uniformization.BondiRNIntrinsic
public import NullPenrose.Uniformization.BondiRNMaxwell
public import NullPenrose.ShearedComplete.RadiationRigidity
public import NullPenrose.ShearedComplete.RadiationJet

/-!
# Recognition of a regular exterior sheet

Compare only the induced metric, the normal connection from the
Koszul formula, the initial pressure and the constrained matter
and Maxwell traces. The potential and impact field are specified
in the limiting sky. No fitted source moments or Jacobi equations
occur in the recognition criterion.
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

open Matrix NullPenrose.Uniformization NullPenrose.Potential NullPenrose.Fit
open NullPenrose.Characteristic.Momentum (hat_frame ehat_dot ehat_tan)

variable {θ : Voltage} {Z : Test θ} {S : Complete} {r s : ℝ}

open NullPenrose.Characteristic.Momentum (Plane P project)

def components (Z : Test θ) (ω : Angle) (v : V3) : Plane :=
  fun i => v ⬝ᵥ Z.basis ω i

lemma components_eq (Z : Test θ) (ω : Angle) (v : V3) :
    components Z ω v = Turn.vec (Z.angle ω) (project (axes ω) v) :=
  Radiation.basis Z ω v

/-- Intrinsic and transverse geometric data on the null hypersurface. -/
structure Sheet (S : Complete) (Z : Test θ) (p : V3 → ℝ) : Prop where
  potential : Generates Z p
  metric : Isometric S Z p
  marginal : ∀ x ∈ S2, S.p x = 0
  connection : ∀ ω s, 0 < s → Koszul Z p ω s (components Z ω (S.W (s,sky ω)))

/-- An immersed Schwarzschild sheet with no outgoing stress. -/
structure Schwarzschild (S : Complete) (Z : Test uncharged) (p : V3 → ℝ)
    : Prop extends Sheet S Z p where
  vacuum : ∀ ω s, 0 < s →
    (S.X ω).j s = 0 ∧ S.e (s,sky ω) = 0 ∧ S.mixed ω s = 0

/-- An immersed Reissner–Nordström sheet whose constrained electromagnetic
data agree with the exterior two-form in the moving null frame. -/
structure ReissnerNordstrom (S : Complete) (A : Radiation) (Z : Test θ) (p : V3 → ℝ)
    : Prop extends Sheet S Z p where
  maxwell : ∀ ω s, 0 < s →
    Coulomb Z p ω s (components Z ω (A.star (s,sky ω))) (A.electric (s,sky ω)) (A.magnetic (s,sky ω))
  electrovac : ∀ ω s, 0 < s →
    PureStress (coframe Z ω (Z.radius s (sky ω)))
      (components Z ω (A.star (s,sky ω))) (components Z ω (S.Jm (s,sky ω)))
      ((S.X ω).j s) (S.e (s,sky ω)) (A.electric (s,sky ω)) (A.magnetic (s,sky ω))

namespace Sheet

variable {p : V3 → ℝ} (h : Sheet S Z p)

include h

lemma rows : Realized S Z := h.metric.realized h.potential
lemma horizon : S.area = Z.a := h.rows.horizon
lemma sky_diffeo (hr : Z.a ≤ r) : Sky.PositiveDiffeo (direction Z r) 2 := h.rows.diffeo hr

end Sheet

variable {p : V3 → ℝ} (hp : Generates Z p) (h : Isometric S Z p) (ω : Angle)

include hp h

lemma intrinsic_connection_iff (N : Beam) (hx : N.X = (S.X ω).rotated (Z.angle ω))
    (hq : N.θ = θ) (ha : N.a = Z.a) (hd : N.d = Z.d ω) (hh : N.H = Z.H ω)
    (hc : ∀ i j, ContinuousOn (fun t => N.Dm t i j) (Ioi 0)) (hs : 0 < s) :
    Koszul Z p ω s (components Z ω (S.W (s,sky ω))) ↔
      Turn.vec (Z.angle ω) (S.connection ω s) = N.ρ s • N.target s := by
  have hr : Reconstructed N := (realization_iff hp ω N hq ha hd hh).mpr (by
    simp only [Beam.M,hx]
    exact h ω)
  obtain ⟨hsym,hm⟩ := N.polar_jet hc hs
  rw [koszul_iff hp ω N hq ha hd hh hr hs hm hsym,components_eq,Beam.M,hx,D3Ray.rotated_M,
    Turn.vec_P]
  rfl

lemma measured_iff (A : Radiation) (hA : A.Regular) (hs : 0 < s) :
    Coulomb Z p ω s (components Z ω (A.star (s,sky ω))) (A.electric (s,sky ω)) (A.magnetic (s,sky ω)) ∧
      PureStress (coframe Z ω (Z.radius s (sky ω)))
        (components Z ω (A.star (s,sky ω))) (components Z ω (S.Jm (s,sky ω)))
        ((S.X ω).j s) (S.e (s,sky ω)) (A.electric (s,sky ω)) (A.magnetic (s,sky ω)) ↔
      A.Electrovac S hA Z ω s := by
  let N := A.beam S hA Z ω
  have hr : Reconstructed N := (realization_iff hp ω N rfl rfl rfl rfl).mpr (h ω)
  have ht : N.C s = C₀ θ Z.a (Z.d ω) (Z.radius s (sky ω)) := by
    dsimp only [N,Beam.C,Beam.r]
    rw [A.beam_y]
    rfl
  have hm : N.M s = coframe Z ω (Z.radius s (sky ω)) := h.realized hp ω s hs.le
  have hu : displacementComponents Z p ω s = N.Uvec s := by
    rw [displacementComponents,projection_eq_Y hp ω N rfl rfl rfl rfl hr hs.le,
      ←hm]
    rfl
  have he := coulomb_iff hp (h.realized hp) ω hs.le
  dsimp only at he
  rw [he,hu,←ht,←hm,
    components_eq Z ω (S.Jm _),Radiation.Electrovac]
  dsimp only [N]
  rw [A.beam_t]
  rfl

omit hp h

variable (hc : ∀ ω i j, ContinuousOn (fun t => (S.X ω).Dm t i j) (Ioi 0))
include hc

theorem reissner_nordstrom_iff (A : Radiation) (hA : A.Regular) :
    A.ExteriorData S hA Z ↔ ∃ p, ReissnerNordstrom S A Z p := by
  constructor
  · intro hr
    obtain ⟨p,hp⟩ := hr.rows.potential
    have h := hr.rows.isometric hp
    have he (ω s) (hs : 0 < s) :=
      (measured_iff hp h ω A hA hs).mpr (hr.state ω s hs).1
    refine ⟨p,⟨hp,h,hr.marginal,?_⟩,
      fun ω s hs => (he ω s hs).1,fun ω s hs => (he ω s hs).2⟩
    intro ω s hs
    exact (intrinsic_connection_iff hp h ω (A.beam S hA Z ω) rfl rfl rfl rfl rfl
      (A.Dm_cont S hA Z ω (hc ω)) hs).mpr (hr.state ω s hs).2
  rintro ⟨p,hr⟩
  have hp := hr.potential
  have h := hr.metric
  refine ⟨hr.rows,hr.marginal,fun ω s hs => ⟨?_,?_⟩⟩
  · exact (measured_iff hp h ω A hA hs).mp ⟨hr.maxwell ω s hs,hr.electrovac ω s hs⟩
  exact (intrinsic_connection_iff hp h ω (A.beam S hA Z ω) rfl rfl rfl rfl rfl
    (A.Dm_cont S hA Z ω (hc ω)) hs).mp (hr.connection ω s hs)

theorem schwarzschild_sheet_iff (Z : Test uncharged) :
    S.Matched Z 0 ∧ Z.a = S.area ∧ (∀ x ∈ S2, S.p x = 0) ∧
      (∀ ω, (S.beam Z ω).moment = 0 ∧ (S.beam Z ω).MatchedJacobi ∧
        ∀ s, 0 < s → (S.X ω).j s = 0 ∧ S.e (s,sky ω) = 0 ∧ S.mixed ω s = 0 ∧
          S.Aligned Z ω s) ↔
    ∃ p, Schwarzschild S Z p := by
  constructor
  · rintro ⟨-,-,hm,ht⟩
    have hr := (schwarzschild_iff S Z).mpr (fun ω => ⟨(ht ω).1,(ht ω).2.1⟩)
    obtain ⟨p,hp⟩ := hr.potential
    have h := hr.isometric hp
    refine ⟨p,⟨hp,h,hm,?_⟩,?_⟩
    · intro ω s hs
      exact (intrinsic_connection_iff hp h ω (S.beam Z ω) rfl rfl rfl rfl rfl
        (S.Dm_cont Z ω (hc ω)) hs).mpr ((ht ω).2.2 s hs).2.2.2
    intro ω s hs
    obtain ⟨hj,he,hJ,-⟩ := (ht ω).2.2 s hs
    exact ⟨hj,he,hJ⟩
  rintro ⟨p,hr⟩
  have ht := (schwarzschild_iff S Z).mp hr.rows
  refine ⟨⟨hr.rows.mean_delay,?_⟩,hr.horizon.symm,hr.marginal,fun ω =>
    ⟨(ht ω).1,(ht ω).2,?_⟩⟩
  · intro ω
    rw [Beam.ζ,(ht ω).1]
    apply Complex.ext <;> simp [plus]
  intro s hs
  obtain ⟨hj,he,hJ⟩ := hr.vacuum ω s hs
  exact ⟨hj,he,hJ,(intrinsic_connection_iff hr.potential hr.metric ω (S.beam Z ω)
    rfl rfl rfl rfl rfl (S.Dm_cont Z ω (hc ω)) hs).mp (hr.connection ω s hs)⟩

end Exterior

end NullPenrose.ShearedFit.RN
