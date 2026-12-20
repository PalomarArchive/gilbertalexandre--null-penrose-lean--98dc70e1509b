module

public import NullPenrose.Restart.LayerScreen
public import NullPenrose.ShearedComplete.MaxwellFields

/-!
# The sharp invariant mass of charged observations at fixed separation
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Layer

/-- The invariant formed from the measured half-averages. -/
def invariantMass (F : ℝ → ℝ → ℝ) :=
  Real.sqrt (SkyMomentum.energy F ^ 2 - ‖SkyMomentum.dipole F‖ ^ 2)

/-- Masses obtained by measurements on an admissible sheet, at prescribed
initial radius and total charge. The set of permitted graph functions
allows either arbitrary graphs or a single fixed distance. -/
def screenMasses (ν Q a : ℝ) (cuts : Set (V3 → ℝ)) : Set ℝ :=
  {m | ∃ (S : ScreenMetric) (W : Base → V3) (e p : Base → ℝ) (D : Maxwell.Field),
    S.T ∈ cuts ∧ S.aC = a ∧ S.charge D = Q ∧
    ContDiff ℝ 1 W ∧ Continuous e ∧ Continuous p ∧ (∀ x ∈ S2, 0 ≤ p (0,x)) ∧
    S.Cross S.intrinsicGauss W e p ν ∧ S.ClosedFields D ∧
    (∀ η : Angle, ∀ t ∈ Icc 0 (S.T (sky η)), S.remaining W e D η t) ∧
    m = invariantMass (S.chargedAspect W p D ν)}

variable {ν Q a m T : ℝ} {cuts : Set (V3 → ℝ)}

theorem mass_bound (hν : 0 ≤ ν) (hm : m ∈ screenMasses ν Q a cuts) :
    mCharged ν Q a ≤ m ∧ (m = mCharged ν Q a → ChargedPenrose.ae ν Q ≤ a) := by
  obtain ⟨S,W,e,p,D,_,rfl,rfl,hW,he,hp,hp₀,hc,hf,hg,rfl⟩ := hm
  let F := S.chargedAspect W p D ν
  have hh := S.charged_sheet W e p hW he hp hp₀ D hc hν hf hg
  have hk := hh.2.2.2
  have ht := (Real.sqrt_le_iff.mp hk).2
  have hx : mCharged ν (S.charge D) S.aC ^ 2 ≤
      SkyMomentum.energy F ^ 2 - ‖SkyMomentum.dipole F‖ ^ 2 := by linarith only [ht]
  constructor
  · exact Real.le_sqrt_of_sq_le hx
  · intro h
    have heq := Real.sq_sqrt ((sq_nonneg _).trans hx)
    change invariantMass F ^ 2 = _ at heq
    change invariantMass F = _ at h
    rw [h] at heq
    refine ((S.charged_sheet_iff W e p hW he hp hp₀ hc D hν hf hg).mp ?_).1
    apply le_antisymm _ hk
    exact Real.le_sqrt_of_sq_le (by linarith only [heq])


theorem screen_member (L : Parameters) (ht : L.δ ≤ T)
    (hQ : 0 ≤ Q) (hν : 0 ≤ ν) (hcuts : (fun _ => T) ∈ cuts) :
    L.mass Q ν ∈ screenMasses ν Q L.a cuts := by
  have hW : ContDiff ℝ 1 (0 : Base → V3) := contDiff_const
  have he := (L.energy_smooth Q).continuous
  have hp := (L.trace_smooth Q ν).continuous
  have hp₀ : ∀ x ∈ S2, 0 ≤ L.trace Q ν (0,x) := fun x _ => (L.initial_trace Q ν x).ge
  have hf := L.screen_closed ht Q
  have hc := L.screen_cross ht Q ν
  have hm : ∀ η : Angle, ∀ s ∈ Icc 0 T, (L.screen ht).remaining 0 (L.energy Q) (L.field Q) η s :=
    fun η s h => L.screen_remaining ht Q η s h.1
  refine ⟨L.screen ht,0,L.energy Q,L.trace Q ν,L.field Q,hcuts,L.screen_area ht,
    L.screen_charge ht Q hQ,hW,he,hp,hp₀,hc,hf,hm,?_⟩
  have hz := (L.screen ht).charged_sheet 0 (L.energy Q) (L.trace Q ν)
    hW he hp hp₀ (L.field Q) hc hν hf hm
  let F := (L.screen ht).chargedAspect 0 (L.trace Q ν) (L.field Q) ν
  have hu : 0 ≤ SkyMomentum.energy F := (norm_nonneg _).trans hz.2.2.1.le
  have hF : F = L.cutAspect Q ν T := funext fun θ => funext fun φ => L.screen_aspect ht Q ν θ φ
  change L.mass Q ν = invariantMass F
  rw [invariantMass,hF,L.cut_dipole Q ν ht,norm_zero,zero_pow (by norm_num),sub_zero,
    Real.sqrt_sq (hF ▸ hu),L.cut_energy Q ν ht]


/-- The minimization and its finite attainment hold even if only one
constant-affine-time observation function is allowed. -/
theorem sharp_invariant (ha : 0 < a) (hT : 0 < T) (hQ : 0 ≤ Q) (hν : 0 ≤ ν)
    (hcuts : (fun _ => T) ∈ cuts) :
    IsGLB (screenMasses ν Q a cuts) (mCharged ν Q a) ∧
      (mCharged ν Q a ∈ screenMasses ν Q a cuts ↔ ChargedPenrose.ae ν Q ≤ a) := by
  have hh (n : ℕ) : (cylinders ha hT Q ν n).mass Q ν ∈ screenMasses ν Q a cuts :=
    screen_member _ (before_cut ha hT n).le hQ hν hcuts
  refine ⟨⟨fun _ h => (mass_bound hν h).1,?_⟩,fun h => (mass_bound hν h).2 rfl,?_⟩
  · intro u hu
    exact ge_of_tendsto (mass_limit ha hT hν) (Eventually.of_forall fun n => hu (hh n))
  · intro he
    have hm : (cylinders ha hT Q ν 0).mass Q ν = mCharged ν Q a :=
      ((cylinders ha hT Q ν 0).cut_energy Q ν (before_cut ha hT 0).le).symm.trans
        (attained ha hT he 0)
    exact hm ▸ hh 0

theorem fixed_separation (ha : 0 < a) (hT : 0 < T) (hQ : 0 ≤ Q) (hν : 0 ≤ ν) :
    IsGLB (screenMasses ν Q a {fun _ => T}) (mCharged ν Q a) ∧
      (mCharged ν Q a ∈ screenMasses ν Q a {fun _ => T} ↔ ChargedPenrose.ae ν Q ≤ a) :=
  sharp_invariant ha hT hQ hν rfl

theorem arbitrary_graphs (ha : 0 < a) (hQ : 0 ≤ Q) (hν : 0 ≤ ν) :
    IsGLB (screenMasses ν Q a univ) (mCharged ν Q a) ∧
      (mCharged ν Q a ∈ screenMasses ν Q a univ ↔ ChargedPenrose.ae ν Q ≤ a) :=
  sharp_invariant ha one_pos hQ hν (mem_univ _)

end Layer

end RN


end

end NullPenrose.ShearedFit
