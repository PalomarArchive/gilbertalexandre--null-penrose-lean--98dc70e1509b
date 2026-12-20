module

public import NullPenrose.Restart.PulseDatum

/-!
# Sharp invariant-mass infimum among shear-free electrovacuum constraint data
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

namespace Pulse

namespace Round

open Layer

variable (L : Parameters) (Q ν : ℝ) {T : ℝ} (hT : L.δ ≤ T) (hL : L.b = L.a)

def datum : Datum L.a Q ν T where
  S := L.screen hT
  W := 0
  p := L.trace Q ν
  D := L.field Q
  A := 0
  r z := L.positive z.1
  smooth := round_smooth L.size_smooth
  shift := contDiff_const
  trace := L.trace_smooth Q ν
  electric := (L.coulomb_smooth Q).comp contDiff_fst
  radiation := contDiff_const
  gauge := contDiff_const
  radius := L.positive_smooth.comp contDiff_fst
  positive _ := L.positive_pos _
  metric _ := rfl
  time := rfl
  size := by
    refine ⟨L.b,L.ha.trans_le L.hab,funext fun _ => add_comm _ _,fun s hs _ => ?_⟩
    change L.positive s = _
    rw [L.positive_eq (L.hδ.le.trans (hT.trans hs)),L.radius_outer (hT.trans hs),add_comm]
  increasing s hs _ _ := by
    change 1 ≤ deriv L.positive s
    rw [(L.positive_derivative hs).deriv]
    exact cutoff.one_le_rδ' L.hδ L.hab s
  exact_shift _ := ⟨fun _ => 0,contDiff_const,tgrad_const _⟩
  marginal := L.initial_trace Q ν
  horizontal _ _ _ := rfl
  magnetic _ := rfl
  tangential s _ := hasDerivAt_const s 0
  endpoints _ _ _ := ⟨rfl,rfl⟩
  area := L.screen_area hT
  density s _ η := by
    rw [L.screen_volume]
    exact mul_div_cancel₀ _ (L.size_pos _).ne'
  closed := L.screen_closed hT Q
  focusing η _ hs := by
    have hz : project (axes η) 0 = 0 := by ext i; simp [project]
    simp [L.screen_j hT η hs.1,Parameters.density,Parameters.acceleration,
      ConvexCutoff.rδ'',hL,Parameters.field,hz]
  momentum η s _ := by
    rw [L.screen_mixed]
    have hz : project (axes η) 0 = 0 := by ext i; simp [project]
    simp [Parameters.field,hz]
  cross := L.screen_cross hT Q ν


theorem measured :
    (datum L Q ν hT hL).mass = |L.mass Q ν| := by
  let F := L.cutAspect Q ν T
  have he : (datum L Q ν hT hL).aspect = F :=
    funext fun θ => funext fun φ => L.screen_aspect hT Q ν θ φ
  have hd : SkyMomentum.dipole F = 0 := L.cut_dipole Q ν hT
  have hk : SkyMomentum.energy F = L.mass Q ν := L.cut_energy Q ν hT
  rw [Datum.mass,he,Layer.invariantMass,hd,hk,norm_zero,
    zero_pow (by norm_num),sub_zero,Real.sqrt_sq_eq_abs]

end Round


variable {a Q ν T : ℝ}

/-- Equality is realized by the zero-width correction on every fixed cylinder. -/
theorem attained (ha : 0 < a) (hT : 0 < T) (hν : 0 ≤ ν)
    (he : ChargedPenrose.ae ν Q ≤ a) :
    ∃ E : Datum a Q ν T, E.mass = mCharged ν Q a := by
  let L := Layer.cylinders ha hT Q ν 0
  have ht : L.δ ≤ T := (Layer.before_cut ha hT 0).le
  have hL : L.b = L.a := max_eq_left he
  have h : L.mass Q ν = mCharged ν Q a := (L.cut_energy Q ν ht).symm.trans
    (Layer.attained ha hT he 0)
  refine ⟨Round.datum L Q ν ht hL,?_⟩
  exact (Round.measured L Q ν ht hL).trans ((congrArg (|·|) h).trans (abs_of_pos (mCharged_pos ha hν)))

/-- The sharp limit uses a single Maxwell field with no residual matter,
even on the overcharged branch. -/
theorem approximation (ha : 0 < a) (hT : 0 < T) (hν : 0 ≤ ν)
    (he : a < ChargedPenrose.ae ν Q) :
    ∃ E : ℕ → Datum a Q ν T,
      Tendsto (fun n => SkyMomentum.energy (E n).aspect) atTop (𝓝 (mCharged ν Q a)) ∧
      Tendsto (fun n => SkyMomentum.dipole (E n).aspect) atTop (𝓝 0) ∧
      Tendsto (fun n => (E n).mass) atTop (𝓝 (mCharged ν Q a)) := by
  have hb : a < bStar ν Q a := he.trans_le (le_max_right _ _)
  obtain ⟨C,ha',hb'⟩ := amplitude_exists ha hb
  let L := Layer.cylinders ha hT Q ν
  have ht (n : ℕ) : 2*(L n).δ ≤ T := by
    change 2*(T/2 * (1/((n:ℝ)+1))) ≤ T
    have h₁ : 1/((n:ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; simp
    linarith only [mul_le_of_le_one_right (half_pos hT).le h₁]
  have hh := C.limit Q ν hν
  rw [hb'] at hh
  have hd : Tendsto (fun n => (L n).δ) atTop (𝓝[>] 0) := Layer.thickness ha hT
  have ha₁ : ∃ E : ℕ → Datum a Q ν T,
      ∀ n, (E n).aspect = C.aspect Q ν (L n).δ := by
    rw [← ha']
    exact ⟨fun n => C.datum Q ν (L n).hδ (ht n), fun n => C.datum_aspect Q ν _ _⟩
  obtain ⟨E,hE⟩ := ha₁
  refine ⟨E,?_⟩
  simp_rw [Datum.mass,hE]
  exact ⟨hh.1.comp hd,hh.2.1.comp hd,hh.2.2.comp hd⟩

theorem sharpness (ha : 0 < a) (hT : 0 < T) (hQ : 0 ≤ Q) (hν : 0 ≤ ν) :
    IsGLB (Set.range (Datum.mass (a:=a) (Q:=Q) (ν:=ν) (T:=T))) (mCharged ν Q a) ∧
      ((∃ E : Datum a Q ν T, E.mass = mCharged ν Q a) ↔ ChargedPenrose.ae ν Q ≤ a) := by
  refine ⟨⟨?_,?_⟩,?_,attained ha hT hν⟩
  · rintro _ ⟨E,rfl⟩
    exact (E.lower hQ hν).1
  · intro y hy
    rcases le_or_gt (ChargedPenrose.ae ν Q) a with he|he
    · obtain ⟨E,hE⟩ := attained ha hT hν he
      exact hy ⟨E,hE⟩
    obtain ⟨E,_,_,hE⟩ := approximation ha hT hν he
    exact ge_of_tendsto hE (Eventually.of_forall fun n => hy ⟨E n,rfl⟩)
  · rintro ⟨E,hE⟩
    exact (E.lower hQ hν).2 hE

end Pulse

end RN


end

end NullPenrose.ShearedFit
