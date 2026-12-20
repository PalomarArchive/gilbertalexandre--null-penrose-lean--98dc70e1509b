module

public import NullPenrose.Restart.PulseRound

/-!
# Sharpness with the full Einstein and Maxwell equations on the null hypersurface
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Fit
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

namespace Development

open RadialChart

open Component Stereo

variable {a Q ν T : ℝ}

/-- A shear-free normalized datum with an actual smooth four-dimensional
metric and field obeying the field equations along the hypersurface. -/
abbrev Realized (a Q ν T : ℝ) := {E : Datum a Q ν T // Realizable E}

def masses (a Q ν T : ℝ) := Set.range (fun E : Realized a Q ν T => E.val.mass)

/-- Each member of the superextremal approximating family has nonconstant
initial radius and carries transverse radiation strictly inside the cut. -/
def Active (E : Datum a Q ν T) : Prop :=
  (∃ u ∈ S2, ∃ v ∈ S2, E.r (0,u) < E.r (0,v)) ∧
    (∃ s ∈ Ioo 0 T, ∃ u ∈ S2, E.D.t (s,u) ≠ 0)

theorem active (C : Amplitude) (Q ν : ℝ) {δ T : ℝ} (hδ : 0 < δ) (ht : 2*δ ≤ T) :
    Active (C.datum Q ν hδ ht) := by
  let u : V3 := ![1,0,0]
  let v : V3 := ![0,0,1]
  have hu : u ∈ S2 := by simp [S2,u,dot3]
  have hv : v ∈ S2 := by simp [S2,v,dot3]
  have he : C.weight (u 2) = C.d := by
    rw [C.weight_eq hu]
    simp only [Amplitude.raw,show u 2 = 0 from rfl,zero_pow (mul_pos zero_lt_two C.hN).ne',
      sub_zero,mul_one]
  have hn : C.weight (v 2) = 0 := by
    rw [C.weight_eq hv]
    simp [Amplitude.raw,v]
  constructor
  · refine ⟨u,hu,v,hv,?_⟩
    change C.r (δ,u 2) (0/δ) < C.r (δ,v 2) (0/δ)
    rw [zero_div,C.r_initial (p := (δ,u 2)) hδ.le,C.r_initial (p := (δ,v 2)) hδ.le]
    simp only [he,hn]
    linarith [C.hd]
  · obtain ⟨y,hy,hp⟩ := early.active
    refine ⟨y*δ,⟨mul_pos hy.1 hδ,(mul_lt_mul_of_pos_right hy.2 hδ).trans_le ht⟩,u,hu,?_⟩
    have hr : 0 < C.power (δ,u 2) y := by
      rw [Amplitude.power]
      exact add_pos_of_pos_of_nonneg
        (mul_pos (C.choice_mem _).1 (sq_pos_of_pos hp))
        (mul_nonneg (sub_nonneg.mpr (C.choice_mem _).2.le) (sq_nonneg _))
    have hh := C.t_norm δ Q (y*δ) hu
    rw [mul_div_cancel_right₀ _ hδ.ne',he] at hh
    change (C.maxwell δ Q).t (y*δ,u) ≠ 0
    intro h
    rw [h,zero_dotProduct] at hh
    exact (div_pos (mul_pos (mul_pos C.hd (C.r_pos _ _)) hr)
      (sq_pos_of_pos hδ)).ne hh


theorem realized_equality (ha : 0 < a) (hT : 0 < T) (hν : 0 ≤ ν)
    (he : ChargedPenrose.ae ν Q ≤ a) :
    ∃ E : Realized a Q ν T, E.val.mass = mCharged ν Q a := by
  let L := Layer.cylinders ha hT Q ν 0
  have ht : L.δ ≤ T := (Layer.before_cut ha hT 0).le
  have hL : L.b = L.a := max_eq_left he
  have h : L.mass Q ν = mCharged ν Q a := (L.cut_energy Q ν ht).symm.trans
    (Layer.attained ha hT he 0)
  refine ⟨⟨Round.datum L Q ν ht hL,_,RoundExtension.realize L Q ν ht hL⟩,?_⟩
  exact (Round.measured L Q ν ht hL).trans ((congrArg (|·|) h).trans (abs_of_pos (mCharged_pos ha hν)))

theorem realized_approximation (ha : 0 < a) (hT : 0 < T) (hν : 0 ≤ ν)
    (he : a < ChargedPenrose.ae ν Q) :
    ∃ E : ℕ → Realized a Q ν T,
      (∀ n, Active (E n).val) ∧
      Tendsto (fun n => SkyMomentum.energy (E n).val.aspect) atTop (𝓝 (mCharged ν Q a)) ∧
      Tendsto (fun n => SkyMomentum.dipole (E n).val.aspect) atTop (𝓝 0) ∧
      Tendsto (fun n => (E n).val.mass) atTop (𝓝 (mCharged ν Q a)) := by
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
  have ha₁ : ∃ E : ℕ → Realized a Q ν T,
      ∀ n, Active (E n).val ∧ (E n).val.aspect = C.aspect Q ν (L n).δ := by
    rw [← ha']
    exact ⟨fun n => ⟨C.datum Q ν (L n).hδ (ht n),_,realize_pulse C Q ν _ _⟩,
      fun n => ⟨active C Q ν _ _, C.datum_aspect Q ν _ _⟩⟩
  obtain ⟨E,hE⟩ := ha₁
  refine ⟨E,fun n => (hE n).1,?_⟩
  have h (n) := (hE n).2
  simp_rw [Datum.mass,h]
  exact ⟨hh.1.comp hd,hh.2.1.comp hd,hh.2.2.comp hd⟩

theorem realized_sharpness (ha : 0 < a) (hT : 0 < T) (hQ : 0 ≤ Q) (hν : 0 ≤ ν) :
    IsGLB (masses a Q ν T) (mCharged ν Q a) ∧
      (mCharged ν Q a ∈ masses a Q ν T ↔ ChargedPenrose.ae ν Q ≤ a) := by
  refine ⟨⟨?_,?_⟩,?_,realized_equality ha hT hν⟩
  · rintro _ ⟨E,rfl⟩
    exact (E.val.lower hQ hν).1
  · intro y hy
    rcases le_or_gt (ChargedPenrose.ae ν Q) a with he|he
    · obtain ⟨E,hE⟩ := realized_equality ha hT hν he
      exact hy ⟨E,hE⟩
    obtain ⟨E,_,_,_,hE⟩ := realized_approximation ha hT hν he
    exact ge_of_tendsto hE (Eventually.of_forall fun n => hy ⟨E n,rfl⟩)
  · rintro ⟨E,hE⟩
    exact (E.val.lower hQ hν).2 hE

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
