module

public import NullPenrose.ShearedComplete.D3Pointwise

/-!
# The connection and Green remainders separately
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


namespace Complete

variable (S : Complete) (Z : Test uncharged) (ω : Angle)

/-- The integrand of the connection square. -/
def connectionPart (s : ℝ) :=
  let N := S.beam Z ω
  S.square Z ω s + remaining (N.M s) (Turn.vec (Z.angle ω) (S.mixed ω s))
    (N.Uvec s) (S.e (s,sky ω)) ((S.X ω).j s)

/-- The Green and Picone squares, with the focusing square included. -/
def greenPart (s : ℝ) :=
  let N := S.beam Z ω
  S.optical Z ω s + (N.M s).det * (S.X ω).j s *
    Complex.normSq (((N.F s):ℂ) + N.π₀ s) / N.F s

def connectionLoss := ∫ s in Ioi (0:ℝ), S.connectionPart Z ω s
def greenLoss := ∫ s in Ioi (0:ℝ), S.greenPart Z ω s

lemma remainder_split (s : ℝ) :
    S.remainder Z ω s = S.connectionPart Z ω s + S.greenPart Z ω s := by
  simp only [remainder,connectionPart,greenPart,matter,source]
  ring

lemma connection_nonneg (hl : S.Laws) {s : ℝ} (hs : 0 < s) (hn : s ∉ (S.X ω).cuts) :
    0 ≤ S.connectionPart Z ω s :=
  add_nonneg (div_nonneg (sq_nonnegative _) ((S.beam Z ω).ρ_pos hs.le).le)
    ((S.cone_rotated hl ω (Z.angle ω) hs hn).remaining_nonneg _)

lemma green_nonneg {s : ℝ} (hs : 0 < s) :
    0 ≤ S.greenPart Z ω s := by
  let N := S.beam Z ω
  have h := N.ρ_pos hs.le
  rw [← N.M_det] at h
  exact add_nonneg (add_nonneg (N.dir_nonneg hs) (N.optical_nonneg hs))
    (div_nonneg (mul_nonneg (mul_nonneg h.le ((S.X ω).hj0 s hs.le)) (Complex.normSq_nonneg _))
      (N.F_pos hs).le)

end Complete


lemma P_cont {D : Set ℝ} {M : ℝ → M2} {v : ℝ → Plane}
    (hM : ∀ i j, ContinuousOn (fun s => M s i j) D) (hv : ContinuousOn v D) :
    ContinuousOn (fun s => P (M s) (v s)) D := by
  have hw := continuousOn_pi.mp hv
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact ((hM 1 1).mul (hw 0)).sub ((hM 1 0).mul (hw 1))
  exact ((hM 0 0).mul (hw 1)).sub ((hM 0 1).mul (hw 0))

lemma sq_cont {D : Set ℝ} {v : ℝ → Plane} (hv : ContinuousOn v D) :
    ContinuousOn (fun s => sq (v s)) D :=
  ((continuousOn_pi.mp hv 0).pow 2).add ((continuousOn_pi.mp hv 1).pow 2)

namespace Layered

variable (S : Layered) (Z : Test uncharged) (ω : Angle)

lemma square_cont (h : S.RegularField S.W) :
    ContinuousOn (S.toComplete.square Z ω) (S.interior ω) := by
  have hd : S.interior ω ⊆ Ici 0 := fun _ hs => hs.1.le
  have hl := (vec_continuous (Z.angle ω)).comp_continuousOn
    (S.toComplete.connection_cont ω hd (S.along ω h))
  have hr := ((S.toComplete.beam Z ω).ρ_cont.mono hd).smul
    ((S.toComplete.beam Z ω).target_cont hd (S.toComplete.Dm_cont Z ω (S.Dm_cont ω)))
  exact (sq_cont (hl.sub hr)).div ((S.toComplete.beam Z ω).ρ_cont.mono hd)
    (fun _ hs => ((S.toComplete.beam Z ω).ρ_pos hs.1.le).ne')


lemma connection_cont (hW : S.RegularField S.W) (he : S.RegularField S.e)
    (hj : ContinuousOn (S.X ω).j (S.interior ω))
    (hJ : ContinuousOn (fun s => S.Jm (s,sky ω)) (S.interior ω)) :
    ContinuousOn (S.toComplete.connectionPart Z ω) (S.interior ω) := by
  let N := S.toComplete.beam Z ω
  have hd : S.interior ω ⊆ Ici 0 := fun _ hs => hs.1.le
  have hr := N.ρ_cont.mono hd
  have hm (i j) := (N.M_cont i j).mono hd
  have hu (i) := (N.Uvec_cont i).mono hd
  have hp := P_cont hm ((vec_continuous (Z.angle ω)).comp_continuousOn
    (Complete.project_cont ω hJ))
  have hU : ContinuousOn N.Uvec (S.interior ω) := continuousOn_pi.mpr hu
  have hP := ((continuousOn_pi.mp hp 0).mul (hu 0)).add
    ((continuousOn_pi.mp hp 1).mul (hu 1))
  have hdet : ContinuousOn (fun s => (N.M s).det) (S.interior ω) := by
    simp only [N.M_det]
    exact hr
  exact (S.square_cont Z ω hW).add (((hdet.mul (S.along ω he)).sub hP).add
    ((hdet.mul hj).mul (sq_cont hU)))

lemma interior_ae : S.interior ω =ᵐ[MeasureTheory.volume] Ioi 0 := by
  have h : ∀ᵐ t ∂(MeasureTheory.volume : Measure ℝ), t ∉ (S.X ω).cuts :=
    ae_iff.mpr (by
      simp only [not_not]
      exact (S.X ω).finite.measure_zero MeasureTheory.volume)
  filter_upwards [h] with t ht
  exact ⟨fun hv => hv.1,fun hv => ⟨hv,ht⟩⟩


lemma parts_integrable (hl : S.toComplete.Laws)
    (hW : S.RegularField S.W) (he : S.RegularField S.e)
    (hj : ContinuousOn (S.X ω).j (S.interior ω))
    (hJ : ContinuousOn (fun s => S.Jm (s,sky ω)) (S.interior ω)) :
    IntegrableOn (S.toComplete.connectionPart Z ω) (Ioi 0) ∧
      IntegrableOn (S.toComplete.greenPart Z ω) (Ioi 0) := by
  have hi := (S.toComplete.radial Z ω hl S.cancellation.slow (S.cancellation.radial Z ω)).1
  have hc := (S.connection_cont Z ω hW he hj hJ).aestronglyMeasurable
    (S.interior_open ω).measurableSet (μ := MeasureTheory.volume)
  rw [Measure.restrict_congr_set (S.interior_ae ω)] at hc
  have h₁ : IntegrableOn (S.toComplete.connectionPart Z ω) (Ioi 0) := by
    refine Integrable.mono' hi hc ?_
    filter_upwards [(S.toComplete.beam Z ω).domain_ae] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (S.toComplete.connection_nonneg Z ω hl ht.1 ht.2),
      S.toComplete.remainder_split Z ω]
    exact le_add_of_nonneg_right (S.toComplete.green_nonneg Z ω ht.1)
  refine ⟨h₁,Integrable.congr (hi.sub h₁) (Eventually.of_forall fun t => ?_)⟩
  rw [Pi.sub_apply,S.toComplete.remainder_split Z ω,add_sub_cancel_left]

end Layered


namespace Complete

variable (S : Complete) (Z : Test uncharged) (ω : Angle)

lemma losses_nonneg (hl : S.Laws) :
    0 ≤ S.connectionLoss Z ω ∧ 0 ≤ S.greenLoss Z ω ∧ 0 ≤ (S.beam Z ω).loss := by
  refine ⟨integral_nonneg_of_ae ?_,integral_nonneg_of_ae ?_,(S.beam Z ω).loss_nonneg⟩
  · filter_upwards [(S.beam Z ω).domain_ae] with s hs
    exact S.connection_nonneg Z ω hl hs.1 hs.2
  filter_upwards [(S.beam Z ω).domain_ae] with s hs
  exact S.green_nonneg Z ω hs.1

lemma gap_eq (hi : IntegrableOn (S.connectionPart Z ω) (Ioi 0))
    (hg : IntegrableOn (S.greenPart Z ω) (Ioi 0)) :
    S.gap Z ω = S.connectionLoss Z ω + S.greenLoss Z ω + (S.beam Z ω).loss := by
  simp only [gap,remainder_split,integral_add hi hg,connectionLoss,greenLoss]
  ring

end Complete

end RN


end

end NullPenrose.ShearedFit
