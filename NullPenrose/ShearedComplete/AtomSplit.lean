module

public import NullPenrose.ShearedComplete.AtomGap
public import NullPenrose.ShearedComplete.D3Split

/-!
# Separate integrability of the Green and connection squares under a.e. constraints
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


namespace Atom


namespace Sheet

variable (S : Sheet) (Z : Test uncharged) (ω : Angle)

lemma square_cont :
    ContinuousOn (S.complete.square Z ω) (S.openRay ω) := by
  have hd : S.openRay ω ⊆ Ici 0 := fun _ hs => hs.1.le
  have hl := (vec_continuous (Z.angle ω)).comp_continuousOn
    (S.complete.connection_cont ω hd ((S.along ω).mono hd))
  have hr := ((S.complete.beam Z ω).ρ_cont.mono hd).smul
    ((S.complete.beam Z ω).target_cont hd (S.complete.Dm_cont Z ω (fun i j => (S.Dm_cont ω i j).continuousOn)))
  exact (sq_cont (hl.sub hr)).div ((S.complete.beam Z ω).ρ_cont.mono hd)
    (fun _ hs => ((S.complete.beam Z ω).ρ_pos hs.1.le).ne')


lemma connection_cont :
    ContinuousOn (S.complete.connectionPart Z ω) (S.openRay ω) := by
  let N := S.complete.beam Z ω
  have hd : S.openRay ω ⊆ Ici 0 := fun _ hs => hs.1.le
  have hr := N.ρ_cont.mono hd
  have hm (i j) := (N.M_cont i j).mono hd
  have hu (i) := (N.Uvec_cont i).mono hd
  have hp := P_cont hm ((vec_continuous (Z.angle ω)).comp_continuousOn
    (Complete.project_cont ω (S.Jm_cont ω)))
  have hU : ContinuousOn N.Uvec (S.openRay ω) := continuousOn_pi.mpr hu
  have hP := ((continuousOn_pi.mp hp 0).mul (hu 0)).add
    ((continuousOn_pi.mp hp 1).mul (hu 1))
  have hdet : ContinuousOn (fun s => (N.M s).det) (S.openRay ω) := by
    simp only [N.M_det]
    exact hr
  exact (S.square_cont Z ω).add (((hdet.mul (S.e_cont ω)).sub hP).add
    ((hdet.mul (S.j_cont ω)).mul (sq_cont hU)))

lemma openRay_ae : S.openRay ω =ᵐ[MeasureTheory.volume] Ioi 0 := by
  have h : ∀ᵐ t ∂(MeasureTheory.volume : Measure ℝ), t ∉ S.cuts (sky ω) :=
    ae_iff.mpr (by
      simp only [not_not]
      exact (S.finite (sky ω)).measure_zero MeasureTheory.volume)
  filter_upwards [h] with t ht
  exact ⟨fun hv => hv.1,fun hv => ⟨hv,ht⟩⟩


lemma parts_integrable :
    IntegrableOn (S.complete.connectionPart Z ω) (Ioi 0) ∧
      IntegrableOn (S.complete.greenPart Z ω) (Ioi 0) := by
  obtain ⟨B⟩ := S.exterior_exists
  have hl := S.laws
  have hi := (S.complete.radial Z ω hl B.free.cancellation.slow (B.free.cancellation.radial Z ω)).1
  have hc := (S.connection_cont Z ω).aestronglyMeasurable
    (S.openRay_open ω).measurableSet (μ := MeasureTheory.volume)
  rw [Measure.restrict_congr_set (S.openRay_ae ω)] at hc
  have h₁ : IntegrableOn (S.complete.connectionPart Z ω) (Ioi 0) := by
    refine Integrable.mono' hi hc ?_
    filter_upwards [(S.complete.beam Z ω).domain_ae] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (S.complete.connection_nonneg Z ω hl ht.1 ht.2),
      S.complete.remainder_split Z ω]
    exact le_add_of_nonneg_right (S.complete.green_nonneg Z ω ht.1)
  refine ⟨h₁,Integrable.congr (hi.sub h₁) (Eventually.of_forall fun t => ?_)⟩
  rw [Pi.sub_apply,S.complete.remainder_split Z ω,add_sub_cancel_left]



end Sheet

end Atom

end RN


end

end NullPenrose.ShearedFit
