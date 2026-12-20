module

public import NullPenrose.ShearedComplete.D3LowerSemicontinuity

/-!
# Pointwise equality along every smooth branch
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


namespace Beam

variable (N : Beam) {D : Set ℝ}

lemma A_cont (hd : D ⊆ Ici 0)
    (h : ∀ i j, ContinuousOn (fun s => N.Dm s i j) D) (i j : Fin 2) :
    ContinuousOn (fun s => N.A s i j) D := by
  have hc (k : Fin 2) : ContinuousOn (fun s => adj (N.M s) k j) D := by
    have hm (k l) := (N.M_cont k l).mono hd
    fin_cases k <;> fin_cases j <;> simp only [adj,Matrix.of_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one,Fin.zero_eta,Fin.mk_one] <;> fun_prop
  have he (s : ℝ) : N.A s i j =
      (N.ρ s)⁻¹ * (∑ k, N.Dm s i k * adj (N.M s) k j) := by
    rw [← N.M_det,← Matrix.mul_apply]
    rfl
  simp only [he]
  exact ((N.ρ_cont.mono hd).inv₀ (fun s hs => (N.ρ_pos (hd hs)).ne')).mul
    (continuousOn_finsetSum _ fun k _ => (h i k).mul (hc k))

lemma target_cont (hd : D ⊆ Ici 0)
    (h : ∀ i j, ContinuousOn (fun s => N.Dm s i j) D) :
    ContinuousOn N.target D := by
  have hx : ContinuousOn N.Xvec D := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact continuousOn_const.mul (N.h.k_cont.mono hd)
    exact continuousOn_const
  have hv : ContinuousOn N.Vvec D := by
    apply continuousOn_pi.mpr
    intro i
    change ContinuousOn (fun s => ∑ j, N.A s i j * N.Uvec s j) D
    exact continuousOn_finsetSum Finset.univ fun j _ =>
      (N.A_cont hd h i j).mul ((N.Uvec_cont j).mono hd)
  exact ((continuousOn_const (c := (1/2:ℝ))).smul hx).sub hv

end Beam


namespace Complete

variable (S : Complete) (Z : Test uncharged) (ω : Angle) {D : Set ℝ}

lemma Dm_cont (h : ∀ i j, ContinuousOn (fun s => (S.X ω).Dm s i j) D) (i j : Fin 2) :
    ContinuousOn (fun s => (S.beam Z ω).Dm s i j) D := by
  change ContinuousOn (fun s => ((S.X ω).rotated (Z.angle ω)).Dm s i j) D
  simp only [D3Ray.rotated_Dm,Turn.matrix,Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun k _ =>
    (continuousOn_finsetSum _ fun l _ => continuousOn_const.mul (h l k)).mul continuousOn_const

lemma project_cont {F : Base → V3} (h : ContinuousOn (fun s => F (s,sky ω)) D) :
    ContinuousOn (fun s => project (axes ω) (F (s,sky ω))) D :=
  continuousOn_pi.mpr fun i =>
    (show Continuous (fun v : V3 => v ⬝ᵥ axes ω i) from
      continuous_id.dotProduct continuous_const).comp_continuousOn h

lemma connection_cont (hd : D ⊆ Ici 0) (h : ContinuousOn (fun s => S.W (s,sky ω)) D) :
    ContinuousOn (S.connection ω) D := by
  have hm (i j) := (NonzeroImpactRay.continuousOn_ofPM (S.X ω).continuousOn_α
    (S.X ω).continuousOn_β i j).mono hd
  have hw (k : Fin 2) : ContinuousOn (fun s => S.w ω s k) D :=
    continuousOn_pi.mp (project_cont ω h) k
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact ((hm 1 1).mul (hw 0)).sub ((hm 1 0).mul (hw 1))
  exact ((hm 0 0).mul (hw 1)).sub ((hm 0 1).mul (hw 0))


lemma exact_branch (h : S.Exact Z ω) (ho : IsOpen D) (hd : D ⊆ Ioi 0)
    (hw : ContinuousOn (fun s => S.W (s,sky ω)) D)
    (hj : ContinuousOn (S.X ω).j D) (he : ContinuousOn (fun s => S.e (s,sky ω)) D)
    (hJ : ContinuousOn (fun s => S.Jm (s,sky ω)) D)
    (hD : ∀ i j, ContinuousOn (fun s => (S.X ω).Dm s i j) D) :
    ∀ s ∈ D, (S.X ω).j s = 0 ∧ S.e (s,sky ω) = 0 ∧ S.mixed ω s = 0 ∧ S.Aligned Z ω s := by
  have hm := ae_restrict_of_ae_restrict_of_subset hd h.2.2
  have h' := hd.trans Ioi_subset_Ici_self
  have hl := (vec_continuous (Z.angle ω)).comp_continuousOn (S.connection_cont ω h' hw)
  have hr := ((S.beam Z ω).ρ_cont.mono h').smul
    ((S.beam Z ω).target_cont h' (S.Dm_cont Z ω hD))
  intro s hs
  exact ⟨Measure.eqOn_open_of_ae_eq (hm.mono fun _ h => h.1) ho hj continuousOn_const hs,
    Measure.eqOn_open_of_ae_eq (hm.mono fun _ h => h.2.1) ho he continuousOn_const hs,
    Measure.eqOn_open_of_ae_eq (hm.mono fun _ h => h.2.2.1) ho
      (project_cont ω hJ) continuousOn_const hs,
    Measure.eqOn_open_of_ae_eq (hm.mono fun _ h => h.2.2.2) ho hl hr hs⟩

end Complete

end RN


end

end NullPenrose.ShearedFit
