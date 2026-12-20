module

public import NullPenrose.ShearedComplete.RadiationEquality
public import NullPenrose.ShearedComplete.D3Pointwise

/-!
# Pointwise reconstruction of the electromagnetic state from the zero-gap criterion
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

lemma projected_cont {J : ℝ → Plane} (hd : D ⊆ Ici 0) (h : ContinuousOn J D) :
    ContinuousOn (fun s => P (N.M s) (J s)) D := by
  have hm (i j) := (N.M_cont i j).mono hd
  have hj (i) := continuousOn_pi.mp h i
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact ((hm 1 1).mul (hj 0)).sub ((hm 1 0).mul (hj 1))
  exact ((hm 0 0).mul (hj 1)).sub ((hm 0 1).mul (hj 0))

lemma mixed_cont {p b : ℝ → ℝ} (hd : D ⊆ Ici 0) (hp : ContinuousOn p D)
    (hb : ContinuousOn b D) :
    ContinuousOn (fun s => (N.M s).det • Maxwell.momentum (N.C s) (p s) (b s)) D := by
  simp only [N.M_det]
  have hc := N.C_cont.mono hd
  refine (N.ρ_cont.mono hd).smul (continuousOn_pi.mpr fun i => ?_)
  fin_cases i
  · simp [Maxwell.momentum]
    fun_prop
  simp [Maxwell.momentum]
  fun_prop


lemma state_of_ae {J : ℝ → Plane} {e p b q : ℝ → ℝ}
    (ho : IsOpen D) (hd : D ⊆ Ici 0) (ht : ContinuousOn N.t D) (hJ : ContinuousOn J D)
    (hj : ContinuousOn N.j D) (he : ContinuousOn e D) (hp : ContinuousOn p D)
    (hb : ContinuousOn b D) (hq : ContinuousOn q D)
    (h : ∀ᵐ s ∂MeasureTheory.volume.restrict D,
      Maxwell.RNState (N.M s) (N.t s) (J s) (N.Uvec s)
        (N.j s) (e s) (p s) (b s) (q s) (N.C s)) :
    ∀ s ∈ D, Maxwell.RNState (N.M s) (N.t s) (J s) (N.Uvec s)
      (N.j s) (e s) (p s) (b s) (q s) (N.C s) := by
  have hc := N.C_cont.mono hd
  have hm : ContinuousOn (fun s => N.M s 1) D :=
    continuousOn_pi.mpr fun i => (N.M_cont 1 i).mono hd
  intro s hs
  exact ⟨Measure.eqOn_open_of_ae_eq (h.mono fun _ v => v.transverse) ho ht (hc.smul hm) hs,
    Measure.eqOn_open_of_ae_eq (h.mono fun _ v => v.focusing) ho hj (hc.pow 2) hs,
    Measure.eqOn_open_of_ae_eq (h.mono fun _ v => v.energy) ho he
      ((hp.pow 2).add (hb.pow 2)) hs,
    Measure.eqOn_open_of_ae_eq (h.mono fun _ v => v.mixed) ho (N.projected_cont hd hJ)
      (N.mixed_cont hd hp hb) hs,
    Measure.eqOn_open_of_ae_eq (h.mono fun _ v => v.electric) ho
      (hp.sub (hc.mul ((N.Uvec_cont 0).mono hd))) hq hs,
    Measure.eqOn_open_of_ae_eq (h.mono fun _ v => v.magnetic) ho
      (hb.add (hc.mul ((N.Uvec_cont 1).mono hd))) continuousOn_const hs⟩

end Beam


namespace Radiation

variable (A : Radiation) (S : Complete) (h : A.Regular) {θ : Voltage}
  (Z : Test θ) (ω : Angle) {D : Set ℝ}

lemma Dm_cont (hh : ∀ i j, ContinuousOn (fun s => (S.X ω).Dm s i j) D) (i j : Fin 2) :
    ContinuousOn (fun s => (A.beam S h Z ω).Dm s i j) D := by
  change ContinuousOn (fun s => ((S.X ω).rotated (Z.angle ω)).Dm s i j) D
  simp only [D3Ray.rotated_Dm,Turn.matrix,Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun k _ =>
    (continuousOn_finsetSum _ fun l _ => continuousOn_const.mul (hh l k)).mul continuousOn_const


lemma beam_current_cont : Continuous (A.beam S h Z ω).t := by
  have he : (A.beam S h Z ω).t = A.rotated Z ω := funext (A.beam_t S h Z ω)
  rw [he]
  exact (A.tail h Z ω).continuous

lemma exact_branch (hv : A.Exact S h Z ω) (ho : IsOpen D) (hd : D ⊆ Ioi 0)
    (hw : ContinuousOn (fun s => S.W (s,sky ω)) D)
    (hj : ContinuousOn (S.X ω).j D) (he : ContinuousOn (fun s => S.e (s,sky ω)) D)
    (hJ : ContinuousOn (fun s => S.Jm (s,sky ω)) D)
    (hD : ∀ i j, ContinuousOn (fun s => (S.X ω).Dm s i j) D)
    (hp : ContinuousOn (fun s => A.electric (s,sky ω)) D)
    (hb : ContinuousOn (fun s => A.magnetic (s,sky ω)) D) :
    ∀ s ∈ D, A.Electrovac S h Z ω s ∧ A.Aligned S h Z ω s := by
  have hm := ae_restrict_of_ae_restrict_of_subset hd hv.2.2
  have h' := hd.trans Ioi_subset_Ici_self
  have hl := (vec_continuous (Z.angle ω)).comp_continuousOn (S.connection_cont ω h' hw)
  have hr := ((A.beam S h Z ω).ρ_cont.mono h').smul
    ((A.beam S h Z ω).target_cont h' (A.Dm_cont S h Z ω hD))
  intro s hs
  refine ⟨?_,Measure.eqOn_open_of_ae_eq (hm.mono fun _ h => h.2) ho hl hr hs⟩
  exact (A.beam S h Z ω).state_of_ae ho h' (A.beam_current_cont S h Z ω).continuousOn
    ((vec_continuous (Z.angle ω)).comp_continuousOn (Complete.project_cont ω hJ))
    hj he hp hb (((Maxwell.voltage_weight Z).cont ω).mono h')
    (hm.mono fun _ h => h.1) s hs


lemma initial_electric (hp : ContinuousOn (fun s => A.electric (s,sky ω)) (Ici 0))
    (he : ∀ s, 0 < s → A.Electrovac S h Z ω s) :
    A.electric (0,sky ω) = θ.val / Z.a := by
  let N := A.beam S h Z ω
  have h' : EqOn (fun s => A.electric (s,sky ω) - N.C s * N.Uvec s 0)
      (fun s => Z.φ₁ s (sky ω)) (Ioi 0) := fun s hs => (he s hs).electric
  have hi := h'.of_subset_closure (hp.sub (N.C_cont.mul (N.Uvec_cont 0)))
    ((Maxwell.voltage_weight Z).cont ω) Ioi_subset_Ici_self
    (by rw [closure_Ioi]) (show (0:ℝ) ∈ Ici 0 from le_rfl)
  simp only [N.Uvec_zero,Pi.zero_apply,mul_zero,sub_zero] at hi
  rw [hi]
  simp [Test.φ₁,Test.radius,(Z.domain ω).R_zero,q₀,charge,D,Q,f,factor,Z.ha.ne']
  field_simp [Z.ha.ne']

lemma initial_magnetic (hb : ContinuousOn (fun s => A.magnetic (s,sky ω)) (Ici 0))
    (he : ∀ s, 0 < s → A.Electrovac S h Z ω s) :
    A.magnetic (0,sky ω) = 0 := by
  let N := A.beam S h Z ω
  have h' : EqOn (fun s => A.magnetic (s,sky ω) + N.C s * N.Uvec s 1)
      (fun _ => 0) (Ioi 0) := fun s hs => (he s hs).magnetic
  have hi := h'.of_subset_closure (hb.add (N.C_cont.mul (N.Uvec_cont 1)))
    continuousOn_const Ioi_subset_Ici_self (by rw [closure_Ioi]) (show (0:ℝ) ∈ Ici 0 from le_rfl)
  simpa only [N.Uvec_zero,Pi.zero_apply,mul_zero,add_zero] using hi

end Radiation

end RN


end

end NullPenrose.ShearedFit
