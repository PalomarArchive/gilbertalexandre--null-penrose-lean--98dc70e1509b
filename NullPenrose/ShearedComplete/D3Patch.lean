module

public import NullPenrose.ShearedComplete.D3Transport

/-!
# Angular flux through moving cuts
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


open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)

namespace Patch

variable (P : Shape) (Z : Test uncharged) (ω : Angle)

def flow (s : ℝ) (x : V3) :=
  (P.T x - s) • tangentPart x (P.D s x) (Z.field (max s 0) x)

def clipped (s : ℝ) (x : V3) :=
  if s ≤ P.T x then flow P Z s x else 0

def divergence (s : ℝ) :=
  if s ≤ P.T (sky ω) then divZS (flow P Z) s ω else 0

lemma regular : Regular (Maxwell.domain Z) (flow P Z) := by
  have hd : Regular (Maxwell.domain Z) (fun s x => tangentPart x (P.D s x)) :=
    Maxwell.regular_of_smooth (ψ := fun s x => tangentPart x (P.D s x)) (r := id)
      continuous_id (fun _ _ _ => (smooth_tangentPart contDiff_snd P.smooth).contDiffAt)
  exact (hd.apply Z.field_regular).weight (P.time.of_le (by norm_num))

lemma tangent (s : ℝ) (x : V3) (hx : x ∈ S2) :
    flow P Z s x ⬝ᵥ x = 0 := by
  simp only [flow,tangentPart_apply,smul_dotProduct,tproj_tangent hx,smul_zero]

lemma transport :
    HasMean (fun ω => ∫ t in (0:ℝ)..P.T (sky ω), divZS (flow P Z) t ω) 0 :=
  moving_stokes (T := P.T)
    (fun t p => Z.smooth_y.continuous.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (Z.domain (t,p)).lt))
    (regular P Z) (P.time.of_le (by norm_num))
    (fun _ _ => (P.positive _ (nVec_dot_self _ _)).le)
    (fun _ _ => by simp [flow]) (fun _ _ _ _ _ => tangent P Z _ _ (nVec_dot_self _ _))


lemma radial : IntegrableOn (divergence P Z ω) (Ioi 0) := by
  have ht := (P.positive (sky ω) (nVec_dot_self _ _)).le
  have hc : Continuous (fun t => divZS (flow P Z) t ω) :=
    (Z.div_cont (regular P Z)).comp (continuous_const.prodMk continuous_id)
  refine continuous_tail ht hc.continuousOn ?_
    (integrableOn_zero (μ := MeasureTheory.volume) (s := Ioi 0)) ?_
  · intro t hs
    rw [divergence,ite_eq_left hs.2.le]
  · intro t hs
    rw [divergence,ite_eq_right hs.not_ge]

lemma integrated :
    (∫ s in Ioi (0:ℝ), divergence P Z ω s) =
      ∫ t in (0:ℝ)..P.T (sky ω), divZS (flow P Z) t ω := by
  have ht := P.positive (sky ω) (nVec_dot_self _ _)
  rw [truncate ht (radial P Z ω) (fun _ hs => by rw [divergence,ite_eq_right hs.not_ge]),
    intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_of_le ht.le]
  exact setIntegral_congr_fun measurableSet_Ioc
    (fun _ hs => by rw [divergence,ite_eq_left hs.2])

lemma mean :
    HasMean (fun ω => ∫ s in Ioi (0:ℝ), divergence P Z ω s) 0 :=
  (transport P Z).congr (fun ω => (integrated P Z ω).symm) rfl


def jet (s : ℝ) : Endo :=
  if s ≤ P.T (sky ω) then fderiv ℝ (flow P Z s) (sky ω) else 0

lemma derivative {s : ℝ} (h : s ≠ P.T (sky ω)) :
    HasFDerivAt (clipped P Z s) (jet P Z ω s) (sky ω) := by
  rcases lt_or_gt_of_ne h with hs|hs
  · rw [jet,ite_eq_left hs.le]
    refine ((regular P Z).diff s _ (Z.domain ω).lt).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [P.time.continuous.continuousAt.eventually (Ioi_mem_nhds hs)] with y hy
    rw [clipped,ite_eq_left (le_of_lt hy)]
  · rw [jet,ite_eq_right hs.not_ge]
    refine (hasFDerivAt_const (0:V3) _).congr_of_eventuallyEq ?_
    filter_upwards [P.time.continuous.continuousAt.eventually (Iio_mem_nhds hs)] with y hy
    rw [clipped,ite_eq_right (not_le.mpr hy)]

lemma divergence_eq (s : ℝ) : divergence P Z ω s =
    jet P Z ω s (axes ω 0) ⬝ᵥ axes ω 0 + jet P Z ω s (axes ω 1) ⬝ᵥ axes ω 1 := by
  rw [divergence,jet]
  split
  · rfl
  · simp


lemma clipped_eq {s : ℝ} (hs : 0 ≤ s) :
    clipped P Z s (sky ω) =
      tangentMap (sky ω) (Layers.step P s (sky ω) (Z.field s (sky ω))) := by
  have ht : tangentMap (sky ω) (Z.field s (sky ω)) = Z.field s (sky ω) := by
    have hh := Z.htan (sky ω) (nVec_dot_self _ _)
    simp [tangentMap_apply,tproj,Test.field,hh]
  rw [clipped,Layers.step]
  split
  · rename_i he
    rw [max_eq_right (sub_nonneg.mpr he),flow,max_eq_left hs,
      _root_.smul_apply,map_smul,tangentPart,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,ht]
  · rename_i he
    rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge he)),zero_smul]
    simp

end Patch

end RN


end

end NullPenrose.ShearedFit
