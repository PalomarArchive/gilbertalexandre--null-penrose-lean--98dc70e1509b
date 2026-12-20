module

public import NullPenrose.Characteristic.ShearedSeam

/-!
# Solving the cross-focusing constraint on the inner branch

The physical data prescribe only the expansion on the initial cut. The
pressure on subsequent levels is recovered by integration. A continuous
extension of the inner matter density keeps the inner trace distinct
from the zero-density appended end.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.ShearedComplete NullPenrose.Characteristic.RotRay

open Screen

namespace FittedMomentumCone

variable (K : FittedMomentumCone)

def torsion (z : Base) : V3 := K.fields.W z.1 z.2

def clamp (t : ℝ) (x : V3) : ℝ := min (max t 0) (K.T x)

def innerMatter (s θ φ : ℝ) : ℝ :=
  K.fields.e (K.clamp s (nVec θ φ)) (nVec θ φ)

lemma clamp_mem (s θ φ : ℝ) : K.clamp s (nVec θ φ) ∈ Icc 0 (K.T (nVec θ φ)) :=
  ⟨le_min (le_max_right _ _) (K.hpos _ _).le, min_le_right _ _⟩

lemma innerMatter_eq (θ φ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (K.T (nVec θ φ))) :
    K.innerMatter s θ φ = K.fields.e s (nVec θ φ) := by
  rw [innerMatter, clamp, max_eq_left hs.1, min_eq_left hs.2]

def cross (ν s θ φ : ℝ) : ℝ :=
  K.rad s θ φ ^ 2 * (-K.gauss s θ φ + K.divergence K.torsion s θ φ +
    K.square K.torsion s θ φ + K.innerMatter s θ φ - 3 * ν)

def scaledPressure (ν s θ φ : ℝ) : ℝ :=
  K.rad 0 θ φ ^ 2 * K.p (nVec θ φ) + ∫ t in (0:ℝ)..s, K.cross ν t θ φ

def levelP (ν s θ φ : ℝ) : ℝ := K.scaledPressure ν s θ φ / K.rad s θ φ ^ 2

lemma rad_pos (s θ φ : ℝ) : 0 < K.rad s θ φ := K.r_pos _

lemma levelP_zero (ν θ φ : ℝ) : K.levelP ν 0 θ φ = K.p (nVec θ φ) := by
  rw [levelP, scaledPressure, intervalIntegral.integral_same, add_zero,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (K.rad_pos _ _ _).ne')]

lemma scaled (ν θ φ : ℝ) :
    (fun s => K.rad s θ φ ^ 2 * K.levelP ν s θ φ) = fun s => K.scaledPressure ν s θ φ := by
  funext s
  rw [levelP, mul_div_cancel₀ _ (pow_ne_zero _ (K.rad_pos _ _ _).ne')]

variable {K} (h : Smooth K.T K.u K.D K.fields)
include h

lemma innerMatter_cont : C3 K.innerMatter := by
  have ht : Continuous fun p : ℝ × ℝ × ℝ => K.T (nVec p.2.1 p.2.2) :=
    K.hT.continuous.comp (continuous_nVec.comp continuous_snd)
  have hc : Continuous fun p : ℝ × ℝ × ℝ =>
      (K.clamp p.1 (nVec p.2.1 p.2.2), p.2) :=
    (((continuous_fst.max continuous_const).min ht).prodMk continuous_snd)
  exact h.matter.comp_continuous hc (fun p => K.clamp_mem _ _ _)

lemma cross_cont (ν : ℝ) : C3 (K.cross ν) :=
  (h.rad_cont.pow 2).mul
    ((((h.gauss_cont.neg.add h.divergence_cont).add h.square_cont).add
      (innerMatter_cont h)).sub continuous_const)

lemma scaledPressure_cont (ν : ℝ) : C3 (K.scaledPressure ν) := by
  have h₀ : Continuous fun q : ℝ × ℝ × ℝ => K.rad 0 q.2.1 q.2.2 :=
    Continuous.comp (g := fun q : ℝ × ℝ × ℝ => K.rad q.1 q.2.1 q.2.2)
      (f := fun q : ℝ × ℝ × ℝ => ((0 : ℝ), q.2)) h.rad_cont
        (continuous_const.prodMk continuous_snd)
  have hi : Continuous fun q : ℝ × ℝ × ℝ => K.rad 0 q.2.1 q.2.2 ^ 2 * K.p (nVec q.2.1 q.2.2) :=
    (h₀.pow 2).mul (K.hpc.comp continuous_snd)
  have hf : Continuous fun p : (ℝ × ℝ × ℝ) × ℝ => K.cross ν p.2 p.1.2.1 p.1.2.2 :=
    Continuous.comp (g := fun q : ℝ × ℝ × ℝ => K.cross ν q.1 q.2.1 q.2.2)
      (f := fun p : (ℝ × ℝ × ℝ) × ℝ => (p.2, p.1.2)) (cross_cont h ν)
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  exact hi.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (q : ℝ × ℝ × ℝ) t => K.cross ν t q.2.1 q.2.2) hf continuous_fst)

lemma levelP_cont (ν : ℝ) : C3 (K.levelP ν) :=
  (scaledPressure_cont h ν).div (h.rad_cont.pow 2) fun _ => pow_ne_zero _ (K.rad_pos _ _ _).ne'

theorem cross_focusing (ν θ φ s : ℝ) :
    HasDerivAt (fun s => K.rad s θ φ ^ 2 * K.levelP ν s θ φ) (K.cross ν s θ φ) s := by
  rw [K.scaled]
  have hc : Continuous fun t => K.cross ν t θ φ :=
    Continuous.comp (g := fun q : ℝ × ℝ × ℝ => K.cross ν q.1 q.2.1 q.2.2)
      (f := fun t : ℝ => (t, θ, φ)) (cross_cont h ν) (continuous_id.prodMk continuous_const)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

end FittedMomentumCone

end

end NullPenrose.Characteristic.Momentum
