module

public import NullPenrose.ShearedComplete.CutSequence

/-!
# # Pointwise lower bounds for charged comparison slots

We keep the physical electric mismatch and the two real components
of the Maxwell square. The optical slot controls the coupling to the
complex field π₀.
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

open Maxwell

variable (N : Beam) {s : ℝ} {Jm : Plane} {e p b q : ℝ}

def mismatch (s : ℝ) :=
  N.π₀ s * N.ε s + (N.F s : ℂ) * (N.ε s - (N.C s : ℂ))

def radialMismatch (s p q : ℝ) := p - Maxwell.pair (N.ε s) (N.Uvec s) - q

lemma excess_bounds (hs : 0 < s)
    (h : Maxwell.Dominant (N.M s) (N.t s) Jm (N.j s) e p b)
    (hc : N.C s * N.G s = N.d * q)
    (hq : N.q s ^ 2 = q ^ 2 + N.F s * N.C s ^ 2) :
    N.ρ s * (N.radialMismatch s p q)^2 ≤ N.excess Jm e p q s (N.π₀ s) ∧
      N.ρ s * (Complex.normSq (N.mismatch s) / N.F s) ≤ N.excess Jm e p q s (N.π₀ s) := by
  have hd : 0 < (N.M s).det := (N.M_det s).symm ▸ N.ρ_pos hs.le
  have hp := N.F_pos hs
  have he := Maxwell.completed (N.M s) N.H hd.ne' (N.t s) Jm (N.IX s) N.d (N.F s)
    (N.G s) (N.l s) (N.C s) q (N.q s) (N.j s) e p b (N.π₀ s) hp.ne' hc hq
  have hm : 0 ≤ matter (N.M s) (N.t s) Jm (N.Uvec s) (N.j s) e p b :=
    ((dominant_iff hd).mp h).2 _
  have hr : 0 ≤ (N.j s - Complex.normSq (N.ε s)) *
      Complex.normSq (N.F s + N.π₀ s) := mul_nonneg h.null (Complex.normSq_nonneg _)
  have hN := Complex.normSq_nonneg (N.mismatch s)

  have h₁ := mul_nonneg hd.le (sq_nonneg (N.radialMismatch s p q))
  have h₂ := mul_nonneg hd.le (sq_nonneg (b + Maxwell.cross (N.ε s) (N.Uvec s)))
  have h₃ := mul_nonneg hd.le (div_nonneg hr hp.le)
  have h₄ := mul_nonneg hd.le (div_nonneg hN hp.le)
  have h₅ : N.excess Jm e p q s (N.π₀ s) =
      matter (N.M s) (N.t s) Jm (N.Uvec s) (N.j s) e p b + (N.M s).det *
        ((N.radialMismatch s p q)^2 + (b+Maxwell.cross (N.ε s) (N.Uvec s))^2) +
        (N.M s).det * (((N.j s - Complex.normSq (N.ε s)) *
          Complex.normSq (N.F s + N.π₀ s) + Complex.normSq (N.mismatch s)) / N.F s) := he
  rw [← N.M_det s,h₅,add_div]
  constructor <;> linarith

end Beam


namespace Radiation.Cut.Family

variable {A : Radiation} {S : D3Smooth} {θ : Voltage} (F : Family A S θ)
  (n : ℕ) (ω : Angle) {s : ℝ}

lemma envelope (hs : 0 < s) (hn : s ∉ (S.X ω).cuts) :
    (F.data n).excess (F.sheet n).toComplete (F.smooth n) (F.Z n) ω s ≤ F.defect n ω s ∧
    (F.beam n ω).optical s ≤ F.defect n ω s := by
  have hd := (F.beam n ω).dir_nonneg hs
  have ho := (F.beam n ω).optical_nonneg hs
  have he := (F.data n).excess_nonneg (F.sheet n).toComplete (F.smooth n) (F.Z n) ω
    ((F.laws n).cone ω s hs hn) hs
  have hw : 0 ≤ (F.data n).square (F.sheet n).toComplete (F.smooth n) (F.Z n) ω s :=
    div_nonneg (sq_nonnegative _) ((F.beam n ω).ρ_pos hs.le).le
  change _ ≤ (_ + (F.beam n ω).dir s + (F.beam n ω).optical s + _) ∧
    _ ≤ (_ + (F.beam n ω).dir s + (F.beam n ω).optical s + _)
  constructor <;> linarith


lemma slots (hs : 0 < s) (hn : s ∉ (S.X ω).cuts) :
    let N := F.beam n ω
    let p := (F.data n).electric (s,sky ω)
    let q := (F.Z n).φ₁ s (sky ω)
    N.ρ s * (N.radialMismatch s p q)^2 ≤ F.defect n ω s ∧
    N.ρ s * (Complex.normSq (N.mismatch s) / N.F s) ≤ F.defect n ω s ∧
    N.Θ s * N.ρ s * Complex.normSq (N.π₀ s) ≤ F.defect n ω s := by
  have hv := (F.data n).voltage (F.sheet n).toComplete (F.smooth n) (F.Z n) ω hs.le
  have hd := (F.data n).dominant_beam (F.sheet n).toComplete (F.smooth n) (F.Z n) ω
    ((F.laws n).cone ω s hs hn)
  have he := (F.beam n ω).excess_bounds hs hd hv.1 hv.2
  have hb := F.envelope n ω hs hn
  exact ⟨he.1.trans hb.1,he.2.trans hb.1,((F.beam n ω).optical_lower hs).trans hb.2⟩

lemma old (hs : 0 ≤ s) (ht : s ≤ horizon n) :
    (F.data n).electric (s,sky ω) = A.electric (s,sky ω) ∧
    (F.data n).star (s,sky ω) = A.star (s,sky ω) := by
  have h := F.h.transport
  simp only [data,truncate,area_eq S ω hs,factor_one ht,one_smul,and_true]
  rw [electric_eq (positive n).le hs ht (density_ray h ω)
      (fun _ h => F.hb.density_bound ω h),
    density_eq S A ω hs,chargeDensity,mul_div_cancel_left₀ _ ((S.X ω).ρ_pos hs).ne']

end Radiation.Cut.Family

end RN


end

end NullPenrose.ShearedFit
