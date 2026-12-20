module

public import NullPenrose.ShearedComplete.D3SmoothParameters
public import NullPenrose.Uniformization.BondiRNGeodesic

/-!
# Smooth subcritical rays in outgoing coordinates

Using squared impact keeps all angular derivatives finite at critical
directions of the cut. The integral parameter varies on a compact
interval, including at zero retarded delay.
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


namespace Exterior

variable {θ : Voltage} {a r y : ℝ} {f : ℝ → ℝ → ℝ} (h : Sub θ a y) (hr : a ≤ r)

include h hr

lemma lens_regular
    (hf : ∀ z ∈ Icc (0:ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) f.uncurry (y/a^2,z)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => lens f a p.1 p.2) (y,r) := by
  apply ContDiffAt.div _ contDiffAt_const h.ha.ne'
  refine primitive_smooth_all (f := fun p : ℝ × ℝ => f (p.1/a^2)) contDiffAt_const
    (contDiffAt_const.div contDiffAt_snd (h.ha.trans_le hr).ne') ?_
  have hm := compact h hr
  rw [uIcc_of_le hm.1]
  intro z hz
  exact (hf z ⟨hz.1,hz.2.trans hm.2⟩).comp ((y,r),z)
    ((contDiffAt_fst.fst.div_const _).prodMk contDiffAt_snd)

lemma arc_regular :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => arc θ a p.1 p.2) (y,r) :=
  lens_regular h hr (fun _ hz =>
    contDiffAt_const.div (speed_smooth h.ratio_lt hz) (speed_pos h.ratio_lt hz).ne')

lemma retard_regular :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => retard θ a p.1 p.2) (y,r) := by
  refine contDiffAt_fst.mul (lens_regular h hr ?_)
  intro z hz
  have hp := speed_pos h.ratio_lt hz
  have hs := speed_smooth (n := ⊤) h.ratio_lt hz
  exact contDiffAt_const.div (hs.mul (contDiffAt_const.add hs))
    (mul_ne_zero hp.ne' (add_pos one_pos hp).ne')

lemma Cangle_regular :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Cangle θ a p.1 p.2) (y,r) :=
  cosine_analytic.contDiff.contDiffAt.comp _
    (contDiffAt_fst.mul ((arc_regular h hr).pow 2))

lemma Sangle_regular :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Sangle θ a p.1 p.2) (y,r) :=
  (arc_regular h hr).mul
    (sine_analytic.contDiff.contDiffAt.comp _ (contDiffAt_fst.mul ((arc_regular h hr).pow 2)))


omit h hr

variable {Z : Test θ} {x : V3} {ψ : V3 → ℝ} {s : ℝ}

lemma graph_regular (hp : ContDiff ℝ (⊤ : ℕ∞) ψ) (hb : ContDiff ℝ (⊤ : ℕ∞) Z.b)
    (hx : x ⬝ᵥ x = 1) (hr : Z.a ≤ r) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (graph Z ψ)) (r,x) := by
  have hy : ContDiff ℝ (⊤ : ℕ∞) Z.y := contDiff_dot hb hb
  have hz : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × V3 => (Z.y z.2,z.1)) (r,x) :=
    (hy.contDiffAt.comp _ contDiffAt_snd).prodMk contDiffAt_fst
  have h := sub_sky Z hx
  exact ((hp.contDiffAt.comp _ contDiffAt_snd).sub
    ((retard_regular h hr).comp (r,x) hz)).prodMk
      (contDiffAt_fst.prodMk ((((Cangle_regular h hr).comp (r,x) hz).smul contDiffAt_snd).sub
        (((Sangle_regular h hr).comp (r,x) hz).smul (hb.contDiffAt.comp _ contDiffAt_snd))))

lemma radial_regular (hb : ContDiff ℝ (⊤ : ℕ∞) Z.b)
    (hx : x ⬝ᵥ x = 1) (hs : 0 ≤ s) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry Z.radius) (s,x) := by
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × V3 => ((z.2,Z.b z.2),z.1)) (s,x) :=
    (contDiffAt_snd.prodMk (hb.contDiffAt.comp _ contDiffAt_snd)).prodMk contDiffAt_fst
  exact (Compact.radius_smooth (p := (x,Z.b x)) (sub_sky Z hx) hs).comp (s,x) hf

lemma sheet_regular (hp : ContDiff ℝ (⊤ : ℕ∞) ψ) (hb : ContDiff ℝ (⊤ : ℕ∞) Z.b)
    (hx : x ⬝ᵥ x = 1) (hs : 0 ≤ s) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (sheet Z ψ)) (s,x) := by
  have hd := (graph_regular hp hb hx ((sub_sky Z hx).ge hs)).comp (s,x)
    ((radial_regular hb hx hs).prodMk contDiffAt_snd)
  exact hd

end Exterior

end RN


end

end NullPenrose.ShearedFit
