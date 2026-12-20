module

public import NullPenrose.ShearedComplete.AtomRay

/-!
# From almost-everywhere momentum to continuous non-atomic transport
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

variable (S : Sheet)

def complete : Complete where
  u := S.u
  delay := S.delay
  X := S.X
  radius _ := rfl
  W := S.W
  Jm := S.Jm
  e := S.e
  p := S.p
  columns ω s := L (S.D ω s)

lemma flux_eq (ω : Angle) (s : ℝ) : S.complete.γ ω s = S.flux ω s := by
  rw [Complete.γ,Complete.connection,show S.complete.X = S.X from rfl,S.X_M]
  rfl

lemma price_eq (ω : Angle) (s : ℝ) : S.complete.price ω s = S.price ω s := by
  rw [Complete.price,Complete.connection,show S.complete.X = S.X from rfl,S.X_M,S.X_ρ]
  rfl

lemma along (ω : Angle) : ContinuousOn (fun s => S.W (s,sky ω)) (Ici 0) :=
  S.torsion.comp (f := fun s => (s,sky ω))
    (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht,nVec_dot_self _ _⟩)

lemma columns_cont (ω : Angle) : Continuous (S.complete.columns ω) := by
  apply continuous_pi
  intro i
  have h := (sky_L S.frame_C1 i).comp ((continuous_const (y := ω)).prodMk
    (continuous_id (X := ℝ)))
  exact h

lemma flux_cont (ω : Angle) : ContinuousOn (S.complete.γ ω) (Ici 0) := by
  have h := S.complete.connection_cont ω (Subset.refl _) (S.along ω)
  exact (S.columns_cont ω).continuousOn.sub h


lemma momentum (ω : Angle) (s : ℝ) (ho : S.off (s,sky ω)) (i : Fin 2) :
    HasDerivAt (fun t => S.complete.γ ω t i)
      (((S.X ω).A s *ᵥ (S.complete.columns ω s + S.complete.connection ω s)) i -
        P ((S.X ω).M s) (S.complete.mixed ω s) i) s := by
  obtain ⟨B,hg⟩ := S.exists_piece ω ho
  have hv := Piece.derivative B ω s i
  rw [(S.pointwise hg ho).2] at hv
  have hm : S.complete.mixed ω s = B.J ω s := by
    change project (axes ω) (S.Jm (s,sky ω)) = _
    rw [hg.current.eq_of_nhds]
    rfl
  have hc : S.complete.connection ω s = P (B.M ω s) (B.v ω s) := by
    change P ((S.X ω).M s) (S.v ω s) = _
    rw [S.X_M,hg.M,hg.v]
  rw [S.X_A,S.X_M,hg.M,hm,hc,Raw.A,hg.M,hg.V,
    show S.complete.columns ω s = L (B.D ω s) from congrArg L hg.D]
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [S.near ω hg ho] with t ht
  rw [S.flux_eq,ht.1.flux]

lemma cone (ω : Angle) (s : ℝ) (ho : S.off (s,sky ω)) :
    0 ≤ S.e (s,sky ω) ∧ sq (displacement ((S.X ω).M s) (S.J ω s)) ≤
      4 * (S.X ω).j s * S.e (s,sky ω) := by
  obtain ⟨B,hg⟩ := S.exists_piece ω ho
  have h := (S.pointwise hg ho).1
  have hm : S.J ω s = B.J ω s := by
    rw [Raw.J,hg.current.eq_of_nhds]
    rfl
  rw [S.X_M,hg.M,hg.energy.eq_of_nhds,hm,show (S.X ω).j s = B.j ω s from S.j_eq ω hg ho]
  exact ⟨h.energy,h.dominant⟩

lemma w_decay (ω : Angle) : Tendsto (S.complete.w ω) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := S.decay
  apply tendsto_pi_nhds.mpr
  intro i
  refine squeeze_zero_norm' (a := fun s => 3*C/s) ?_
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [hC] with s hs
  rw [Real.norm_eq_abs,mul_div_assoc]
  exact (dot_bound (unit_basis (axes_frame ω) _)).trans
    (mul_le_mul_of_nonneg_left (hs _ (nVec_dot_self _ _)) (by norm_num))

end Sheet

end Atom

end RN


end

end NullPenrose.ShearedFit
