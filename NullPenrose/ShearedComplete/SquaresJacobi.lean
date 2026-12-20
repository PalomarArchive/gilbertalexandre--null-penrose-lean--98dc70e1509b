module

public import NullPenrose.ShearedComplete.FitUnbroken

/-!
# The Jacobi equation and the coefficient of the atom

In a frame along the impact parameter the comparison equation has
opposite signs in the two rows. Its singular part is precisely the
jump of the radial derivative of the parallel coframe.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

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


namespace D2


lemma conjugate_injective (a : ℝ) : Injective (Turn.matrix a) := by
  intro M N h
  have ha (P : M2) : Rot a * Turn.matrix a P * (Rot a)ᵀ = P := by
    rw [Turn.matrix,← Matrix.mul_assoc,← Matrix.mul_assoc,Turn.orthogonal,Matrix.one_mul,
      Matrix.mul_assoc,Turn.orthogonal,Matrix.mul_one]
  exact (ha M).symm.trans ((congrArg (fun X => Rot a * X * (Rot a)ᵀ) h).trans (ha N))

namespace Piece

variable (P : Piece) (ω : Angle) (a : ℝ)

def jacobi (Λ : ℝ → ℝ) (s : ℝ) : Prop :=
  let M := Turn.matrix a (P.M ω s)
  Turn.matrix a (P.N ω s) = Matrix.of ![(Λ s) • M 0, -(Λ s) • M 1]

lemma turned_cont {E : ℝ → M2} (h : ∀ i j, Continuous (fun s => E s i j)) (i j : Fin 2) :
    Continuous (fun s => Turn.matrix a (E s) i j) := by
  simp only [Turn.matrix,Matrix.mul_apply]
  exact continuous_finsetSum _ fun _ _ =>
    (continuous_finsetSum _ fun _ _ => continuous_const.mul (h _ _)).mul continuous_const

lemma turned_dV (s : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t => Turn.matrix a (P.V ω t) i j) (Turn.matrix a (P.N ω s) i j) s := by
  simp only [Turn.matrix,Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun _ _ => (HasDerivAt.fun_sum fun _ _ =>
    (P.dV ω s _ _).const_mul _).mul_const _

lemma jacobi_closure {Λ : ℝ → ℝ} (hΛ : ContinuousOn Λ (Ici 0)) {U D : Set ℝ}
    (hd : D ⊆ Ici 0) (hu : U ⊆ D) (hc : D ⊆ closure U)
    (he : ∀ s ∈ U, P.jacobi ω a Λ s) : ∀ s ∈ D, P.jacobi ω a Λ s := by
  let H (s : ℝ) : M2 := Matrix.of ![Λ s • (Turn.matrix a (P.M ω s)) 0,
    -(Λ s) • (Turn.matrix a (P.M ω s)) 1]
  have ht (i j : Fin 2) : ContinuousOn (fun s => H s i j) D := by
    fin_cases i
    · exact (hΛ.mono hd).mul (turned_cont a (P.Mc ω) _ _).continuousOn
    exact (hΛ.mono hd).neg.mul (turned_cont a (P.Mc ω) _ _).continuousOn
  intro s hs
  unfold jacobi
  ext i j
  exact EqOn.of_subset_closure (fun _ ht => congrArg (fun M : M2 => M i j) (he _ ht))
    (turned_cont a (P.Nc ω) i j).continuousOn (ht i j) hu hc hs

end Piece

namespace Datum

variable (S : Datum) (Z : Test uncharged) (ω : Angle)

lemma beam_velocity (t : ℝ) :
    (S.complete.beam Z ω).Dm t = Turn.matrix (Z.angle ω) ((S.piece ω t).V ω t) := by
  rw [Beam.Dm,show (S.complete.beam Z ω).X =
    (S.X ω).rotated (Z.angle ω) from rfl,D3Ray.rotated_Dm,S.X_V]

lemma jump_zero :
    (∃ B : ℝ → M2, (∀ i j, ContinuousOn (fun t => B t i j) (Ici 0)) ∧
      ∀ s, 0 < s → s ∉ (S.complete.beam Z ω).X.cuts → (S.complete.beam Z ω).Dm s = B s) ↔
      S.inside.V ω (S.T (sky ω)) = S.outside.V ω (S.T (sky ω)) := by
  constructor
  · rintro ⟨B,hB,he⟩
    apply conjugate_injective (Z.angle ω)
    ext i j
    have H (P : Piece) (U : Set ℝ) (hu : U ⊆ Ici 0)
        (hc : S.T (sky ω) ∈ closure U)
        (ho : ∀ t ∈ U, 0 < t ∧ t ≠ S.T (sky ω) ∧ S.piece ω t = P) :
        Turn.matrix (Z.angle ω) (P.V ω (S.T (sky ω))) i j = B (S.T (sky ω)) i j := by
      have hb : EqOn (fun t => Turn.matrix (Z.angle ω) (P.V ω t) i j) (fun t => B t i j) U := by
        intro t ht
        obtain ⟨hp,hn,rfl⟩ := ho t ht
        exact congrArg (fun M : M2 => M i j)
          ((S.beam_velocity Z ω t).symm.trans (he t hp hn))
      exact hb.of_subset_closure (Piece.turned_cont _ (P.Vc ω) _ _).continuousOn
        ((hB i j).mono (closure_minimal hu isClosed_Ici)) subset_closure (subset_refl _) hc
    refine (H _ (Ioo 0 (S.T (sky ω))) (fun _ ht => ht.1.le) ?_ ?_).trans
      (H _ (Ioi (S.T (sky ω))) (fun _ ht => ((S.time_pos ω).trans ht).le) ?_ ?_).symm
    · rw [closure_Ioo (S.time_pos ω).ne]
      exact ⟨(S.time_pos ω).le,le_rfl⟩
    · exact fun t ht => ⟨ht.1,ht.2.ne,S.piece_left ht.2.le⟩
    · rw [closure_Ioi]
      exact le_rfl
    exact fun t ht => ⟨(S.time_pos ω).trans ht,ne_of_gt ht,S.piece_right ht⟩
  intro he
  refine ⟨_,fun i j => (S.join_cont ω
    (F := fun P t => Turn.matrix (Z.angle ω) (P.V ω t) i j)
    (fun P => Piece.turned_cont _ (P.Vc ω) _ _) (by rw [he])).continuousOn,
    fun t _ _ => S.beam_velocity Z ω t⟩

end Datum

end D2

end RN

end

end NullPenrose.ShearedFit
