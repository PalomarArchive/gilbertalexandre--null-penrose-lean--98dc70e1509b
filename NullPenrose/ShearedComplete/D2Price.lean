module

public import NullPenrose.ShearedComplete.D2Tail
public import NullPenrose.ShearedComplete.D2Primitive

/-!
# Absolute convergence and sky continuity of the price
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


namespace D2


lemma axes_c (i : Fin 2) : Continuous (fun ω : Angle => axes ω i) := by
  fin_cases i
  · exact continuous_eθ
  · exact continuous_eφ

lemma sky_c : Continuous sky := continuous_nVec

namespace Piece

variable (R : Piece)

def price (ω : Angle) (s : ℝ) :=
  sq (P (R.M ω s) (R.v ω s)) / (R.M ω s).det + (R.M ω s).det * R.e (s,sky ω)

lemma price_cont {σ : Angle × ℝ → ℝ} (hs : Continuous σ)
    (hc : ∀ z, R.Constraint z.1 (σ z)) : Continuous (fun z => R.price z.1 (σ z)) := by
  have hy := hs.prodMk (sky_c.comp continuous_fst)
  have hm (i j) : Continuous (fun z => R.M z.1 (σ z) i j) :=
    ((R.frame.continuous.comp hy).clm_apply ((axes_c j).comp continuous_fst)).dotProduct
      ((axes_c i).comp continuous_fst)
  have hv (i) : Continuous (fun z => R.v z.1 (σ z) i) :=
    (R.connection.continuous.comp hy).dotProduct ((axes_c i).comp continuous_fst)
  have hρ : Continuous (fun z => (R.M z.1 (σ z)).det) := by
    simp only [Matrix.det_fin_two]
    exact ((hm _ _).mul (hm _ _)).sub ((hm _ _).mul (hm _ _))
  have hp : Continuous (fun z => sq (P (R.M z.1 (σ z)) (R.v z.1 (σ z)))) := by
    simp only [sq,P,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    fun_prop
  exact (hp.div hρ (fun z => (hc z).orientation.ne')).add (hρ.mul (R.energy.comp hy))

end Piece

namespace Datum

variable (S : Datum)

lemma price_eq (ω : Angle) (s : ℝ) :
    S.complete.price ω s = (S.piece ω s).price ω s := by
  rw [Complete.price,Complete.connection,show S.complete.X = S.X from rfl,S.X_M,S.X_ρ]
  rfl


lemma prices :
    (∀ ω, IntegrableOn (S.complete.price ω) (Ioi 0)) ∧ Continuous S.complete.cost := by
  obtain ⟨R,hr,hR,b,hb,h⟩ := S.dominated
  let T (ω : Angle) := S.T (sky ω)
  have ht : Continuous T := S.time.continuous.comp sky_c
  have hp (ω) : 0 ≤ T ω := (S.time_pos ω).le
  let F (ω : Angle) (s : ℝ) := S.inside.price ω (min (T ω) (max 0 s))
  let G (ω : Angle) (s : ℝ) := S.outside.price ω (max (T ω) s)
  have hf : Continuous F.uncurry :=
    S.inside.price_cont ((ht.comp continuous_fst).min (continuous_const.max continuous_snd))
      (fun z => S.lower z.1 _ ⟨le_min (hp z.1) (le_max_left _ _),min_le_left _ _⟩)
  have hg : Continuous G.uncurry :=
    S.outside.price_cont ((ht.comp continuous_fst).max continuous_snd)
      (fun z => S.upper z.1 _ (le_max_left _ _))
  refine continuous_jump hf hg ht hp ?_ ?_ hr.le hR hb h
  · intro ω s hs
    dsimp only [F]
    rw [S.price_eq,S.piece_left hs.2,max_eq_right hs.1.le,min_eq_right hs.2]
  intro ω s hs
  dsimp only [G]
  rw [S.price_eq,S.piece_right hs,max_eq_right (le_of_lt hs)]

theorem laws : S.complete.Laws where
  hp := S.pressure
  continuous ω := (S.flux_cont ω).continuousOn
  momentum := S.momentum
  decay := S.decay
  cone ω s hs _ := by
    rw [show S.complete.X = S.X from rfl,S.X_M]
    exact ⟨(S.active hs.le).energy,(S.active hs.le).dominant⟩
  radial := S.prices.1
  angular := integrable_skyProb S.prices.2.continuousOn

end Datum

end D2

end RN


end

end NullPenrose.ShearedFit
