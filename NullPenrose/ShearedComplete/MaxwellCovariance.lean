module

public import NullPenrose.ShearedComplete.MaxwellProjection

/-!
# The remaining-matter DEC in every affine rest frame
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix hiding gram
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN

namespace Maxwell

open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)

namespace Gauge

open Observer

open NullPenrose.ShearedFit.Tilt (gram gram_project)

open NullPenrose.ShearedFit.RN.Maxwell.Field

variable (S : Physical)
variable (D : Field)

variable (O : Observer) (η : Angle) {s : ℝ}

lemma electric_eq (hs : s ∈ Icc 0 ((O.physical S).X η).T) :
    let ω := O.source η
    let t := s / O.factor η
    let z := (t,n ω)
    (field O S D).p (s,n η) = D.p z -
      t * gram (E (S.X ω) t) (project (axes ω) (D.t z)) (O.shift ω) := by
  have ht := O.segment S.toPolar η hs
  dsimp only [field,carried,Observer.shift]
  rw [O.back_eq,← electric_pairing S D _ ht]
  dsimp only
  ring

lemma magnetic_eq (hs : s ∈ Icc 0 ((O.physical S).X η).T) :
    let ω := O.source η
    let t := s / O.factor η
    let z := (t,n ω)
    (field O S D).b (s,n η) = D.b z +
      t * gram (E (S.X ω) t) (project (axes ω) (D.star S z)) (O.shift ω) := by
  have ht := O.segment S.toPolar η hs
  have he := magnetic_pairing S D (O.source η) ht (O.btan (n_unit _))
  dsimp only [field,carried,Observer.shift]
  rw [O.back_eq,neg_eq_iff_eq_neg.mpr he |>.symm]
  dsimp only
  ring

theorem matter (h : D.Equations S) (hs : s ∈ Icc 0 ((O.physical S).X η).T) :
    (field O S D).matterDEC (O.physical S) η s := by
  let ω := O.source η
  let t := s / O.factor η
  have ht := O.segment S.toPolar η hs
  have hp := condition_limit S D ω h ht
  have hd := (det_E_pos (S.X ω) ht.1).ne'
  have he := condition_tilt (E (S.X ω) t) _ _ _ (O.shift ω) t _ _ _ _
    hd (D.project_star S ω ht) hp
  have hf := condition_rotate _ _ _ _ _ _ _ _ (O.pos η) (O.angle η) he
  apply (condition_iff (O.physical S) (field O S D) η hs).mpr
  rw [electric_eq S D O η hs,magnetic_eq S D O η hs,star_push O S D η hs]
  have hE : E ((O.physical S).X η) s =
      O.factor η • Turn.matrix (O.angle η) (E (S.X ω) t) :=
    Tilt.matrix (O.pos η) _ _ _
  have ht' : (field O S D).t = O.push D.t := rfl
  rw [ht',push_n,push_n,O.project_eq,O.project_eq,hE]
  have hJ := O.J_eq S η hs
  have hc := O.e_eq S η hs
  have hc' : (O.physical S).e s (n η) = O.e S (s,n η) := rfl
  erw [hJ]
  rw [hc',hc]
  exact hf

theorem transformed (h : D.Equations S) :
    (field O S D).Equations (O.physical S) :=
  ⟨closed_electric O S D h,closed_magnetic O S D h,fun p _ => matter S D O p h⟩

end Gauge

end Maxwell

end RN


end

end NullPenrose.ShearedFit
