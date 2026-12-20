module

public import NullPenrose.Characteristic.MobiusMeasure

/-!
# Linear Lorentz action on the four-momentum

We use the future time component first. Spatial orthogonality
includes reflected labels.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Affine

namespace Mobius

abbrev Four := ℝ × V3

def cone (x : V3) : Four := (1,x)

def normSq (p : Four) := p.1 ^ 2 - p.2 ⬝ᵥ p.2

namespace Lorentz

variable (L : Lorentz)

def time (p : Four) := cosh L.t * p.1 + sinh L.t * (L.v ⬝ᵥ p.2)

def space (p : Four) :=
  L.O (p.2 + ((cosh L.t - 1) * (L.v ⬝ᵥ p.2) + sinh L.t * p.1) • L.v)

def map : Four →L[ℝ] Four :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => (L.time p,L.space p)
    map_add' := by
      intro p q
      apply Prod.ext
      · simp only [time,Prod.fst_add,Prod.snd_add,dotProduct_add]
        ring
      · simp only [space,Prod.fst_add,Prod.snd_add,dotProduct_add]
        rw [← map_add]
        congr 1
        module
    map_smul' := by
      intro r p
      apply Prod.ext
      · simp only [time,Prod.smul_fst,Prod.smul_snd,dotProduct_smul,smul_eq_mul,RingHom.id_apply]
        ring
      · simp only [space,Prod.smul_fst,Prod.smul_snd,dotProduct_smul,smul_eq_mul,RingHom.id_apply]
        rw [← map_smul]
        congr 1
        module
  }

lemma apply (p : Four) : L.map p = (L.time p,L.space p) := rfl

lemma cone_eq {x : V3} (hx : x ∈ S2) :
    L.map (cone x) = Boost.fac L.v L.t x • cone (L.O (Boost.act L.v L.t x)) := by
  apply Prod.ext
  · change L.time (cone x) = Boost.fac L.v L.t x * 1
    simp [time,cone,Boost.fac_eq L.unit L.t hx,Boost.raw]
  · change L.space (cone x) = Boost.fac L.v L.t x • L.O (Boost.act L.v L.t x)
    rw [← map_smul,Boost.fac_act]
    simp [space,cone,Boost.num]

theorem invariant (p : Four) : normSq (L.map p) = normSq p := by
  simp only [normSq,L.apply,time,space,L.ortho,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,L.unit,dotProduct_comm p.2 L.v]
  linear_combination (p.1 ^ 2 - (L.v ⬝ᵥ p.2)^2) * cosh_sq_sub_sinh_sq L.t

end Lorentz

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
