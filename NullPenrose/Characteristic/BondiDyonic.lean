module

public import NullPenrose.Characteristic.BondiRotation

/-!
# Alignment of the total charge before choosing an observer

One constant orthogonal rotation puts the entire charge into the companion
form. The original residual cone is preserved component by component.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Bondi

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky
open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.ShearedFit NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.Characteristic.RotRay NullPenrose.NonzeroImpactAndBalance
open Tensor Horizon Horizon.Gaussian RN
open Collar (atH ell horizontal Tan)
open NullPenrose.ShearedSkyTransport (divZS)

namespace Rest.Affine.Transport

open Luminosity

namespace Light

variable {c d : ℝ} {B : End3} {x v w : V3}

lemma Dual.rotate (h : Dual B x v w) (c d : ℝ) :
    Dual B x (c • v + d • w) (c • w + (-d) • v) := by
  constructor <;>
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      h.current_electric,h.current_magnetic] <;> module

lemma Dual.focus_rotate (h : Dual B x v w) (hc : c^2 + d^2 = 1) (r : ℝ) :
    focus B r (c • v + d • w) = focus B r v := by
  have hm : B v = -crossProduct w x := by rw [h.current_magnetic,neg_neg]
  have hv : B v ⬝ᵥ w = 0 := by
    rw [hm,neg_dotProduct,← cross_anticomm x w,neg_dotProduct,neg_neg,dotProduct_comm,dot_cross_self]
  have hw : B w ⬝ᵥ v = 0 := by
    rw [← h.current_electric,← cross_anticomm x v,neg_dotProduct,dotProduct_comm,dot_cross_self,neg_zero]
  have he : B w ⬝ᵥ w = B v ⬝ᵥ v := by
    rw [hm,← h.current_electric,dotProduct_comm,neg_dotProduct,dotProduct_comm _ v,
      ← triple,← triple,triple_swap12]
  simp only [focus,Matter.charge,map_add,map_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,hv,hw,he]
  congr 1
  linear_combination (B v ⬝ᵥ v) * hc

lemma momentum_rotate (hc : c^2 + d^2 = 1) (p b : ℝ) (v w : V3) :
    momentum (c*p+d*b) (c*b+(-d)*p) (c • v + d • w) (c • w + (-d) • v) =
      momentum p b v w := by
  ext i
  simp only [momentum,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  linear_combination 2*(p*w i - b*v i)*hc

lemma energy_rotate (hc : c^2 + d^2 = 1) (p b : ℝ) :
    (c*p+d*b)^2 + (c*b+(-d)*p)^2 = p^2+b^2 := by
  linear_combination (p^2+b^2)*hc

variable {W U : EM.TwoForm} {a : ℝ} {S : Expansion} {T : Radiation}

theorem Source.rotate (h : Source S T W U a) (hc : c^2+d^2 = 1) :
    Source S T (combine c (-d) W U) (combine c d U W) a where
  field r hr x := closed_combine _ _ _ _ (h.field r hr x) (h.companion r hr x)
  companion r hr x := closed_combine _ _ _ _ (h.companion r hr x) (h.field r hr x)
  paired r hr x := by
    dsimp only
    rw [radiation_combine,radiation_combine]
    exact (h.paired r hr x).rotate c d
  remaining r hr x := by
    dsimp only
    rw [radiation_combine,radiation_combine,density_combine,density_combine,
      momentum_rotate hc,energy_rotate hc,(h.paired r hr x).focus_rotate hc]
    exact h.remaining r hr x
  radiative := scaled_combine _ _ _ _ h.radiative h.dual_radiative
  dual_radiative := scaled_combine _ _ _ _ h.dual_radiative h.radiative

def total (C : Cut) (W U : EM.TwoForm) := √(charge C U ^ 2 + charge C W ^ 2)

lemma normalize (p b : ℝ) :
    ∃ c d, c^2+d^2 = (1:ℝ) ∧ c*p+d*b = √(p^2 + b^2) ∧ c*b+(-d)*p = 0 := by
  let q := √(p^2+b^2)
  have hq : q^2 = p^2+b^2 := Real.sq_sqrt (by positivity)
  by_cases h : q = 0
  · have hp : p = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith
    exact ⟨1,0,by norm_num,by simp [hp,hb],by simp [hb]⟩
  refine ⟨p/q,b/q,?_,?_,?_⟩
  · field_simp
    exact hq.symm
  · change _ = q
    field_simp
    nlinarith
  · ring

theorem Source.aligned (C : Cut) (h : Source S T W U a) :
    ∃ W' U', Source S T W' U' a ∧ charge C U' = total C W U ∧ charge C W' = 0 := by
  obtain ⟨m,n,hm,he,hb⟩ := normalize (charge C U) (charge C W)
  exact ⟨_,_,h.rotate hm,(charge_combine m n U W C).trans he,
    (charge_combine m (-n) W U C).trans hb⟩

theorem Source.all_observers {X : Luminosity.Fields} {p : Ex} (C : Cut)
    (Y : Smooth.Orders X) (h : X.Solves p a)
    (d : SkyFamily.Differentiated X) (ha : ∀ x : Sph, a < C.radius (pt x))
    (hs : Source (Y.expansion h) (Radiation.fromFields X) W U a) :
    ∃ F : Observer → RN.Radiation,
      ∀ O, Verified (data C O Y h d ha).toComplete (F O) (total C W U) := by
  obtain ⟨W',U',hv,he,_⟩ := hs.aligned C
  refine ⟨fun O => radiation O (SkyFamily.affine C O Y h d) W' U',fun O => ?_⟩
  rw [← he]
  exact hv.verified C O Y h d ha

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
