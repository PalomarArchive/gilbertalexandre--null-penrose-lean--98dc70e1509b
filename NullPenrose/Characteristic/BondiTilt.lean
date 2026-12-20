module

public import NullPenrose.Characteristic.BondiElectric
public import NullPenrose.Uniformization.BondiMixedTransport

/-!
# Null rotations of the Maxwell stress

The screen duality equations are imposed once in the original luminosity
gauge. The two fluxes mix with the radiation under a change of cut. The
identities below show that the stress subtracted before this change equals
the stress computed from the rotated fields.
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

structure Dual (B : End3) (x v w : V3) : Prop where
  current_electric : crossProduct v x = B w
  current_magnetic : crossProduct w x = -(B v)

variable {x v w t : V3} {B : End3}

lemma Dual.split (h : Dual B x v w) (hp : Matter.Positive B x)
    (hx : x ∈ S2) (ht : t ⬝ᵥ x = 0) (hv : v ⬝ᵥ x = 0) (hw : w ⬝ᵥ x = 0) :
    (B t ⬝ᵥ w) • w + (B t ⬝ᵥ v) • v = Matter.charge B v • t := by
  obtain ⟨a,b,rfl⟩ := exists_nVec_eq hx
  have F := frameS a b
  have h₁ : B v = -crossProduct w (nVec a b) := by rw [h.current_magnetic,neg_neg]
  rw [hp.symm t w,hp.symm t v,Matter.charge,← h.current_electric,h₁,
    neg_dotProduct,neg_dotProduct,← cross_anticomm (nVec _ _) v,← cross_anticomm (nVec _ _) w]
  have he (p q : V3) (hq : q ⬝ᵥ nVec a b = 0) :
      crossProduct (nVec a b) p ⬝ᵥ q =
        -(p ⬝ᵥ eφ a b) * (q ⬝ᵥ eθ a b) + (p ⬝ᵥ eθ a b) * (q ⬝ᵥ eφ a b) := by
    rw [F.dot_eq,turn_left F,turn_right F,hq,mul_zero,add_zero]
  simp only [neg_dotProduct,neg_neg,he _ t ht,he _ v hv]
  apply (F.decomp _).trans
  symm
  apply (F.decomp _).trans
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,ht,hv,hw,mul_zero,add_zero,zero_smul]
  congr 2 <;> ring

lemma Dual.norm (h : Dual B x v w) (hp : Matter.Positive B x)
    (hx : x ∈ S2) (ht : t ⬝ᵥ x = 0) (hv : v ⬝ᵥ x = 0) (hw : w ⬝ᵥ x = 0) :
    (B t ⬝ᵥ w)^2 + (B t ⬝ᵥ v)^2 = Matter.charge B v * Matter.charge B t := by
  have he := congrArg (fun z => B t ⬝ᵥ z) (h.split hp hx ht hv hw)
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul] at he
  simpa only [Matter.charge,pow_two] using he

def momentum (p b : ℝ) (v w : V3) := (2:ℝ) • (p • w - b • v)

def electric (B : End3) (t w : V3) (r p : ℝ) := p + (B t ⬝ᵥ w)/r
def magnetic (B : End3) (t v : V3) (r b : ℝ) := b - (B t ⬝ᵥ v)/r

def focus (B : End3) (r : ℝ) (v : V3) := Matter.charge B v / r^2

variable {r φ p b e j : ℝ} {J : V3} (h : Dual B x v w) (hp : Matter.Positive B x)
  (hx : x ∈ S2) (ht : t ⬝ᵥ x = 0) (hv : v ⬝ᵥ x = 0) (hw : w ⬝ᵥ x = 0)
  (hr : 0 < r)

lemma focus_scale (B : End3) (r φ : ℝ) (v : V3) :
    focus B r (φ⁻¹ • v) = focus B r v / φ^2 := by
  rw [focus,focus,Matter.charge,Matter.charge,map_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,← inv_pow]
  ring

include h hp hx ht hv hw hr

lemma Dual.incoming :
    Matter.incoming B r (j - focus B r v) (e - (p^2+b^2)) (J - momentum p b v w) t =
      Matter.incoming B r j e J t -
        (electric B t w r p ^ 2 + magnetic B t v r b ^ 2) := by
  simp only [Matter.incoming,focus,momentum,electric,magnetic,dotProduct_sub,dotProduct_smul,
    smul_eq_mul]
  field_simp
  linear_combination h.norm hp hx ht hv hw

lemma Dual.mixed :
    Matter.mixed r (j - focus B r v) φ (J - momentum p b v w) t =
      Matter.mixed r j φ J t -
        momentum (electric B t w r p) (magnetic B t v r b) (φ⁻¹ • v) (φ⁻¹ • w) := by
  have he : (2 * focus B r v * r) • t =
      (2/r) • ((B t ⬝ᵥ w) • w + (B t ⬝ᵥ v) • v) := by
    rw [h.split hp hx ht hv hw,smul_smul,focus]
    congr 1
    field_simp
  rw [Matter.mixed,Matter.mixed,show 2*(j-focus B r v)*r = 2*j*r-2*focus B r v*r by ring,
    sub_smul,he]
  unfold momentum electric magnetic
  module

lemma Dual.transform (hj : J ⬝ᵥ x = 0) (hφ : 0 < φ)
    (he : Matter.Cone B r (j - focus B r v) (e - (p^2+b^2)) (J - momentum p b v w)) :
    let p' := electric B t w r p
    let b' := magnetic B t v r b
    let J' := Matter.mixed r j φ J t - momentum p' b' (φ⁻¹ • v) (φ⁻¹ • w)
    Matter.Cone B r (j/φ^2 - focus B r (φ⁻¹ • v))
      (Matter.incoming B r j e J t - (p'^2 + b'^2)) J' ∧ J' ⬝ᵥ x = 0 := by
  have hh : (J - momentum p b v w) ⬝ᵥ x = 0 := by
    simp only [momentum,sub_dotProduct,smul_dotProduct,hj,hv,hw,smul_zero,sub_zero]
  have hm := he.transform hp hh ht hr hφ
  rw [sub_div,← focus_scale,h.incoming hp hx ht hv hw hr,h.mixed hp hx ht hv hw hr] at hm
  exact hm

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
