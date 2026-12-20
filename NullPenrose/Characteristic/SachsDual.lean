module

public import NullPenrose.Characteristic.SachsMaxwell

/-!
# Pullback of the Hodge equations

In a positively oriented unit-area dyad the two angular components of the
electric field are the co-metric rotation of the corresponding magnetic
components. This reduction does not require a choice of dyad over a patch.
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

open SachsGraph

variable {M : Sachs.Metric} {W U : EM.TwoForm} {r : ℝ} {x : Sph} {u v : V3}

lemma component (W : EM.TwoForm) (r : ℝ) (x : Sph) {v : V3} (hv : v ⬝ᵥ pt x = 0) :
    W.F (Sachs.point r x) ell (horizontal (r⁻¹ • v)) =
      (W.radiation (r,pt x) ⬝ᵥ v)/r := by
  have he : W.radiation (r,pt x) ⬝ᵥ v =
      W.F (Sachs.point r x) ell (horizontal v) :=
    W.radiation_dot (z := (r,pt x)) hv
  rw [horizontal_smul,map_smul,smul_eq_mul,he,div_eq_inv_mul]

lemma flux_axis (W : EM.TwoForm) (r : ℝ) (ho : crossProduct u v = pt x) :
    W.F (Sachs.point r x) (horizontal (r⁻¹ • u)) (horizontal (r⁻¹ • v)) =
      density W (r,pt x) := by
  rw [horizontal_smul,horizontal_smul,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
  change r⁻¹ * (r⁻¹ * W.F (atH (r,pt x)) (horizontal u) (horizontal v)) = _
  rw [W.angular,ho,density,EM.TwoForm.density]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

local notation "T" => dyadFrame M r x u v
local notation "y" => Sachs.point r x
local notation "z" => (r,pt x)

variable {g B : End3} (hr : 0 < r) (F : Dyad x g u v)
  (ho : crossProduct u v = pt x) (hd : W.Complement U (dyadFrame M r x u v) (Sachs.point r x) (-1))

include F hd hr in
lemma angular_duality :
    U.radiation z ⬝ᵥ u = -(W.radiation z ⬝ᵥ v) ∧
    U.radiation z ⬝ᵥ v = W.radiation z ⬝ᵥ u := by
  have hm := hd.lu
  have hn := hd.lv
  dsimp only [dyadFrame] at hm hn
  rw [component U r x F.hu,component W r x F.hv] at hm
  rw [component U r x F.hv,component W r x F.hu] at hn
  field_simp at hm hn
  exact ⟨hm,hn⟩

include F hd ho hr in
lemma hodge_screen (hB : Riemannian x B) (hg : g = Rest.Affine.angular (pt x) B) :
    Dual (reciprocal B) (pt x) (U.radiation z) (W.radiation z) := by
  have ht (A : EM.TwoForm) : A.radiation z ⬝ᵥ pt x = 0 :=
    tproj_tangent (pt_dot_self x) _
  have he (b : V3) :
      crossProduct b (pt x) = (b ⬝ᵥ v) • u - (b ⬝ᵥ u) • v := by
    rw [← ho,cross_cross_eq_smul_sub_smul',dotProduct_comm u b]
  obtain ⟨hu,hv⟩ := angular_duality hr F hd
  constructor
  · rw [he,F.raised hB hg (ht _),hu,hv,neg_smul,sub_neg_eq_add]
  · rw [he,F.raised hB hg (ht _),hu,hv]
    module

include F in
lemma norm_dyad (hB : Riemannian x B) (hg : g = Rest.Affine.angular (pt x) B)
    (J : V3) (ht : J ⬝ᵥ pt x = 0) :
    Matter.charge (reciprocal B) J = (J ⬝ᵥ u)^2 + (J ⬝ᵥ v)^2 := by
  rw [Matter.charge,F.raised hB hg ht,add_dotProduct,smul_dotProduct,smul_dotProduct,
    dotProduct_comm u J,dotProduct_comm v J,smul_eq_mul,smul_eq_mul,pow_two,pow_two]

include ho hd in
lemma coulomb : W.F (y) (T).l (T).n = density U z := by
  have he := hd.uv
  rw [neg_neg,one_mul] at he
  exact he.symm.trans (flux_axis U r ho)

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
