module

public import NullPenrose.Uniformization.SachsSegmentPressure

/-!
# Transport of the expansion-gauge connection

The scaled generator is the constant luminosity radius times the original
outgoing generator. The two first-order terms in the normal connection
therefore agree under the differential of the prescribed sky.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Cylinder.Foliation

variable {D : Cylinder} {a r : ℝ} {X : Fields} {p : Ex} {L : D.Foliation a}
    (H : L.Represents X) (h : X.Solves p a)

namespace Represents

variable (hr : a < r) {F : V3 → V3} {ρ : Sph → ℝ} {d : ℝ}
    (U : X.AlignedCut p d r ρ F) (G : SkyInverse F)
local notation "S" => H.sky h hr U G

variable {y u : V3}

lemma scaled_rate (hy : y ∈ S2) (hu : u ⬝ᵥ y = 0) :
    fderiv ℝ (S).scaled y u =
      r * fderiv ℝ (L.speed r) (G.val y) (fderiv ℝ G.val y u) := by
  have hd : DifferentiableAt ℝ (S).scaled y :=
    ((S).R_C5.mul (S).lapse_C5).differentiable (by norm_num) y
  have hs := (L.lapse r hr).differentiable one_ne_zero (G.val y)
  have hg := G.smooth.differentiable (by norm_num) y
  have he := tangent_congr (A := (S).scaled) (B := fun z => r * ((L.speed r) ∘ G.val) z)
    hy hu (fun _ hz => H.scaled h hr U G hz) hd ((hs.comp _ hg).const_mul r)
  rw [he,fderiv_const_mul (hs.comp _ hg),fderiv_comp _ hs hg]
  rfl

lemma scaled_normal (hy : y ∈ S2) :
    ((S).scaled y)⁻¹ • (S).unscaled y = r⁻¹ • L.N r (G.val y) := by
  calc
    _ = ((S).R y)⁻¹ • (S).normal y := by
      rw [Affine.Sky.normal,smul_smul,Affine.Sky.scaled,mul_inv]
    _ = _ := by
      rw [H.normal h hr U G hy,smul_smul,div_eq_mul_inv,
        inv_mul_cancel_left₀ ((S).R_pos y).ne']

lemma connection_pullback (hy : y ∈ S2) (hu : u ⬝ᵥ y = 0) :
    (S).Z y ⬝ᵥ u = L.torsion r (G.val y) (fderiv ℝ G.val y u) := by
  have hr₀ := (h.positive.trans hr).ne'
  rw [(S).scaled_connection hy hu,H.scaled_normal h hr U G hy,H.scaled_rate h hr U G hy hu,
    H.scaled h hr U G hy,H.vector h hr U G hu,mul_smul,mul_smul,torsion]
  congr 2
  · rw [map_smul,map_smul,smul_apply,inv_smul_smul₀ hr₀]
    rfl
  · rw [Tetrad.k_smul']
    change r * D.M.lowerForm (L.point r (G.val y)) _ _ (r⁻¹ • L.N r (G.val y)) = _
    rw [map_smul,smul_eq_mul,mul_inv_cancel_left₀ hr₀]
    rfl

lemma connection_at (x : Sph) (v : V3) (hv : pt x ⬝ᵥ v = 0) :
    (fun i => (X.w i).atPoint r x) ⬝ᵥ v =
      (S).Z (F (pt x)) ⬝ᵥ fderiv ℝ F (pt x) v := by
  have ht : fderiv ℝ F (pt x) v ⬝ᵥ F (pt x) = 0 := by
    obtain ⟨φ,_,_,he,_⟩ := U.diffeo.inverse
    rw [dotProduct_comm,← he]
    exact FG.sphere_derivative φ (fun _ => (U.diffeo.smooth _).differentiableAt one_ne_zero)
      (fun _ => (he _).symm) x v hv
  rw [H.connection_pullback h hr U G (label U x) ht,G.left_derivative U.diffeo hv,
    G.left (pt_dot_self x)]
  exact H.connection r hr x v ((dotProduct_comm _ _).trans hv)

end Represents

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
