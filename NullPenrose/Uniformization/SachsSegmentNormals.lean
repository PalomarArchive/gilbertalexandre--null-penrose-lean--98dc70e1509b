module

public import NullPenrose.Uniformization.SachsSegmentBasis

/-!
# Transformation of the null normals

The conjugate null normal on the terminal cut is uniquely fixed by
orthogonality and normalization. Its boost factor is the observed radius
divided by the luminosity label.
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

lemma outgoing (hy : y ∈ S2) :
    (S).outgoing y = ((S).R y / r)⁻¹ • (L.speed r (G.val y) • ell) := by
  have ht := H.scaled h hr U G hy
  unfold Affine.Sky.scaled at ht
  rw [Affine.Sky.outgoing,smul_smul]
  congr 1
  rw [inv_div,div_mul_eq_mul_div]
  exact (eq_div_iff ((S).R_pos y).ne').mpr ((mul_comm _ _).trans ht)

lemma orthogonal (hy : y ∈ S2) (hu : u ⬝ᵥ y = 0) :
    D.M.g (L.point r (G.val y)) (L.N r (G.val y)) ((S).V y u) = 0 := by
  rw [H.vector h hr U G hu]
  exact L.orthogonal r hr _ (G.bijective.mapsTo hy) _ (G.tangent hy hu)

lemma normal (hy : y ∈ S2) :
    (S).normal y = ((S).R y / r) • L.N r (G.val y) := by
  obtain ⟨u,v,f⟩ := frame_at hy
  have hx := G.bijective.mapsTo hy
  have hp := div_pos ((S).R_pos y) (h.positive.trans hr)
  have ht : ((S).cutFrame y u v).Valid D.M (L.point r (G.val y)) := (S).cutFrame_valid f
  symm
  apply normal_unique ht
  · change (((S).R y / r) • L.N r (G.val y)).2.2 ⬝ᵥ G.val y = 0
    rw [Prod.smul_snd,Prod.smul_snd,smul_dotProduct,
      show (L.N r (G.val y)).2.2 ⬝ᵥ G.val y = 0 from L.tangent r hr _ hx,smul_zero]
  · rw [map_smul,map_smul,smul_apply,point,L.null r hr _ hx,smul_zero,smul_zero]
  · rw [show ((S).cutFrame y u v).l = (S).outgoing y from rfl,H.outgoing h hr U G hy,
      map_smul,map_smul (D.M.g _) _ _,smul_apply,point,L.pair r hr _ hx,inv_smul_smul₀ hp.ne']
  · simp only [Affine.Sky.cutFrame,Affine.Sky.unitVector,map_smul,smul_apply,
      H.orthogonal h hr U G hy f.hux,smul_zero]
  · simp only [Affine.Sky.cutFrame,Affine.Sky.unitVector,map_smul,smul_apply,
      H.orthogonal h hr U G hy f.hvx,smul_zero]

end Represents

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
