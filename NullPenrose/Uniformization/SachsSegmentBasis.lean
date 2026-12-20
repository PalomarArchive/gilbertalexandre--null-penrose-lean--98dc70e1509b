module

public import NullPenrose.Uniformization.SachsSegmentCuts

/-!
# Affine normalization on a luminosity graph

The final affine boost is determined by the area law. The product of its
lapse and the measured radius transforms as the luminosity speed times the
constant section label.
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

variable {x : Sph} {y u v : V3}

lemma pair (hy : y ∈ S2) (hu : u ⬝ᵥ y = 0) (hv : v ⬝ᵥ y = 0) :
    L.q r (G.val y) (fderiv ℝ G.val y u) (fderiv ℝ G.val y v) =
      (S).R y ^ 2 * (u ⬝ᵥ v) :=
  ((S).q_pair _ _ _).symm.trans ((S).round hy hu hv)

lemma radius (hy : y ∈ S2) (hx : G.val y = pt x) :
    (S).R y = r * ρ x := by
  obtain ⟨a,b,f⟩ := frame_at hy
  have he := (H.pair h hr U G hy f.hux f.hux).symm.trans (H.round hr U G hy hx f.hux f.hux)
  rw [f.hu,mul_one,mul_one] at he
  exact (sq_eq_sq₀ ((S).R_pos y).le (mul_pos (h.positive.trans hr) (U.positive x)).le).mp he

include U in
lemma label (x : Sph) : F (pt x) ∈ S2 := by
  obtain ⟨φ,_,_,he,_⟩ := U.diffeo.inverse
  rw [← he]
  exact pt_mem_S2 _

lemma radius_at (x : Sph) : (S).R (F (pt x)) = r * ρ x :=
  H.radius h hr U G (label U x) (G.left (pt_dot_self x))

lemma vector (hu : u ⬝ᵥ y = 0) :
    (S).V y u = L.lift r (G.val y) (fderiv ℝ G.val y u) := by
  rw [Affine.Sky.V,Affine.Sky.k,tgrad_dot_tan hu]
  change (fderiv ℝ (L.time r ∘ G.val) y u,_,_) = _
  rw [fderiv_comp _ ((L.cut r hr).differentiable (by norm_num) _)
    (G.smooth.differentiable (by norm_num) _)]
  rfl

lemma scaled (hy : y ∈ S2) : (S).scaled y = r * L.speed r (G.val y) := by
  obtain ⟨x,hx⟩ := G.at_point hy
  obtain ⟨u,v,f⟩ := frame_at hy
  have ht (a : V3) (ha : a ⬝ᵥ y = 0) : fderiv ℝ G.val y a ⬝ᵥ pt x = 0 := by
    rw [← hx]
    exact G.tangent hy ha
  have h₁ := H.pair h hr U G hy f.hux f.hux
  have h₂ := H.pair h hr U G hy f.hux f.hvx
  have h₃ := H.pair h hr U G hy f.hvx f.hvx
  rw [hx,f.hu,mul_one] at h₁
  rw [hx,f.huv,mul_zero] at h₂
  rw [hx,f.hv,mul_one] at h₃
  have hd := trace H h hr x (sq_pos_of_pos ((S).R_pos y))
    (ht u f.hux) (ht v f.hvx) h₁ h₂ h₃
  rw [← hx] at hd
  have he : r * L.speed r (G.val y) *
      Momentum.Screen.tr y (ShearedFit.radial (S).q ((S).T y,y)) = 4 * (S).R y ^ 2 := by
    rw [Momentum.Screen.tr_eq f,(S).radial_q_pair,(S).radial_q_pair]
    exact hd
  have hs : r * L.speed r (G.val y) * (S).slope y = (S).R y := by
    rw [Affine.Sky.slope,← mul_div_assoc,he]
    field_simp [((S).R_pos y).ne']
  rw [Affine.Sky.scaled,(S).lapse_eq hy,← div_eq_mul_inv]
  exact (div_eq_iff ((S).slope_pos hy).ne').mpr hs.symm

end Represents

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
