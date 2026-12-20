module

public import NullPenrose.Uniformization.BondiAffineIntegral
public import NullPenrose.Characteristic.AngularRoot

/-!
# Gauss–Bonnet from the Brioschi formula

The positive angular metric admits a smooth square-root frame. The
Cartan expression for its Gauss density therefore differs from the
round density by the divergence of a globally defined field. This
gives the integral directly for the curvature in orthonormal charts.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Gauss

open NullPenrose.ShearedFit.Horizon.Gaussian

variable (q : V3 → End3)

def K (x : Sph) :=
  (1 - divergence (Surface.flux q) (pt x)) / Surface.density q (pt x)

lemma K_frame (θ φ : ℝ) : K q (skyPt (θ,φ)) = Surface.K q θ φ := by
  rw [K, pt_skyPt, divergence_frame]
  rfl

variable {q} (h : Surface.Positive q)
include h

lemma area_pos (x : Sph) : 0 < Surface.density q (pt x) :=
  sqrt_pos.mpr (h.det (pt_dot_self x))

theorem K_brioschi {x : Sph} {a b : V3} (F : Surface.Pair q (pt x) a b) :
    K q x = Surface.gauss q (pt x) a b := by
  obtain ⟨θ,φ,he⟩ := exists_nVec_eq (pt_dot_self x)
  have hx : x = skyPt (θ,φ) := sph_ext he.symm
  rw [hx] at F ⊢
  rw [K_frame]
  exact h.brioschi F

theorem exists_chart (x : Sph) : ∃ a b,
    Surface.Pair q (pt x) a b ∧ K q x = Surface.gauss q (pt x) a b := by
  obtain ⟨θ,φ,he⟩ := exists_nVec_eq (pt_dot_self x)
  obtain ⟨a,b,F,_⟩ := h.exists_pair θ φ
  rw [he] at F
  exact ⟨a,b,F,K_brioschi h F⟩

theorem exists_extension :
    ∃ F : V3 → V3, ContDiff ℝ 1 F ∧
      (∀ x : V3, x ⬝ᵥ x = 1 → F x ⬝ᵥ x = 0) ∧
      ∀ x : Sph, Surface.flux q =ᶠ[𝓝 (pt x)] F := by
  obtain ⟨A⟩ := h.root
  let F := fun x : V3 => A.screen.rootFlux (0,x)
  have he : (fun x => A.screen.q (0,x)) = q := funext A.initial
  refine ⟨F,A.screen.rootFlux_C1.comp (contDiff_const.prodMk contDiff_id),
    fun x hx => Momentum.Screen.flux_tan hx _ _ _,fun x => ?_⟩
  rw [← he]
  have hz : (0,pt x) ∈ ShearedFit.tube A.screen.T := ⟨pt_dot_self x, le_rfl, zero_le_one⟩
  have ht : Tendsto (fun y => ((0:ℝ),y)) (𝓝 (pt x)) (𝓝 (0,pt x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (Surface.flux_near A.screen hz).trans ((A.screen.rawFlux_near hz).comp_tendsto ht)

theorem density_mean :
    Avg (fun x => Surface.density q (pt x) * K q x) 1 := by
  obtain ⟨F,hF,ht,he⟩ := exists_extension h
  have h₁ : Avg (fun _ => (1:ℝ)) 1 := ⟨integrable_const _,by simp⟩
  refine (h₁.sub (mean_divergence hF ht)).congr (fun x => ?_) (by norm_num)
  rw [K, mul_div_cancel₀ _ (area_pos h x).ne', divergence, divergence, (he x).fderiv_eq]

theorem brioschi_mean {a b : Sph → V3}
    (F : ∀ x, Surface.Pair q (pt x) (a x) (b x)) :
    Avg (fun x => Surface.density q (pt x) * Surface.gauss q (pt x) (a x) (b x)) 1 :=
  (density_mean h).congr (fun x => by rw [K_brioschi h (F x)]) rfl

end Gauss

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
