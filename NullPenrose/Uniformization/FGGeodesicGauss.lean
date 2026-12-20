module

public import NullPenrose.Uniformization.FGGeodesicFirstIntegrals

/-!
# Variation equations of the compactified geodesics

Differentiating the radial constraint and the null first integral gives
the identities needed to control all variations of the ray parameters.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK

open Matrix

namespace Geodesic


/-- A radial constraint written on parameter space. -/
def radiusSq (p : X) : ℝ := p.2 ⬝ᵥ p.2

def line (p b : X) (s : ℝ) := p + s • b

lemma line_deriv (p b : X) : HasDerivAt (line p b) b 0 := by
  simpa only [line,one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add p

@[simp] lemma line_zero (p b : X) : line p b 0 = p := by simp [line]

lemma radius_deriv (p b : X) :
    HasDerivAt (radiusSq ∘ line p b) (2 * (p.2 ⬝ᵥ b.2)) 0 := by
  have hd := (ContinuousLinearMap.inr ℝ ℝ X).hasFDerivAt.comp_hasDerivAt 0 (line_deriv p b)
  apply (radial_deriv hd hd).congr_deriv
  simp only [Function.comp_apply,line_zero,radial_apply,ContinuousLinearMap.inr_apply]
  rw [dotProduct_comm b.2,two_mul]

lemma radius_prime (p b : X) : fderiv ℝ radiusSq p b = 2 * (p.2 ⬝ᵥ b.2) := by
  have hd : DifferentiableAt ℝ radiusSq (line p b 0) := by
    unfold radiusSq dotProduct
    fun_prop
  have he := (hd.hasFDerivAt.comp_hasDerivAt 0 (line_deriv p b)).unique (radius_deriv p b)
  simpa using he

namespace Rays

variable {A : Data} {σ : ℝ} (G : Rays A σ)

def variation (p b : X) := fderiv ℝ G.point p b

lemma point_line (p b : X) : HasDerivAt (G.point ∘ line p b) (G.variation p b) 0 := by
  simpa [variation] using (G.point_diff (line p b 0)).hasFDerivAt.comp_hasDerivAt
    0 (line_deriv p b)

lemma speed_line (p b : X) :
    HasDerivAt (G.speed ∘ line p b) (fderiv ℝ G.speed p b) 0 := by
  simpa using (G.speed_diff (line p b 0)).hasFDerivAt.comp_hasDerivAt
    0 (line_deriv p b)

lemma radial_variation (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), ∀ b, radial (G.point p) (G.variation p b) = p.2 ⬝ᵥ b.2 := by
  filter_upwards [(G.radial_position x).eventually_nhds] with p hp b
  have he : (radiusSq ∘ line p b) =ᶠ[𝓝 0]
      fun s => radial (G.point (line p b s)) (G.point (line p b s)) := by
    rw [← line_zero p b] at hp
    exact (line_deriv p b).continuousAt.eventually (hp.mono (fun _ h => h.symm))
  have hd := (radial_deriv (G.point_line p b) (G.point_line p b)).unique
    ((radius_deriv p b).congr_of_eventuallyEq he.symm)
  simp only [Function.comp_apply,line_zero,radial_symm (G.variation p b)] at hd
  linarith

lemma mixed_derivative (p b d : X) :
    HasDerivAt (fun t => G.variation (line p b t) d)
      (fderiv ℝ (fderiv ℝ G.point) p b d) 0 := by
  have hd := G.point_regular.contDiffAt (x:=p) |>.fderiv_right (m:=1) (by norm_num)
  have h := (hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_deriv p b) (line_zero p b).symm
  simpa only [Function.comp_apply,map_zero,add_zero,variation] using!
    h.clm_apply (hasDerivAt_const 0 d)

lemma speed_gradient (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), ∀ b,
      fderiv ℝ (fderiv ℝ G.point) p (1,0) b = fderiv ℝ G.speed p b := by
  filter_upwards [(G.point_prime x).eventually_nhds] with p hp b
  have hs := G.point_regular.contDiffAt (x:=p) |>.isSymmSndFDerivAt (by simp)
  rw [hs (1,0) b]
  have he : (fun t => G.variation (line p b t) (1,0)) =ᶠ[𝓝 0] G.speed ∘ line p b := by
    rw [← line_zero p b] at hp
    exact (line_deriv p b).continuousAt.eventually hp
  exact (G.mixed_derivative p b _).unique ((G.speed_line p b).congr_of_eventuallyEq he)

lemma variation_prime (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), ∀ b, HasDerivAt (fun s => G.variation (s,p.2) b)
      (fderiv ℝ G.speed p b) p.1 := by
  filter_upwards [G.speed_gradient x] with p hp b
  rw [← hp b]
  have hd := G.point_regular.contDiffAt (x:=p) |>.fderiv_right (m:=1) (by norm_num)
  have h := (hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  simpa only [Function.comp_apply,map_zero,add_zero,variation] using!
    h.clm_apply (hasDerivAt_const p.1 b)

lemma null_variation (hσ : σ^2 = 1) (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), ∀ b,
      fderiv ℝ (form A) (G.point p) (G.variation p b) (G.speed p) (G.speed p) +
        2 * form A (G.point p) (G.speed p) (fderiv ℝ G.speed p b) = 0 := by
  filter_upwards [(G.null_speed hσ x).eventually_nhds,G.form_diff x] with p hp hd b
  have hv := G.speed_line p b
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (l := form A) (G.point_line p b)
    (show G.point p = (G.point ∘ line p b) 0 by simp)
  have he : (fun t => form A (G.point (line p b t)) (G.speed (line p b t))
      (G.speed (line p b t))) =ᶠ[𝓝 0] (fun _ => 0) := by
    rw [← line_zero p b] at hp
    exact (line_deriv p b).continuousAt.eventually hp
  have hh := ((h.clm_apply hv).clm_apply hv).unique
    ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq he)
  simp only [Function.comp_apply,line_zero,add_apply] at hh
  rw [symmetric A _ (fderiv ℝ G.speed p b)] at hh
  linarith

def flux (p b : X) := form A (G.point p) (G.speed p) (G.variation p b)

lemma flux_derivative (hσ : σ^2 = 1) (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), ∀ b, HasDerivAt (fun s => G.flux (s,p.2) b)
      (reaction A (G.point p,G.speed p) * (p.2 ⬝ᵥ b.2)) p.1 := by
  filter_upwards [G.solve_near x,G.form_diff x,G.variation_prime x,G.null_variation hσ x,
    G.metric_acceleration x,G.radial_variation x] with p hp hd hv hn ha hr b
  have h : HasDerivAt (fun s => form A (G.point (s,p.2)))
      (fderiv ℝ (form A) (G.point p) (G.speed p)) p.1 :=
    hd.hasFDerivAt.comp_hasDerivAt p.1 (l := form A) hp.1
  refine ((h.clm_apply hp.2).clm_apply (hv b)).congr_deriv ?_
  simp only [add_apply]
  have hh := ha (G.variation p b)
  rw [hr b] at hh
  linarith [hn b]

lemma angular_flux (hσ : σ^2 = 1) (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), ∀ b : V3, p.2 ⬝ᵥ b = 0 → G.flux p (0,b) = 0 := by
  have h := conserve_family x (f := fun p b => G.flux p (0,b))
    (P := fun y b => y ⬝ᵥ b = 0) (by
      filter_upwards [G.flux_derivative hσ x] with p hp b hb
      simpa [hb] using hp (0,b))
  filter_upwards [h] with p hp b hb
  rw [hp b hb,flux,variation,G.initial_derivative,G.point_zero,G.speed_zero,at_zero]
  simp

/-- Gauss lemma for the null congruence, allowing variation of both the
affine parameter and the tangential initial label. -/
theorem gauss (hσ : σ^2 = 1) (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), ∀ b : X, p.2 ⬝ᵥ b.2 = 0 →
      form A (G.point p) (G.variation p b) (G.speed p) = 0 := by
  filter_upwards [G.angular_flux hσ x,G.null_speed hσ x,G.point_prime x] with p hp hn hv b hb
  have he : b = b.1 • ((1,0) : X) + (0,b.2) := by simp
  rw [symmetric,variation]
  conv_lhs => rw [he,map_add,map_smul,hv,map_add,map_smul,hn,smul_zero,zero_add]
  exact hp _ hb

end Rays
end Geodesic

end NullPenrose.Uniformization.FG
end
