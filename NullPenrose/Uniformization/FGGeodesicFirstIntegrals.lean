module

public import NullPenrose.Uniformization.FGGeodesicFlow


/-!
# Preservation of the angular radius and of the null condition

The first integrals hold on full neighborhoods of the initial unit sphere,
so they can be differentiated in the initial labels.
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


lemma conserve_family {ι : Type*} (x : Sph) {P : V3 → ι → Prop} {f : X → ι → ℝ}
    (h : ∀ᶠ p in 𝓝 (wall x), ∀ i, P p.2 i → HasDerivAt (fun s => f (s,p.2) i) 0 p.1) :
    ∀ᶠ p in 𝓝 (wall x), ∀ i, P p.2 i → f p i = f (0,p.2) i := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (wall x) hr] with p hp i hi
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hp
  let g := fun s => f (s,p.2) i
  have hd (s : ℝ) (ht : s ∈ Metric.ball (0:ℝ) r) : HasDerivAt g 0 s :=
    hs (show (s,p.2) ∈ Metric.ball (wall x) r from
      Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt ht hp.2)) i hi
  apply (convex_ball (0:ℝ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := g)
    _ _ (show p.1 ∈ Metric.ball 0 r from hp.1) (Metric.mem_ball_self hr)
  · exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hs,(hd s hs).hasFDerivAt.fderiv]
    ext
    simp

lemma conserve (x : Sph) {f : X → ℝ}
    (h : ∀ᶠ p in 𝓝 (wall x), HasDerivAt (fun s => f (s,p.2)) 0 p.1) :
    ∀ᶠ p in 𝓝 (wall x), f p = f (0,p.2) := by
  have ht := conserve_family x (f := fun p (_ : Unit) => f p) (P := fun _ _ => True)
    (h.mono (fun _ hs _ _ => hs))
  exact ht.mono (fun _ he => he () trivial)

def angularPair : Form :=
  LinearMap.toContinuousLinearMap {
    toFun := radial
    map_add' := by
      intro u v
      exact ContinuousLinearMap.ext (fun w => add_dotProduct u.2.2 v.2.2 w.2.2)
    map_smul' := by
      intro r u
      exact ContinuousLinearMap.ext (fun w => smul_dotProduct r u.2.2 w.2.2)
  }

lemma radial_symm (c v : Cyl) : radial c v = radial v c :=
  dotProduct_comm c.2.2 v.2.2

lemma radial_deriv {f g : ℝ → Cyl} {u v : Cyl} {s : ℝ}
    (hf : HasDerivAt f u s) (hg : HasDerivAt g v s) :
    HasDerivAt (fun t => radial (f t) (g t)) (radial u (g s) + radial (f s) v) s :=
  (angularPair.hasFDerivAt.comp_hasDerivAt s hf).clm_apply hg

namespace Rays

variable {A : Data} {σ : ℝ} (G : Rays A σ)

lemma radial_velocity (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), radial (G.point p) (G.speed p) = 0 := by
  have hz : G.point (wall x) = origin A (pt x) := G.point_zero _
  have he : ∀ᶠ p in 𝓝 (wall x),
      radial (G.point p) (G.speed p) = radial (G.point (0,p.2)) (G.speed (0,p.2)) := by
    apply conserve x (f := fun p => radial (G.point p) (G.speed p))
    filter_upwards [G.solve_near x,(G.point_diff _).continuousAt.eventually
        (hz.symm ▸ radial_acceleration A x)] with p hp hc
    refine (radial_deriv hp.1 hp.2).congr_deriv ?_
    exact (add_comm _ _).trans (hc _)
  filter_upwards [he] with p hp
  rw [hp,G.point_zero,G.speed_zero,radial_apply]
  simp

lemma radial_position (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), radial (G.point p) (G.point p) = p.2 ⬝ᵥ p.2 := by
  have he : ∀ᶠ p in 𝓝 (wall x),
      radial (G.point p) (G.point p) = radial (G.point (0,p.2)) (G.point (0,p.2)) := by
    apply conserve x (f := fun p => radial (G.point p) (G.point p))
    filter_upwards [G.solve_near x,G.radial_velocity x] with p hp hc
    refine (radial_deriv hp.1 hp.1).congr_deriv ?_
    rw [radial_symm (G.speed p),hc,zero_add]
  filter_upwards [he] with p hp
  rw [hp,G.point_zero]
  rfl

lemma form_diff (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), DifferentiableAt ℝ (form A) (G.point p) := by
  apply (G.point_diff _).continuousAt.eventually
  rw [show G.point (wall x) = origin A (pt x) from G.point_zero _]
  filter_upwards [((form_smooth A x).of_le (show 1 ≤ (∞ : ℕ∞ω) from by simp)).eventually
    (by simp)] with c hc
  exact hc.differentiableAt (by norm_num)

lemma metric_acceleration (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), ∀ w,
      form A (G.point p) (acceleration A (G.point p,G.speed p)) w +
        fderiv ℝ (form A) (G.point p) (G.speed p) (G.speed p) w =
        fderiv ℝ (form A) (G.point p) w (G.speed p) (G.speed p) / 2 +
          reaction A (G.point p,G.speed p) * radial (G.point p) w := by
  have hz : G.point (wall x) = origin A (pt x) := G.point_zero _
  have he := geodesic_equation A x
  rw [← hz] at he
  filter_upwards [(G.point_diff _).continuousAt.eventually he] with p hp
  exact hp (G.speed p)

lemma null_speed (hσ : σ^2 = 1) (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), form A (G.point p) (G.speed p) (G.speed p) = 0 := by
  let f := fun p => form A (G.point p) (G.speed p) (G.speed p)
  have he : ∀ᶠ p in 𝓝 (wall x), f p = f (0,p.2) := by
    apply conserve x
    filter_upwards [G.solve_near x,G.form_diff x,G.metric_acceleration x,
      G.radial_velocity x] with p hp hd ha hc
    have h : HasDerivAt (fun s => form A (G.point (s,p.2)))
        (fderiv ℝ (form A) (G.point p) (G.speed p)) p.1 :=
      hd.hasFDerivAt.comp_hasDerivAt p.1 (l := form A) hp.1
    refine ((h.clm_apply hp.2).clm_apply hp.2).congr_deriv ?_
    simp only [add_apply]
    rw [symmetric A _ (G.speed p)]
    have hh := ha (G.speed p)
    rw [hc,mul_zero] at hh
    linarith
  filter_upwards [he] with p hp
  change f p = _
  rw [hp]
  simp [f,at_zero,← pow_two,hσ]

end Rays
end Geodesic

end NullPenrose.Uniformization.FG
end
