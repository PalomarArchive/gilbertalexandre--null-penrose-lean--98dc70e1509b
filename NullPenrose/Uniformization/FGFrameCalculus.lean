module

public import NullPenrose.Uniformization.FGCurvature

/-!
# Differential calculus in the redundant spherical frame

For the angular change-of-variables argument we use actual ambient
derivatives on one fixed cut. Angular derivatives depend only on the
restriction to that sphere. Their commutator is the Lie bracket computed
from the projected frame.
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

variable {p : X} {f g : Scalar} {u v : Vector} {z : ℝ} {x : Sph}

lemma coord_differentiable (hu : DifferentiableAt ℝ u p) (i : J) :
    DifferentiableAt ℝ (fun q => u q i) p :=
  (ContinuousLinearMap.proj i : V3 →L[ℝ] ℝ).differentiableAt.comp p hu

lemma dot_differentiable (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    DifferentiableAt ℝ (fun q => u q ⬝ᵥ v q) p :=
  DifferentiableAt.fun_sum fun i _ =>
    (coord_differentiable hu i).mul (coord_differentiable hv i)

lemma dv_eq (hv : DifferentiableAt ℝ v p) (i : J) :
    dv i v p = fderiv ℝ v p (direction i p) := by
  ext j
  let L : V3 →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact congrArg (fun M : X →L[ℝ] ℝ => M (direction i p))
    (L.hasFDerivAt.comp p hv.hasFDerivAt).fderiv

lemma dv_slice (hv : DifferentiableAt ℝ v (cut z x)) (i : J) :
    HasDerivAt (fun t : ℝ => v (z,radial (pt x + t • axis i))) (dv i v (cut z x)) 0 :=
  hasDerivAt_pi.mpr fun j => hasDerivAt_angular_slice (coord_differentiable hv j) i

lemma da_congr (hf : DifferentiableAt ℝ f (cut z x)) (hg : DifferentiableAt ℝ g (cut z x))
    (he : ∀ y, f (cut z y) = g (cut z y)) (i : J) :
    da i f (cut z x) = da i g (cut z x) := by
  have h := hasDerivAt_angular_slice hf i
  have h' : (fun t : ℝ => f (z,radial (pt x + t • axis i))) =
      fun t : ℝ => g (z,radial (pt x + t • axis i)) :=
    funext fun t => he (pole (pt x + t • axis i))
  rw [h'] at h
  exact h.unique (hasDerivAt_angular_slice hg i)

lemma dv_congr (hu : DifferentiableAt ℝ u (cut z x)) (hv : DifferentiableAt ℝ v (cut z x))
    (he : ∀ y, u (cut z y) = v (cut z y)) (i : J) :
    dv i u (cut z x) = dv i v (cut z x) :=
  funext fun j => da_congr (coord_differentiable hu j) (coord_differentiable hv j)
    (fun y => congrFun (he y) j) i

lemma dv_add (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (i : J) :
    dv i (fun q => u q + v q) p = dv i u p + dv i v p := by
  erw [dv_eq (hu.add hv),dv_eq hu,dv_eq hv,(hu.hasFDerivAt.add hv.hasFDerivAt).fderiv]
  rfl

lemma dv_sub (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (i : J) :
    dv i (fun q => u q - v q) p = dv i u p - dv i v p := by
  erw [dv_eq (hu.sub hv),dv_eq hu,dv_eq hv,(hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv]
  rfl

lemma dv_smul (hf : DifferentiableAt ℝ f p) (hv : DifferentiableAt ℝ v p) (i : J) :
    dv i (fun q => f q • v q) p = f p • dv i v p + da i f p • v p := by
  erw [dv_eq (hf.smul hv),dv_eq hv]
  exact congrArg (fun M : X →L[ℝ] V3 => M (direction i p))
    (hf.hasFDerivAt.smul hv.hasFDerivAt).fderiv

lemma dv_sum {w : J → Vector} (h : ∀ j, DifferentiableAt ℝ (w j) p) (i : J) :
    dv i (fun q => ∑ j, w j q) p = ∑ j, dv i (w j) p := by
  have hd (j : J) : HasDerivAt (fun t : ℝ => w j (p + t • direction i p))
      (dv i (w j) p) 0 := by
    rw [dv_eq (h j)]
    exact (h j).hasFDerivAt.hasLineDerivAt _
  have he : DifferentiableAt ℝ (fun q => ∑ j, w j q) p :=
    DifferentiableAt.fun_sum fun j _ => h j
  rw [dv_eq he]
  exact HasDerivAt.unique (he.hasFDerivAt.hasLineDerivAt _)
    (HasDerivAt.fun_sum fun j _ => hd j)

lemma da_pair (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (i : J) :
    da i (fun q => u q ⬝ᵥ v q) p = dv i u p ⬝ᵥ v p + u p ⬝ᵥ dv i v p := by
  have hg (j : J) : HasDerivAt (fun t : ℝ => u (p + t • direction i p) j)
      (dv i u p j) 0 := (coord_differentiable hu j).hasFDerivAt.hasLineDerivAt _
  have hh (j : J) : HasDerivAt (fun t : ℝ => v (p + t • direction i p) j)
      (dv i v p j) 0 := (coord_differentiable hv j).hasFDerivAt.hasLineDerivAt _
  have he := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hg j).mul (hh j)
  simp only [zero_smul,add_zero,Finset.sum_add_distrib,Pi.mul_apply] at he
  exact HasDerivAt.unique ((dot_differentiable hu hv).hasFDerivAt.hasLineDerivAt
    (direction i p)) he

lemma dv_comp {F : V3 → V3} (hf : DifferentiableAt ℝ F (u p))
    (hu : DifferentiableAt ℝ u p) (i : J) :
    dv i (fun q => F (u q)) p = fderiv ℝ F (u p) (dv i u p) := by
  erw [dv_eq (hf.comp p hu),dv_eq hu]
  exact congrArg (fun M : X →L[ℝ] V3 => M (direction i p))
    (hf.hasFDerivAt.comp p hu.hasFDerivAt).fderiv

lemma da_comp {F : V3 → ℝ} (hf : DifferentiableAt ℝ F (u p))
    (hu : DifferentiableAt ℝ u p) (i : J) :
    da i (fun q => F (u q)) p = fderiv ℝ F (u p) (dv i u p) := by
  rw [dv_eq hu]
  exact congrArg (fun M : X →L[ℝ] ℝ => M (direction i p))
    (hf.hasFDerivAt.comp p hu.hasFDerivAt).fderiv

lemma project_diff (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    DifferentiableAt ℝ (fun q => project (u q) (v q)) p :=
  hv.sub ((dot_differentiable hu hv).smul hu)

lemma dv_project (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (i : J) :
    dv i (fun q => project (u q) (v q)) p = dv i v p -
      ((u p ⬝ᵥ v p) • dv i u p + (dv i u p ⬝ᵥ v p + u p ⬝ᵥ dv i v p) • u p) := by
  simp only [project_apply]
  erw [dv_sub hv ((dot_differentiable hu hv).smul hu),dv_smul (dot_differentiable hu hv) hu,
    da_pair hu hv]

lemma dir_contDiff (i : J) : ContDiff ℝ ∞ (dir i) := by
  refine contDiff_pi.mpr fun j => ?_
  simp [dir,project_apply,axis]
  fun_prop

lemma direction_contDiff (i : J) : ContDiff ℝ ∞ (direction i) :=
  contDiff_const.prodMk (dir_contDiff i)

lemma dv_smooth {k : ℕ} (hv : ContDiffAt ℝ ((k:WithTop ℕ∞)+1) v p) (i : J) :
    ContDiffAt ℝ k (dv i v) p := by
  refine contDiffAt_pi.mpr fun j => ?_
  have hc := (contDiffAt_pi.mp hv j).fderiv_right (show (k:WithTop ℕ∞) + 1 ≤ k + 1 from le_rfl)
  exact hc.clm_apply (((direction_contDiff i).of_le
    (show (k:WithTop ℕ∞) ≤ ∞ from by simp)).contDiffAt)

lemma dv_second (hv : ContDiffAt ℝ 2 v p) (i j : J) :
    dv i (dv j v) p =
      fderiv ℝ v p (0,dv i (dir j) p) +
      fderiv ℝ (fderiv ℝ v) p (direction i p) (direction j p) := by
  have hg : ContDiffAt ℝ 1 (dv j v) p := dv_smooth (k := 1) (by norm_num; exact hv) j
  rw [dv_eq (hg.differentiableAt one_ne_zero)]
  have he : dv j v =ᶠ[𝓝 p] (fun q => fderiv ℝ v q (direction j q)) :=
    (hv.eventually (by simp)).mono fun _ hq => dv_eq (hq.differentiableAt (by norm_num)) j
  have hh : DifferentiableAt ℝ (fderiv ℝ v) p :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ (dir j) p := (dir_contDiff j).differentiable (by simp) _
  have hD : HasFDerivAt (direction j)
      ((0 : X →L[ℝ] ℝ).prod (fderiv ℝ (dir j) p)) p :=
    (hasFDerivAt_const (0:ℝ) p).prodMk hd.hasFDerivAt
  rw [he.fderiv_eq,(hh.hasFDerivAt.clm_apply hD).fderiv,dv_eq hd]
  rfl

/-- The bracket correction for the commutator of second angular derivatives. -/
theorem dv_comm (hv : ContDiffAt ℝ 2 v p) (i j : J) :
    dv i (dv j v) p - dv j (dv i v) p =
      p.2 i • dv j v p - p.2 j • dv i v p := by
  have hs := hv.isSymmSndFDerivAt (by simp)
  have hd := hv.differentiableAt (by norm_num)
  rw [dv_second hv,dv_second hv,hs (direction i p) (direction j p), add_sub_add_right_eq_sub,
    ← map_sub,dv_eq hd,dv_eq hd,← map_smul,← map_smul,← map_sub]
  apply congrArg (fderiv ℝ v p)
  exact Prod.ext (by simp [direction]) (frame_bracket i j p)

lemma SmoothVector.eventually_diff (hv : SmoothVector v) :
    ∀ᶠ p in collar, DifferentiableAt ℝ v p := by
  have hc (y : Sph) : ContDiffAt ℝ 1 v (wall y) :=
    contDiffAt_pi.mpr fun i => (hv i y).of_le (by simp)
  exact collar_of_near fun y => ((hc y).eventually (by simp)).mono
    fun _ h => h.differentiableAt one_ne_zero

lemma dir_sum (p : X) (w : V3) : ∑ i, w i • dir i p = project p.2 w := by
  have h : ∑ i, w i • axis i = w := by
    ext j
    simp [axis,Pi.single_apply,Finset.sum_apply]
  simp only [dir,← map_smul,← map_sum,h]

lemma dir_pair_tangent (i : J) (w : V3) (h : p.2 ⬝ᵥ w = 0) :
    w ⬝ᵥ dir i p = w i := by
  rw [dir,project_apply,dotProduct_sub,dotProduct_smul,dotProduct_comm w p.2,h]
  simp [axis]

lemma dv_coordinate (i : J) (p : X) : dv i Prod.snd p = dir i p :=
  funext fun j => da_coord i j p

lemma project_symmetric (x u v : V3) :
    project x u ⬝ᵥ v = u ⬝ᵥ project x v := by
  rw [project_apply,project_apply,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,dotProduct_comm u x,smul_eq_mul,smul_eq_mul,mul_comm]

lemma project_right {x u : V3} (hu : x ⬝ᵥ u = 0) (v : V3) :
    u ⬝ᵥ project x v = u ⬝ᵥ v := by rw [← project_symmetric,project_eq hu]

lemma project_left {x v : V3} (hv : x ⬝ᵥ v = 0) (u : V3) :
    project x u ⬝ᵥ v = u ⬝ᵥ v := by rw [project_symmetric,project_eq hv]


end NullPenrose.Uniformization.FG
end
