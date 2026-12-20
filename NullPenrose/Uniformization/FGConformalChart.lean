module

public import NullPenrose.Uniformization.FGFrameCalculus
public import NullPenrose.Uniformization.FGCharge

/-!
# A conformal chart at a fixed last cut

The chart is a spherical diffeomorphism and an ordinary conformal
metric R²γ on its target. The fields needed to transfer Levi-Civita
connections, curvature and normal connection are evaluated on the
physical graph in the source sphere. The pointwise differential times
the radius is an isometry of the two tangent planes.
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
namespace Data

variable {A : Data} {z : ℝ}

/-- The pointwise identities from the geometric construction on a common
collar. These are consequences of graph nullity. -/
structure RegularCut (A : Data) (z : ℝ) : Prop where
  positive : 0 < z
  posDef : ∀ x : Sph, ∀ v : V3, v ≠ 0 → 0 < v ⬝ᵥ A.Q (cut z x) *ᵥ v
  torsion : ∀ x : Sph, ∀ i j, A.cov i (dir j) (cut z x) - A.cov j (dir i) (cut z x) =
    bracket i j (cut z x)
  tangent : ∀ x : Sph, ∀ i W, pt x ⬝ᵥ A.cov i W (cut z x) = 0
  compatibility : ∀ x : Sph, ∀ i j k,
    da i (fun p => dir j p ⬝ᵥ A.Q p *ᵥ dir k p) (cut z x) =
      A.cov i (dir j) (cut z x) ⬝ᵥ A.Q (cut z x) *ᵥ dir k (cut z x) +
      dir j (cut z x) ⬝ᵥ A.Q (cut z x) *ᵥ A.cov i (dir k) (cut z x)
  metricDiff : ∀ x : Sph, ∀ i j,
    DifferentiableAt ℝ (fun p => dir i p ⬝ᵥ A.Q p *ᵥ dir j p) (cut z x)
  connDiff : ∀ x : Sph, ∀ i j, DifferentiableAt ℝ (A.cov i (dir j)) (cut z x)
  raisedDiff : ∀ x : Sph, DifferentiableAt ℝ A.dualZ (cut z x)
  raised : ∀ x : Sph, A.Q (cut z x) *ᵥ A.dualZ (cut z x) = A.Z (cut z x)
  raisedTan : ∀ x : Sph, pt x ⬝ᵥ A.dualZ (cut z x) = 0
  physicalDiv : ∀ x : Sph, A.divZ (cut z x) =
    A.L ^ 2 * A.divergence (fun q => A.qInv q *ᵥ A.Z q) (cut z x)
  inverse : ∀ x : Sph, A.inverse (cut z x) * squash A.Q (cut z x) = P (cut z x)
  graphMetric : ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
      A.physical (A.atGraph (cut z x)) (fderiv ℝ A.atGraph (cut z x) (0,u))
        (fderiv ℝ A.atGraph (cut z x) (0,v)) =
        A.L ^ 2 / z ^ 2 * (u ⬝ᵥ A.Q (cut z x) *ᵥ v)

theorem regularCut (hn : A.IsNull) : ∀ᶠ z in 𝓝[>] (0:ℝ), A.RegularCut z := by
  have hc : ∀ᶠ p in collar, ∀ j k, p.2 ⬝ᵥ dir j p = 0 → p.2 ⬝ᵥ dir k p = 0 → ∀ i,
      da i (fun q => dir j q ⬝ᵥ A.Q q *ᵥ dir k q) p =
        A.cov i (dir j) p ⬝ᵥ A.Q p *ᵥ dir k p + dir j p ⬝ᵥ A.Q p *ᵥ A.cov i (dir k) p :=
    eventually_all.mpr fun j => eventually_all.mpr fun k =>
      A.metric_compatible (smooth_dir j) (smooth_dir k)
  have hm : ∀ᶠ p in collar, ∀ i j,
      DifferentiableAt ℝ (fun q => dir i q ⬝ᵥ A.Q q *ᵥ dir j q) p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((smooth_dir i).dot (A.smooth_Q.mulVec (smooth_dir j))).differentiable
  have hd : ∀ᶠ p in collar, ∀ i j, DifferentiableAt ℝ (A.cov i (dir j)) p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (cov_smooth hn (smooth_dir j) i).eventually_diff
  have hv : SmoothVector A.dualZ := fun i => (dualZ_order hn i).reg
  filter_upwards [self_mem_nhdsWithin,eventually_collar.mp A.Q_positive,
    eventually_collar.mp A.torsion_free,eventually_collar.mp A.cov_tangent,
    eventually_collar.mp hc,eventually_collar.mp hm,eventually_collar.mp hd,
    eventually_collar.mp hv.eventually_diff,eventually_collar.mp A.dualZ_eq,
    eventually_collar.mp (dualZ_tangent hn),eventually_collar.mp (divZ_eq hn),
    eventually_collar.mp A.inverse_squash,A.physical_compact]
    with z hp hq ht hu he h₁ h₂ h₃ h₄ h₅ h₆ h₇ hg
  refine ⟨hp,hq,ht,hu,fun x i j k => he x j k (project_tan x _) (project_tan x _) i,
    h₁,h₂,h₃,h₄,h₅,h₆,h₇,fun x u v hv hw => ?_⟩
  rw [hg x u v hv hw,compact,mapOf_apply,dotProduct_comm _ v,
    squash_tangent (p := cut z x) hw hv,A.Q_move z x v u,dotProduct_comm _ u]

end Data

/-- The metric and logarithmic radius gradient on the target sphere. -/
structure RoundMetric where
  R : V3 → ℝ
  H : V3 → V3
  cR : ContDiff ℝ 2 R
  cH : ContDiff ℝ 1 H
  positive : ∀ x : Sph, 0 < R (pt x)
  tangent : ∀ x : Sph, pt x ⬝ᵥ H (pt x) = 0
  derivative : ∀ (x : Sph) (v : V3), pt x ⬝ᵥ v = 0 →
    fderiv ℝ R (pt x) v = R (pt x) * (H (pt x) ⬝ᵥ v)

/-- A conformal chart with a three times differentiable map and inverse. -/
structure Chart (A : Data) (z : ℝ) (M : RoundMetric) where
  regular : A.RegularCut z
  φ : Sph ≃ₜ Sph
  F : V3 → V3
  G : V3 → V3
  hF : ∀ x : Sph, ContDiffAt ℝ 3 F (pt x)
  hG : ContDiff ℝ 3 G
  map : ∀ x, F (pt x) = pt (φ x)
  inv : ∀ x, G (pt x) = pt (φ.symm x)
  metric : ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
    A.L ^ 2 / z ^ 2 * (u ⬝ᵥ A.Q (cut z x) *ᵥ v) =
      M.R (pt (φ x)) ^ 2 * (fderiv ℝ F (pt x) u ⬝ᵥ fderiv ℝ F (pt x) v)

lemma sphere_derivative {F : V3 → V3} (φ : Sph ≃ₜ Sph)
    (hF : ∀ x : Sph, DifferentiableAt ℝ F (pt x)) (he : ∀ x, F (pt x) = pt (φ x))
    (x : Sph) (v : V3) (hv : pt x ⬝ᵥ v = 0) :
    pt (φ x) ⬝ᵥ fderiv ℝ F (pt x) v = 0 := by
  let u : Vector := fun p => F p.2
  let p := wall x
  have hu : DifferentiableAt ℝ u p := (hF x).comp p differentiableAt_snd
  have hd (i : J) : pt (φ x) ⬝ᵥ fderiv ℝ F (pt x) (dir i p) = 0 := by
    have hh : ∀ y, u (wall y) ⬝ᵥ u (wall y) = 1 := fun y => by
      change F (pt y) ⬝ᵥ F (pt y) = 1
      rw [he,pt_dot_self]
    have hh' : da i (fun q => u q ⬝ᵥ u q) p = 0 :=
      da_const_on_sphere (x := x) (z := 0) (dot_differentiable hu hu)
        (fun y => (hh y).trans (hh x).symm) i
    have he' : dv i u p = fderiv ℝ F (pt x) (dir i p) :=
      (dv_comp (u := Prod.snd) (p := p) (hF x) differentiableAt_snd i).trans
        (congrArg _ (dv_coordinate i p))
    rw [da_pair hu hu,dotProduct_comm (dv i u p),he',show u p = pt (φ x) from he x] at hh'
    linarith
  have hs : ∑ i, v i • dir i p = v := (dir_sum p v).trans (project_eq hv)
  rw [← hs,map_sum,dotProduct_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul,dotProduct_smul,hd,smul_zero]

lemma sphere_identity {F : V3 → V3} (x : Sph)
    (hF : DifferentiableAt ℝ F (pt x)) (he : ∀ y : Sph, F (pt y) = pt y)
    (v : V3) (hv : pt x ⬝ᵥ v = 0) : fderiv ℝ F (pt x) v = v := by
  let p := wall x
  have hd (i : J) : fderiv ℝ F (pt x) (dir i p) = dir i p := by
    have hc := dv_congr (x := x) (z := 0) (u := fun q => F q.2) (v := Prod.snd)
      (hF.comp p differentiableAt_snd) differentiableAt_snd he i
    have hg : dv i (fun q => F q.2) p = fderiv ℝ F (pt x) (dv i Prod.snd p) :=
      dv_comp hF differentiableAt_snd i
    exact (congrArg _ (dv_coordinate i p).symm).trans
      (hg.symm.trans (hc.trans (dv_coordinate i p)))
  have hs : ∑ i, v i • dir i p = v := (dir_sum p v).trans (project_eq hv)
  rw [← hs,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,hd]

namespace Chart

variable {A : Data} {z : ℝ} {M : RoundMetric}
variable (C : Chart A z M)

/-- Target direction, target gradient and conformal radius pulled back
to the angular variables of the compactified collar. -/
def y (p : X) : V3 := C.F p.2
def grad (p : X) : V3 := M.H (C.y p)
def r (p : X) : ℝ := M.R (C.y p)
def e (i : J) : Vector := dv i C.y
def b (i : J) (p : X) : V3 := C.r p • C.e i p

lemma y_eq (x : Sph) : C.y (cut z x) = pt (C.φ x) := C.map x

lemma y_smooth (x : Sph) : ContDiffAt ℝ 3 C.y (cut z x) :=
  (C.hF x).comp (cut z x) contDiffAt_snd
lemma y_diff (x : Sph) : DifferentiableAt ℝ C.y (cut z x) :=
  (C.y_smooth x).differentiableAt (by norm_num)
lemma grad_diff (x : Sph) : DifferentiableAt ℝ C.grad (cut z x) :=
  (M.cH.differentiable one_ne_zero _).comp _ (C.y_diff x)
lemma r_smooth (x : Sph) : ContDiffAt ℝ 2 C.r (cut z x) :=
  M.cR.contDiffAt.comp _ ((C.y_smooth x).of_le (by norm_num))
lemma r_diff (x : Sph) : DifferentiableAt ℝ C.r (cut z x) :=
  (C.r_smooth x).differentiableAt (by norm_num)
lemma e_smooth (i : J) (x : Sph) : ContDiffAt ℝ 2 (C.e i) (cut z x) :=
  dv_smooth (k := 2) (by norm_num; exact C.y_smooth x) i
lemma e_diff (i : J) (x : Sph) : DifferentiableAt ℝ (C.e i) (cut z x) :=
  (C.e_smooth i x).differentiableAt (by norm_num)
lemma b_smooth (i : J) (x : Sph) : ContDiffAt ℝ 2 (C.b i) (cut z x) :=
  (C.r_smooth x).smul (C.e_smooth i x)
lemma b_diff (i : J) (x : Sph) : DifferentiableAt ℝ (C.b i) (cut z x) :=
  (C.b_smooth i x).differentiableAt (by norm_num)
lemma r_pos (x : Sph) : 0 < C.r (cut z x) := by rw [r,y_eq]; exact M.positive _
lemma y_unit (x : Sph) : C.y (cut z x) ⬝ᵥ C.y (cut z x) = 1 := by rw [y_eq,pt_dot_self]
lemma grad_tan (x : Sph) : C.y (cut z x) ⬝ᵥ C.grad (cut z x) = 0 := by
  rw [grad,y_eq]
  exact M.tangent _
lemma e_eq (i : J) (x : Sph) :
    C.e i (cut z x) = fderiv ℝ C.F (pt x) (dir i (cut z x)) := by
  exact (dv_comp (u := Prod.snd) (p := cut z x) ((C.hF x).differentiableAt (by norm_num))
    differentiableAt_snd i).trans (congrArg _ (dv_coordinate i (cut z x)))
lemma e_tan (i : J) (x : Sph) : C.y (cut z x) ⬝ᵥ C.e i (cut z x) = 0 := by
  rw [y_eq,e_eq]
  exact sphere_derivative C.φ (fun y => (C.hF y).differentiableAt (by norm_num)) C.map x _
    (project_tan x _)
lemma b_tan (i : J) (x : Sph) : C.y (cut z x) ⬝ᵥ C.b i (cut z x) = 0 := by
  rw [b,dotProduct_smul,C.e_tan,smul_zero]
lemma dr (i : J) (x : Sph) :
    da i C.r (cut z x) = C.r (cut z x) * (C.grad (cut z x) ⬝ᵥ C.e i (cut z x)) := by
  have h := C.e_tan i x
  rw [C.y_eq] at h
  unfold r grad
  rw [da_comp (M.cR.differentiable (by norm_num) _) (C.y_diff x),C.y_eq]
  exact M.derivative _ _ h

/-- Radius times the differential, extended by zero on the radial direction. -/
def push (p : X) : V3 →ₗ[ℝ] V3 where
  toFun v := ∑ i, v i • C.b i p
  map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' s v := by simp [Finset.smul_sum,mul_smul]

lemma push_sum (p : X) (v : V3) : C.push p v = ∑ i, v i • C.b i p := rfl

lemma push_eq (x : Sph) (v : V3) :
    C.push (cut z x) v = C.r (cut z x) • fderiv ℝ C.F (pt x) (project (pt x) v) := by
  rw [push_sum,show project (pt x) v = ∑ i, v i • dir i (cut z x) from
    (dir_sum (cut z x) v).symm,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [b,e_eq,map_smul,smul_comm]

lemma push_dir (i : J) (x : Sph) : C.push (cut z x) (dir i (cut z x)) = C.b i (cut z x) := by
  rw [push_eq, project_eq (show pt x ⬝ᵥ dir i (cut z x) = 0 from project_tan x _), b,e_eq]

lemma push_radial (x : Sph) : C.push (cut z x) (pt x) = 0 := by
  rw [push_eq,project_self,map_zero,smul_zero]

lemma push_project (x : Sph) (v : V3) : C.push (cut z x) (project (pt x) v) =
    C.push (cut z x) v := by
  rw [project_apply,map_sub,map_smul,push_radial,smul_zero,sub_zero]

lemma push_tan (x : Sph) (v : V3) : C.y (cut z x) ⬝ᵥ C.push (cut z x) v = 0 := by
  rw [push_sum,dotProduct_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul,b_tan,smul_zero]

lemma push_pair (x : Sph) {u v : V3} (hu : pt x ⬝ᵥ u = 0) (hv : pt x ⬝ᵥ v = 0) :
    C.push (cut z x) u ⬝ᵥ C.push (cut z x) v =
      A.L ^ 2 / z ^ 2 * (u ⬝ᵥ A.Q (cut z x) *ᵥ v) := by
  rw [push_eq,push_eq,project_eq hu,project_eq hv,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,C.metric x u v hu hv,r,y_eq]
  ring

lemma push_injective (x : Sph) {u v : V3} (hu : pt x ⬝ᵥ u = 0) (hv : pt x ⬝ᵥ v = 0)
    (he : C.push (cut z x) u = C.push (cut z x) v) : u = v := by
  by_contra hne
  have ht : pt x ⬝ᵥ (u - v) = 0 := by rw [dotProduct_sub,hu,hv,sub_zero]
  have h := C.push_pair x ht ht
  rw [map_sub,he,sub_self,zero_dotProduct] at h
  have hL := A.length
  have hp := C.regular.positive
  exact (mul_pos (show 0 < A.L^2 / z^2 by positivity)
    (C.regular.posDef x _ (sub_ne_zero.mpr hne))).ne h

lemma push_surjective (x : Sph) {w : V3} (hw : C.y (cut z x) ⬝ᵥ w = 0) :
    ∃ v : V3, pt x ⬝ᵥ v = 0 ∧ C.push (cut z x) v = w := by
  rw [y_eq] at hw
  let y := C.φ x
  have hd := C.hG.differentiable (by norm_num)
  have hf : DifferentiableAt ℝ C.F (C.G (pt y)) := by
    rw [C.inv]
    exact (C.hF _).differentiableAt (by norm_num)
  have hi : C.G (pt y) = pt x := by rw [C.inv,show C.φ.symm y = x from C.φ.symm_apply_apply x]
  have ht : pt x ⬝ᵥ fderiv ℝ C.G (pt y) w = 0 := by
    have h := sphere_derivative C.φ.symm (fun q => hd (pt q)) C.inv y w hw
    rwa [show C.φ.symm y = x from C.φ.symm_apply_apply x] at h
  have he : fderiv ℝ C.F (pt x) (fderiv ℝ C.G (pt y) w) = w := by
    have h := sphere_identity y (hf.comp _ (hd _)) (fun q => by
      simp only [Function.comp_apply,C.inv,C.map,Homeomorph.apply_symm_apply]) w hw
    rw [(hf.hasFDerivAt.comp _ (hd _).hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,hi] at h
    exact h
  refine ⟨(C.r (cut z x))⁻¹ • fderiv ℝ C.G (pt y) w,?_,?_⟩
  · rw [dotProduct_smul,ht,smul_zero]
  · rw [map_smul,push_eq,project_eq ht,he,inv_smul_smul₀ (C.r_pos x).ne']

lemma push_ext (x : Sph) {v : V3} (hv : C.y (cut z x) ⬝ᵥ v = 0)
    (h : ∀ i, v ⬝ᵥ C.b i (cut z x) = 0) : v = 0 := by
  obtain ⟨w,_,hw⟩ := C.push_surjective x hv
  have he : v ⬝ᵥ C.push (cut z x) w = 0 := by
    rw [push_sum,dotProduct_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul,h,smul_zero]
  rw [hw] at he
  exact dotProduct_self_eq_zero.mp he

end Chart

end NullPenrose.Uniformization.FG
end
