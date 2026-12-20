module

public import NullPenrose.Restart.CornerStereoCover
public import NullPenrose.Restart.GaugePullback

/-!
# Smooth angular transitions on null product charts

The overlap maps preserve the two null parameters. Their pushforwards
give the same tangent vector in the ambient product.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Filter Topology Set Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN NullPenrose.Curvature Matrix

variable {i j k : Bool} {p : Spacetime}

def domain (i j : Bool) : Set Spacetime :=
  {p | (fromChart p).2.2 ∈ cover.overlap i j}

def Φ (i j : Bool) (p : Spacetime) : Spacetime :=
  toChart (cover.change i j (fromChart p))

theorem domain_open (i j : Bool) : IsOpen (domain i j) :=
  (cover.overlap_open i j).preimage fromChart.continuous.snd.snd

@[simp] theorem domain_mk (i j : Bool) (q : Slice) :
    toChart q ∈ domain i j ↔ q.2.2 ∈ cover.overlap i j := by
  simp [domain,from_to]

@[simp] theorem change_mk (i j : Bool) (q : Slice) :
    Φ i j (toChart q) = toChart (cover.change i j q) := by simp [Φ,from_to]

@[simp] theorem Φ_zero (i j : Bool) (q : Spacetime) : Φ i j q 0 = q 0 := rfl

@[simp] theorem Φ_one (i j : Bool) (q : Spacetime) : Φ i j q 1 = q 1 := rfl

theorem transition (i j : Bool) (p : Spacetime) :
    Φ i j p = RadialChart.coords (pole j) (RadialChart.chart (pole i) p) := by
  ext a
  fin_cases a <;> rfl

theorem in_patch (h : p ∈ domain i j) :
    RadialChart.chart (pole i) p ∈ RadialChart.patch (pole j) := h.2.1

theorem smooth (h : p ∈ domain i j) : ContDiffAt ℝ ∞ (Φ i j) p := by
  have hc := (RadialChart.coords_smooth (pole j)).contDiffAt
    ((RadialChart.patch_open (pole j)).mem_nhds (in_patch h))
  rw [show Φ i j = RadialChart.coords (pole j) ∘ RadialChart.chart (pole i)
    from funext (transition i j)]
  exact hc.comp p (RadialChart.chart_smooth (pole i)).contDiffAt

theorem maps_domain (h : p ∈ domain i j) : Φ i j p ∈ domain j i := by
  rw [Φ, domain_mk]
  let y := (cover.angle i).symm (fromChart p).2.2
  have hs : y ∈ (cover.angle j).source := h.2
  change cover.angle j y ∈ cover.overlap j i
  refine ⟨(cover.angle j).map_source hs, ?_⟩
  rw [mem_preimage,(cover.angle j).left_inv hs]
  exact (cover.angle i).map_target h.1

theorem same_event (h : p ∈ domain i j) :
    RadialChart.chart (pole j) (Φ i j p) = RadialChart.chart (pole i) p := by
  rw [transition]
  exact RadialChart.chart_coords (pole_sq j)
    (RadialChart.stereo_unit (pole_sq i) (p 2) (p 3)) (in_patch h)

theorem inverse (h : p ∈ domain i j) : Φ j i (Φ i j p) = p := by
  rw [transition j i, same_event h, RadialChart.coords_chart (pole_sq i)]

theorem compose (h : p ∈ domain i j) (k : Bool) :
    Φ j k (Φ i j p) = Φ i k p := by
  rw [transition j k,same_event h,transition i k]

theorem d_event (h : p ∈ domain i j) (v : Spacetime) :
    fderiv ℝ (RadialChart.chart (pole j)) (Φ i j p) (fderiv ℝ (Φ i j) p v) =
      fderiv ℝ (RadialChart.chart (pole i)) p v := by
  have he : RadialChart.chart (pole j) ∘ Φ i j =ᶠ[𝓝 p] RadialChart.chart (pole i) :=
    ((domain_open _ _).eventually_mem h).mono fun _ hq => same_event hq
  rw [← he.fderiv_eq (𝕜 := ℝ),fderiv_comp _
    ((RadialChart.chart_smooth _).differentiable (by simp) _)
    ((smooth h).differentiableAt (by simp)),ContinuousLinearMap.comp_apply]

theorem jacobian (h : p ∈ domain i j) (v : Spacetime) :
    jacMat (Φ i j) p *ᵥ v = fderiv ℝ (Φ i j) p v := by
  have he : v = ∑ a : Slot, v a • (Pi.single a 1 : Spacetime) := by
    ext b
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [he,map_sum]
  ext a
  simp only [mulVec,dotProduct,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => by
    rw [jacMat_apply_eq ((smooth h).differentiableAt (by simp)),mul_comm]

theorem jac_inverse (h : p ∈ domain i j) :
    jacMat (Φ j i) (Φ i j p) * jacMat (Φ i j) p = 1 := by
  have he : Φ j i ∘ Φ i j =ᶠ[𝓝 p] id :=
    ((domain_open _ _).eventually_mem h).mono fun _ hq => inverse hq
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((smooth (maps_domain h)).differentiableAt (by simp))
    ((smooth h).differentiableAt (by simp)),fderiv_id] at hd
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec,jacobian (maps_domain h),jacobian h,one_mulVec,
    ← ContinuousLinearMap.comp_apply,hd]
  rfl

theorem jac_det (h : p ∈ domain i j) : (jacMat (Φ i j) p).det ≠ 0 := by
  have hd := congrArg Matrix.det (jac_inverse h)
  rw [Matrix.det_mul,Matrix.det_one] at hd
  exact right_ne_zero_of_mul_eq_one hd

theorem jac_unit (h : p ∈ domain i j) : IsUnit (jacMat (Φ i j) p) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (jac_det h))

theorem smooth_change {q : Slice} (h : q.2.2 ∈ cover.overlap i j) :
    ContDiffAt ℝ ∞ (cover.change i j) q := by
  have hΦ := smooth ((domain_mk i j q).mpr h)
  have he : cover.change i j = fromChart ∘ Φ i j ∘ toChart := by
    funext q
    simp [change_mk,from_to]
  rw [he]
  exact fromChart.contDiff.contDiffAt.comp _ (hΦ.comp _ toChart.contDiff.contDiffAt)

theorem smooth_angular {x : Plane} (h : x ∈ cover.overlap i j) :
    ContDiffAt ℝ ∞ (fun y => cover.angle j ((cover.angle i).symm y)) x := by
  have he := smooth_change (q := (0,0,x)) h
  have hc : ContDiff ℝ ∞ (fun y : Plane => ((0:ℝ),(0:ℝ),y)) := by fun_prop
  exact (he.comp x hc.contDiffAt).snd.snd

end NullPenrose.Characteristic.Goursat.Chart.Stereo
