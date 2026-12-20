module

public import NullPenrose.Restart.CornerVolterra

/-!
# Global smooth parameter-dependent affine transport on a characteristic leg
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

namespace Transport

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Parametrization of an arbitrary oriented interval by the unit interval. -/
def stretch (f : ℝ × E → F) (z : (ℝ × E) × ℝ) := z.1.1 • f (z.1.1 * z.2, z.1.2)

omit [NormedSpace ℝ E] in
theorem stretch_continuous {f : ℝ × E → F} (h : Continuous f) : Continuous (stretch f) := by
  unfold stretch
  fun_prop

theorem stretch_smooth {f : ℝ × E → F} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (stretch f) := by
  unfold stretch
  fun_prop

theorem change_scale (g : ℝ → F) (s t : ℝ) :
    (∫ u in (0:ℝ)..s*t, g u) = ∫ u in (0:ℝ)..t, s • g (s * u) := by
  rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left, mul_zero]

theorem sub_mem (t : unitInterval) {s : ℝ} (h : s ∈ uIcc 0 t.val) : s ∈ unitInterval := by
  rw [uIcc_of_le t.2.1] at h
  exact ⟨h.1, h.2.trans t.2.2⟩

theorem clip_coe {s : ℝ} (h : s ∈ unitInterval) : (clip s).val = s := by
  rw [clip_eq h]

variable [CompleteSpace F]
    {A : ℝ × E → F →L[ℝ] F} {B : ℝ × E → F}
    (hA : Continuous A) (hB : Continuous B)

section

omit [NormedSpace ℝ E]

def profile (y : F) (p : ℝ × E) : Paths F :=
  resolvent (family (stretch_continuous hA) p)
    (ContinuousMap.const unitInterval y + primitive (family (stretch_continuous hB) p))

theorem profile_iff (y : F) (v : ℝ) (x : E) (Y : Paths F) :
    Y = profile hA hB y (v,x) ↔ ∀ t : unitInterval,
      Y t = y + ∫ s in (0:ℝ)..t.val, v • (A (v*s,x) (Y (clip s)) + B (v*s,x)) := by
  rw [profile, resolvent_iff, ContinuousMap.ext_iff]
  refine forall_congr' fun t => ?_
  let M := multiply (family (stretch_continuous hA) (v,x)) Y
  let N := family (stretch_continuous hB) (v,x)
  change (Y t = y + (∫ s in (0:ℝ)..t.val, N (clip s)) +
    (∫ s in (0:ℝ)..t.val, M (clip s))) ↔ _
  rw [add_assoc, add_comm (∫ s in (0:ℝ)..t.val, N (clip s)),
    ← intervalIntegral.integral_add ((path_continuous M).intervalIntegrable _ _)
      ((path_continuous N).intervalIntegrable _ _)]
  suffices (∫ s in (0:ℝ)..t.val, M (clip s) + N (clip s)) =
      ∫ s in (0:ℝ)..t.val, v • (A (v*s,x) (Y (clip s)) + B (v*s,x)) by rw [this]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  change v • A (v * (clip s).val,x) (Y (clip s)) + v • B (v * (clip s).val,x) = _
  rw [clip_coe (sub_mem t hs), smul_add]

theorem profile_eq (y : F) (v : ℝ) (x : E) (t : unitInterval) :
    profile hA hB y (v,x) t = y + ∫ s in (0:ℝ)..t.val, v •
      (A (v*s,x) (profile hA hB y (v,x) (clip s)) + B (v*s,x)) :=
  (profile_iff hA hB y v x _).mp rfl t

theorem profile_rescale (y : F) (v : ℝ) (x : E) (s t : unitInterval) :
    profile hA hB y (v,x) (s*t) = profile hA hB y (v*s.val,x) t := by
  let Y : Paths F := ⟨fun u => profile hA hB y (v,x) (s*u), by fun_prop⟩
  suffices Y = profile hA hB y (v*s.val,x) by exact DFunLike.congr_fun this t
  rw [profile_iff]
  intro r
  change profile hA hB y (v,x) (s*r) = _
  rw [profile_eq]
  congr 1
  rw [show (s*r).val = s.val*r.val by rfl, change_scale]
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  have h := sub_mem r hu
  have he : clip (s.val*u) = s * clip u := by
    apply Subtype.ext
    rw [clip_coe (unitInterval.mul_mem s.2 h)]
    change _ = s.val * (clip u).val
    rw [clip_coe h]
  rw [he, smul_smul, mul_comm s.val v, mul_assoc v]
  rfl

def endpoint (y : F) (p : ℝ × E) := profile hA hB y p 1

theorem endpoint_eq (y : F) (v : ℝ) (x : E) :
    endpoint hA hB y (v,x) =
      y + ∫ s in (0:ℝ)..v, A (s,x) (endpoint hA hB y (s,x)) + B (s,x) := by
  have h : (∫ s in (0:ℝ)..v, A (s,x) (endpoint hA hB y (s,x)) + B (s,x)) =
      ∫ s in (0:ℝ)..(1:unitInterval).val,
        v • (A (v*s,x) (endpoint hA hB y (v*s,x)) + B (v*s,x)) :=
    by simpa only [show (1:unitInterval).val = 1 by rfl, mul_one] using
      change_scale (fun s => A (s,x) (endpoint hA hB y (s,x)) + B (s,x)) v (1:ℝ)
  rw [h, endpoint, profile_eq]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  have he := profile_rescale hA hB y v x (clip u) 1
  rw [mul_one, clip_coe (sub_mem 1 hu)] at he
  dsimp only [endpoint]
  rw [he]

end

theorem endpoint_smooth (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    {Y : E → F} (hy : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (fun p : ℝ × E => endpoint ha.continuous hb.continuous (Y p.2) p) := by
  have hc : ContDiff ℝ ∞ (fun p : ℝ × E => ContinuousMap.const unitInterval (Y p.2)) :=
    family_smooth (f := fun z : (ℝ × E) × ℝ => Y z.1.2) (by fun_prop)
  have hr := resolvent_smooth.comp (family_smooth (stretch_smooth ha))
  have hf := (primitive (F := F)).contDiff.comp (family_smooth (stretch_smooth hb))
  exact (ContinuousMap.evalCLM ℝ (M := F) (1:unitInterval)).contDiff.comp
    (hr.clm_apply (hc.add hf))

/-- Solve a smooth family of nonautonomous linear systems in both directions
from the corner. The matrices need not commute, and no growth hypothesis is
imposed on the coefficients or initial data. -/
theorem solve (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    {Y : E → F} (hy : ContDiff ℝ ∞ Y) :
    ∃ U : ℝ × E → F, ContDiff ℝ ∞ U ∧ (∀ x, U (0,x) = Y x) ∧
      ∀ v x, HasDerivAt (fun s => U (s,x)) (A (v,x) (U (v,x)) + B (v,x)) v := by
  let U := fun p : ℝ × E => endpoint ha.continuous hb.continuous (Y p.2) p
  have hs : ContDiff ℝ ∞ U := endpoint_smooth ha hb hy
  have he (x : E) : (fun s => U (s,x)) =
      fun v => Y x + ∫ s in (0:ℝ)..v, A (s,x) (U (s,x)) + B (s,x) :=
    funext fun v => endpoint_eq ha.continuous hb.continuous (Y x) v x
  refine ⟨U, hs, fun x => ?_, fun v x => ?_⟩
  · simpa using congrFun (he x) 0
  · have hc : Continuous fun s => A (s,x) (U (s,x)) + B (s,x) := by fun_prop
    rw [he x]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 v)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (Y x)

omit [NormedSpace ℝ E] in
/-- Uniqueness holds among all pointwise differentiable solutions, independently
of their regularity in the angular parameter. -/
theorem eq_endpoint (x : E) {U : ℝ → F}
    (hu : ∀ v, HasDerivAt U (A (v,x) (U v) + B (v,x)) v) (v : ℝ) :
    U v = endpoint hA hB (U 0) (v,x) := by
  have h : Continuous U := continuous_iff_continuousAt.mpr fun s => (hu s).continuousAt
  let W : Paths F := ⟨fun s => U (v*s.val), by fun_prop⟩
  have hw : W = profile hA hB (U 0) (v,x) := by
    rw [profile_iff]
    intro t
    have hc : Continuous fun s => A (s,x) (U s) + B (s,x) := by fun_prop
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hu s)
      (hc.intervalIntegrable 0 (v*t.val))
    rw [change_scale] at he
    rw [add_comm, ← sub_eq_iff_eq_add]
    change U (v*t.val) - U 0 = _
    rw [← he]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only [W, ContinuousMap.coe_mk]
    rw [clip_coe (sub_mem t hs)]
  have he : U (v*1) = endpoint hA hB (U 0) (v,x) := DFunLike.congr_fun hw 1
  rwa [mul_one] at he

end Transport

end

end NullPenrose.Characteristic.Goursat
