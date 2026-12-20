module

public import NullPenrose.ShearedComplete.D3Differentiation

/-!
# Smooth dependence of a complete generator integral

Only the pure parameter derivatives enter the majorants.  Each order may use its
own integrable weight on the entire open ray.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.Tail

open Filter Topology MeasureTheory Set
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : E} {U : Set E} {f : E → ℝ → F}

private noncomputable def parameterJet (f : E → ℝ → F) (n : ℕ) (q : E) (t : ℝ) :=
  iteratedFDeriv ℝ n (fun y => f y t) q

private theorem parameterJet_smooth {t : ℝ}
    (h : ContDiffAt ℝ ∞ f.uncurry (p,t)) (n : ℕ) :
    ContDiffAt ℝ ∞ (parameterJet f n).uncurry (p,t) := by
  induction n with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ E F).symm
    exact L.toContinuousLinearEquiv.contDiff.contDiffAt.comp (p,t) h
  | succ n ih =>
    have h' : ContDiffAt ℝ ∞ (angular (parameterJet f n)).uncurry (p,t) :=
      angular_smooth (by simpa using ih)
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm
    exact L.toContinuousLinearEquiv.contDiff.contDiffAt.comp (p,t) h'

variable (hu : U ∈ 𝓝 p)
    (h : ∀ q ∈ U, ∀ t, 0 < t → ContDiffAt ℝ ∞ f.uncurry (q,t))
    (hB : ∀ n : ℕ, ∃ w : ℝ → ℝ, IntegrableOn w (Ioi 0) ∧
      ∀ q ∈ U, ∀ t, 0 < t → ‖iteratedFDeriv ℝ n (fun y => f y t) q‖ ≤ w t)

include hu h hB in
/-- Each pure parameter derivative is integrable as a multilinear-map-valued function. -/
theorem integrable_jet (n : ℕ) :
    IntegrableOn (fun t => iteratedFDeriv ℝ n (fun y => f y t) p) (Ioi 0) := by
  obtain ⟨w,hw,hb⟩ := hB n
  have hp := mem_of_mem_nhds hu
  exact integrable (f := parameterJet f n)
    (fun t ht => (parameterJet_smooth (h p hp t ht) n).continuousAt) hw (hb p hp)

include hu h hB in
private theorem parameterJet_derivative (n : ℕ) :
    HasFDerivAt (fun q => ∫ t in Ioi (0:ℝ), parameterJet f n q t)
      (∫ t in Ioi (0:ℝ), angular (parameterJet f n) p t) p := by
  obtain ⟨a,ha,ha'⟩ := hB n
  obtain ⟨b,hb,hb'⟩ := hB (n+1)
  apply derivative hu
    (fun q hq t ht => (parameterJet_smooth (h q hq t ht) n).of_le (by simp)) (ha.add hb)
  intro q hq t ht
  have A := ha' q hq t ht
  have B := hb' q hq t ht
  rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,LinearIsometryEquiv.norm_map] at B
  exact ⟨A.trans (le_add_of_nonneg_right ((norm_nonneg (angular (parameterJet f n) q t)).trans B)),
    B.trans (le_add_of_nonneg_left ((norm_nonneg (parameterJet f n q t)).trans A))⟩

include hu h hB in
/-- Differentiation through the improper integral in every order. -/
theorem iteratedFDeriv_integral [CompleteSpace F] (n : ℕ) :
    iteratedFDeriv ℝ n (fun q => ∫ t in Ioi (0:ℝ), f q t) p =
      ∫ t in Ioi (0:ℝ), iteratedFDeriv ℝ n (fun y => f y t) p := by
  induction n generalizing p with
  | zero =>
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.integral_comp_comm
      (μ := MeasureTheory.volume.restrict (Ioi 0)) (f p)).symm
  | succ n ih =>
    have he : iteratedFDeriv ℝ n (fun q => ∫ t in Ioi (0:ℝ), f q t) =ᶠ[𝓝 p]
        fun q => ∫ t in Ioi (0:ℝ), parameterJet f n q t :=
      eventually_of_mem (interior_mem_nhds.mpr hu) fun _ hq =>
        ih (mem_interior_iff_mem_nhds.mp hq)
    rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,he.fderiv_eq,
      (parameterJet_derivative hu h hB n).fderiv]
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm
    exact (L.toContinuousLinearEquiv.integral_comp_comm (μ := MeasureTheory.volume.restrict (Ioi 0))
      (angular (parameterJet f n) p)).symm

include hu h hB in
/-- A complete generator integral with locally dominated parameter jets is smooth. -/
theorem smooth_all [CompleteSpace F] : ContDiffAt ℝ ∞ (fun q => ∫ t in Ioi (0:ℝ), f q t) p := by
  let G (q : E) := ∫ t in Ioi (0:ℝ), f q t
  have hd (n : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ n G (interior U)) (interior U) := by
    have hd' : DifferentiableOn ℝ (fun q => ∫ t in Ioi (0:ℝ), parameterJet f n q t) (interior U) :=
      fun _ hq =>
        (parameterJet_derivative (mem_interior_iff_mem_nhds.mp hq) h hB n).differentiableAt
          |>.differentiableWithinAt
    exact hd'.congr fun _ hq => (iteratedFDerivWithin_of_isOpen n isOpen_interior hq).trans
      (iteratedFDeriv_integral (mem_interior_iff_mem_nhds.mp hq) h hB n)
  have hs : ContDiffOn ℝ ∞ G (interior U) :=
    (contDiffOn_iff_continuousOn_differentiableOn isOpen_interior.uniqueDiffOn).mpr
      ⟨fun n _ => (hd n).continuousOn, fun n _ => hd n⟩
  exact hs.contDiffAt (interior_mem_nhds.mpr hu)

end NullPenrose.ShearedFit.RN.Tail
