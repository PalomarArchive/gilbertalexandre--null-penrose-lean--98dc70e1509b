module

public import NullPenrose.Uniformization.HalfUniformization

/-!
# Higher differentiability of the spherical coordinate change

The radial first jet in the inverse function theorem is the derivative
of the actual displacement. Recovering its angular columns gives one
more derivative of the map, and local inversion gives the same order
for the inverse ambient map.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sky

noncomputable section

open Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder CK
open SphericalExp GeometricPullback

variable {α : Exponent} [S : FunctionScale α]

lemma field_column (e : E) (i : Fin 3) :
    Angular.extend (fun x => field e (pt x) i) = (coord i) ∘ field e ∘ ofLpL := by
  funext p
  rw [Angular.extend, field, extension_pt]
  rfl

lemma partial_field (e : E) (i j : Fin 3) (x : Sph) :
    Angular.partialD (fun y => field e (pt y) i) j x =
      fderiv ℝ (field e) (pt x) (basis j) i := by
  have h := ((field_regular e).c1 x).differentiableAt one_ne_zero
  have h₁ := (coord i).hasFDerivAt.comp (x:Fit.E3)
    (h.hasFDerivAt.comp (x:Fit.E3) ofLpL.hasFDerivAt)
  rw [Angular.partialD, field_column]
  erw [h₁.fderiv]
  rfl

lemma field_c1_radial (e : E) (i : Fin 3) :
    ContDiffOn ℝ 1 (Angular.extend (fun x => field e (pt x) i)) {x | x ≠ 0} := by
  intro p hp
  have hc := (field_regular e).c1 (radE p)
  have hn : ContDiffAt ℝ 1 nrmE p := contDiffAt_nrmE hp
  have hv : ContDiffAt ℝ 1 (field e) (ofLpL (nrmE p)) := by
    rw [← radE_coe hp]
    exact hc
  have h := (coord i).contDiff.contDiffAt.comp p
    (hv.comp p (ofLpL.contDiff.contDiffAt.comp p hn))
  apply ContDiffAt.contDiffWithinAt
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne_zero.mem_nhds hp] with q hq
  simp only [Angular.extend, Function.comp_apply, ← radE_coe hq]
  rfl

/-- The angular field has one more derivative than the metric. -/
lemma field_extra (e : E) {k : ℕ} {r : ℝ} (i : Fin 3)
    (hv : Classic α k r (fun x => field e (pt x) i))
    (hd : ∀ j, Classic α k r (fun x => fderiv ℝ (field e) (pt x) (basis j) i)) :
    Classic α (k+1) r (fun x => field e (pt x) i) := by
  rw [Classic]
  refine ⟨hv, field_c1_radial e i, fun j => ?_⟩
  rw [funext (partial_field e i j)]
  exact hd j

variable {k : ℕ} (up : ∀ {r : ℝ} {v : Scalar}, ‖v‖ ≤ r → Classic α k r v)

include up

theorem field_order (e : E) (i : Fin 3) :
    Classic α (k+1) ‖e‖ (fun x => field e (pt x) i) := by
  have hn : ‖e.2.val‖ ≤ ‖e‖ := norm_snd_le e
  apply field_extra
  · simp_rw [field, extension_pt]
    exact up ((norm_le_pi_norm e.2.val.1 i).trans ((norm_fst_le _).trans hn))
  · intro j
    simp_rw [field_der, mat_basis]
    exact up ((norm_le_pi_norm e.2.val.2 (j,i)).trans ((norm_snd_le _).trans hn))

lemma field_smooth_at (e : E) {p : V3} (hp : p ∈ shell) :
    ContDiffAt ℝ (k+1 : ℕ) (field e) p := by
  refine contDiffAt_pi.mpr fun i => ?_
  have hc := ((field_order up e i).contDiff.contDiffAt
    (isOpen_ne_zero.mem_nhds (shell_ne hp))).comp p lift.contDiff.contDiffAt
  rw [field_column] at hc
  exact hc

lemma ambient_order (e : E) : ContDiff ℝ (k+1 : ℕ) (ambient e) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ shell
  · have h := recipe_at (z := (p, field e p)) hp (k+1 : ℕ)
    exact h.comp p (contDiffAt_id.prodMk (field_smooth_at up e hp))
  · exact contDiffAt_id.congr_of_eventuallyEq (ambient_near hp e)

lemma map_order (e : E) (x : Sph) : ContDiffAt ℝ (k+1 : ℕ) (changeSky e) (pt x) := by
  have he : changeSky e = fun p => skyExp (p, field e p) :=
    funext fun _ => (skyExp_real _ _).symm
  rw [he]
  exact contDiff_skyExp.contDiffAt.comp _
    (contDiffAt_id.prodMk (field_smooth_at up e (shell_pt x)))

theorem eventually_classic :
    ∀ᶠ e in 𝓝 (0 : E), PositiveDiffeo (changeSky e) (k+1 : ℕ) := by
  filter_upwards [eventually_small_derivative, eventually_positive] with e he hp
  obtain ⟨g, hg, hc⟩ := global_inverse (ambient_order up e) he (by simp)
  have hn : ∀ u, ‖lift (g u)‖ = ‖lift u‖ := by rw [hg]; exact ambient_norm e
  refine ⟨map_order up e, hp, restrictSky g hn, g.symm, hc, fun x => ?_, fun _ => rfl⟩
  change g (pt x) = _
  rw [hg, ambient_pt]

end

end NullPenrose.Uniformization.Sky
