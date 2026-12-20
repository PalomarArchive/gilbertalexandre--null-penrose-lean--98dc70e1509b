module

public import NullPenrose.Uniformization.FGTimelike

/-!
# Physical normal-bundle pairing

Differentiate the physical metric with both vector arguments moving and
evaluate the lowered Christoffel connection on the graph. Nullity forces
the derivative of the outgoing null normal to pair to zero with itself,
as required for the normal connection under rescaling.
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

lemma tangent_derivative {z : ℝ} {x : Sph} {f : Scalar}
    (h : DifferentiableAt ℝ f (cut z x)) (he : ∀ y, f (cut z y) = f (cut z x))
    {v : V3} (hv : pt x ⬝ᵥ v = 0) :
    fderiv ℝ f (cut z x) (0,v) = 0 := by
  have ht : (cut z x).2 ⬝ᵥ v = 0 := hv
  rw [← da_dot ht, show (fun i => da i f (cut z x)) = 0
    from funext (da_const_on_sphere h he), zero_dotProduct]

variable (A : Data)

lemma physical_symmetric : ∀ᶠ p in collar, ∀ u v,
    A.physical (A.atGraph p) u v = A.physical (A.atGraph p) v u := by
  apply forall_sky
  intro z x u v
  have hs : (A.gaa (A.atGraph (cut z x))).IsSymm :=
    (show IsSymm (1 : Mat) from transpose_one).smul _ |>.add ((A.symm z _ x).smul _)
  have h (M : Mat) (hm : M.IsSymm) (a b : V3) : a ⬝ᵥ M *ᵥ b = b ⬝ᵥ M *ᵥ a := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hm.eq, dotProduct_comm]
  unfold physical metric
  rw [h _ hs]
  ring

lemma diff_ell : ∀ᶠ p in collar, DifferentiableAt ℝ A.ell p := by
  filter_upwards [A.diff_N,A.smooth_U.differentiable] with p hn ht
  exact (ht.add hn)

lemma diff_inward : ∀ᶠ p in collar, DifferentiableAt ℝ A.inward p := by
  filter_upwards [A.diff_N,A.smooth_U.differentiable] with p hn ht
  exact (ht.sub hn).const_smul (1/2 : ℝ)

def evaluation (z : Cyl × Cyl × Cyl) : ℝ := A.physical z.1 z.2.1 z.2.2

lemma evaluation_diff : ∀ᶠ p in collar, ∀ u v : Cyl,
    DifferentiableAt ℝ A.evaluation (A.atGraph p,u,v) := by
  have hta := eventually_all.mpr fun i => A.cylinder_diff (A.gta_regular i)
  have haa := eventually_all.mpr fun i =>
    eventually_all.mpr fun j => A.cylinder_diff (A.gaa_regular i j)
  filter_upwards [A.cylinder_diff A.gtt_regular,hta,haa,collar_pos] with p ht hm ha hp u v
  let w := (A.atGraph p,u,v)
  have hgt : DifferentiableAt ℝ (fun z : Cyl × Cyl × Cyl => A.gtt z.1) w :=
    ht.comp w (f := Prod.fst) differentiableAt_fst
  have hgm (i : J) : DifferentiableAt ℝ (fun z : Cyl × Cyl × Cyl => A.gta z.1 i) w :=
    (hm i).comp w (f := Prod.fst) differentiableAt_fst
  have hga (i j : J) : DifferentiableAt ℝ (fun z : Cyl × Cyl × Cyl => A.gaa z.1 i j) w :=
    (ha i j).comp w (f := Prod.fst) differentiableAt_fst
  change DifferentiableAt ℝ _ w
  have hw : w.1.1 ≠ 0 := hp.ne'
  unfold evaluation physical metric dotProduct Matrix.mulVec
  simp only [dotProduct]
  fun_prop (disch := positivity)

lemma evaluation_deriv : ∀ᶠ p in collar, ∀ d u v a b : Cyl,
    fderiv ℝ A.evaluation (A.atGraph p,u,v) (d,a,b) = A.dphysical d p u v +
      A.physical (A.atGraph p) u b + A.physical (A.atGraph p) a v := by
  filter_upwards [A.evaluation_diff,A.moving_deriv] with p hg hm d u v a b
  let c := (A.atGraph p,u,v)
  let F (t : ℝ) := c + t • (d,a,b)
  have hf : HasDerivAt F (d,a,b) 0 := by
    simpa [F] using ((hasDerivAt_id' (0:ℝ)).smul_const (d,a,b)).const_add c
  have he : F 0 = c := by simp [F]
  have h := (hg u v).hasFDerivAt
  change HasFDerivAt _ _ c at h
  rw [← he] at h
  have hd := h.comp_hasDerivAt 0 hf
  exact hd.unique (hm d u v a b)

lemma graph_diff : ∀ᶠ p in collar, DifferentiableAt ℝ A.atGraph p :=
  collar_of_near fun x => (((A.atGraph_smooth x).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually
    (by simp)).mono fun _ hp => hp.differentiableAt one_ne_zero

lemma graph_velocity : ∀ᶠ p in collar, ∀ v : V3, p.2 ⬝ᵥ v = 0 →
    fderiv ℝ A.atGraph p (0,v) = A.E p v := by
  filter_upwards [A.graph.differentiable] with p hp v hv
  rw [← A.liftGraph_eq_fderiv hp (show p.2 ⬝ᵥ ((0,v) : X).2 = 0 from hv)]
  simp [liftGraph, E, frame]

/-- The covariant derivative of a vector along a tangent direction, paired
with another ambient vector using the physical metric. -/
def pairing (W : X → Cyl) (p : X) (v : V3) (Y : Cyl) : ℝ :=
  A.physical (A.atGraph p) (fderiv ℝ W p (0,v)) Y +
  A.christoffel p (A.E p v) (W p) Y

variable {A}

lemma null_parallel (hn : A.IsNull) : ∀ᶠ p in collar, ∀ v : V3,
    p.2 ⬝ᵥ v = 0 → A.pairing A.ell p v (A.ell p) = 0 := by
  apply eventually_collar.mpr
  have hn' := eventually_collar.mp (null_frame hn)
  have h := eventually_collar.mp (A.diff_ell.and (A.graph_diff.and (A.graph_velocity.and
    (A.evaluation_diff.and (A.evaluation_deriv.and A.physical_symmetric)))))
  filter_upwards [hn',h] with z hz hs x v hv
  obtain ⟨he,hg,ht,hd,hm,hy⟩ := hs x
  let p := cut z x
  let F (p : X) := (A.atGraph p,A.ell p,A.ell p)
  have hf := hg.hasFDerivAt.prodMk (he.hasFDerivAt.prodMk he.hasFDerivAt)
  have hg' := (hd (A.ell p) (A.ell p)).hasFDerivAt.comp p (f := F) hf
  have hu := tangent_derivative hg'.differentiableAt
    (fun y => (hz y).2.1.trans (hz x).2.1.symm) hv
  rw [hg'.fderiv] at hu
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, p,
    ht v hv, hm] at hu
  rw [hy] at hu
  rw [pairing,christoffel]
  linarith

end Data

end NullPenrose.Uniformization.FG
end
