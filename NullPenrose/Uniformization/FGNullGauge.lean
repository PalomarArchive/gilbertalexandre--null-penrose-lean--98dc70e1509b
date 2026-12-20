module

public import NullPenrose.Uniformization.FGNormalBundle

/-!
# Angular boosts of the null pair

The computed FG one-form is the physical covariant normal derivative.
Variable null rescalings give the logarithmic connection law. The two
null expansions scale reciprocally, directly from first variation.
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

variable (A : Data)

lemma christoffel_scale : ∀ᶠ p in collar, ∀ (u v w : Cyl) (r s : ℝ),
    A.christoffel p u (r • v) (s • w) = r * s * A.christoffel p u v w := by
  filter_upwards [A.physical_deriv] with p h u v w r s
  have hs (d a b : Cyl) (α β : ℝ) :
      A.dphysical d p (α • a) (β • b) = α * (β * A.dphysical d p a b) := by
    refine (h d _ _).unique ?_
    apply (((h d a b).const_mul β).const_mul α).congr_of_eventuallyEq
    exact Eventually.of_forall fun _ => by dsimp only; rw [physical_scale_left,physical_scale]
  have h₁ (d a b : Cyl) (α : ℝ) :
      A.dphysical d p a (α • b) = α * A.dphysical d p a b := by
    simpa using hs d a b 1 α
  rw [christoffel,christoffel,dphysical_smul,dphysical_smul,hs,h₁,h₁]
  ring

lemma christoffel_sub : ∀ᶠ p in collar, ∀ u v w y,
    A.christoffel p u v (w - y) =
      A.christoffel p u v w - A.christoffel p u v y := by
  filter_upwards [A.physical_deriv] with p h u v w y
  have hs (d a : Cyl) :
      A.dphysical d p a (w - y) = A.dphysical d p a w - A.dphysical d p a y := by
    refine (h d _ _).unique ?_
    apply ((h d a w).sub (h d a y)).congr_of_eventuallyEq
    exact Eventually.of_forall fun _ => physical_diff _ _ _ _ _
  have hd : A.dphysical (w - y) p u v = A.dphysical w p u v - A.dphysical y p u v := by
    rw [sub_eq_add_neg,← neg_one_smul ℝ y,dphysical_add,dphysical_smul]
    ring
  simp only [christoffel,hs,hd]
  ring

lemma pairing_sub : ∀ᶠ p in collar, ∀ W v u w,
    A.pairing W p v (u - w) = A.pairing W p v u - A.pairing W p v w := by
  filter_upwards [A.christoffel_sub] with p h W v u w
  simp only [pairing, h, physical_diff]
  ring

lemma pairing_scale : ∀ᶠ p in collar, ∀ W v u r,
    A.pairing W p v (r • u) = r * A.pairing W p v u := by
  filter_upwards [A.christoffel_scale] with p h W v u r
  have hw : A.christoffel p (A.E p v) (W p) (r • u) =
      r * A.christoffel p (A.E p v) (W p) u := by
    simpa using h (A.E p v) (W p) u 1 r
  rw [pairing,pairing,hw,physical_scale,mul_add]

lemma N_radial (p : X) : A.N p = (-p.1 / A.L) • radialDir := by
  simp [N,outside,radialDir,Prod.smul_mk,neg_div]

lemma ell_first : ∀ᶠ p in collar, ∀ v : V3, p.2 ⬝ᵥ v = 0 →
    (fderiv ℝ A.ell p (0,v)).1 = 0 := by
  apply eventually_collar.mpr
  filter_upwards [eventually_collar.mp A.diff_ell] with z he x v hv
  have hs := (he x).hasFDerivAt.fst
  have h := tangent_derivative hs.differentiableAt (fun y => by
    simp [ell,U,N,timelike,frame,outside,cut]) (v := v) hv
  rw [hs.fderiv] at h
  exact h

lemma pairing_N : ∀ᶠ p in collar, ∀ v : V3, p.2 ⬝ᵥ v = 0 →
    A.pairing A.ell p v (A.N p) = -A.radialPair p v (A.U p) := by
  filter_upwards [A.ell_first,A.physical_deriv,A.pairing_scale] with p he hp hs v hv
  have hu : (A.U p).1 = 0 := by simp [U,timelike,frame]
  have h₀ : A.physical (A.atGraph p) (fderiv ℝ A.ell p (0,v)) radialDir = 0 := by
    simp [physical,metric,radialDir,he v hv]
  have h₁ : A.dphysical (A.E p v) p (A.ell p) radialDir = 0 := by
    simp [dphysical,dmetric,E,frame,radialDir]
  have h₂ : A.dphysical (A.ell p) p (A.E p v) radialDir = 0 := by
    simp [dphysical,dmetric,metric,E,frame,radialDir]
  have h₃ : A.dphysical radialDir p (A.E p v) (A.ell p) =
      A.dphysical radialDir p (A.E p v) (A.U p) := by
    apply (hp _ _ _).unique
    apply (hp radialDir (A.E p v) (A.U p)).congr_of_eventuallyEq
    refine Eventually.of_forall fun _ => ?_
    dsimp only
    rw [ell,physical_right,N_radial,physical_scale]
    simp [physical,metric,E,frame,radialDir]
  rw [N_radial, hs,pairing,h₀,christoffel,h₁,h₂,h₃,radialPair_eq _ _ _ _ hu]
  ring

/-- The physical normal connection of a normalized null pair, evaluated on
an angular tangent vector. -/
def normalForm (W Y : X → Cyl) (p : X) (v : V3) : ℝ :=
  -A.pairing W p v (Y p)

variable {A}

theorem normalForm_eq (hn : A.IsNull) : ∀ᶠ p in collar, ∀ v : V3,
    p.2 ⬝ᵥ v = 0 → A.normalForm A.ell A.inward p v = A.w p ⬝ᵥ v := by
  filter_upwards [A.pairing_N,A.pairing_scale,A.pairing_sub,null_parallel hn,
    w_geometric hn] with p hp hs hd he hw v hv
  have hi : A.inward p = (1/2 : ℝ) • A.ell p - A.N p := by
    rw [inward,ell]
    module
  rw [normalForm,hi,hd,hs,he v hv,hp v hv,dotProduct_comm,hw v hv]
  ring

/-- An arbitrary positive rescaling of the outgoing null vector shifts the
physical normal connection by d log σ. Only the values and first derivatives
of σ along the cut enter. -/
theorem normalForm_scale (hn : A.IsNull) : ∀ᶠ p in collar,
    ∀ (σ : Scalar), DifferentiableAt ℝ σ p → 0 < σ p → ∀ v : V3,
    p.2 ⬝ᵥ v = 0 → A.normalForm (σ • A.ell) (σ⁻¹ • A.inward) p v =
      A.w p ⬝ᵥ v + fderiv ℝ σ p (0,v) / σ p := by
  filter_upwards [normalForm_eq hn,A.diff_ell,A.christoffel_scale,null_frame hn]
    with p hm hd hc hu σ hσ hs v hv
  have ht := (hσ.hasFDerivAt.smul hd.hasFDerivAt).fderiv
  rw [← hm v hv,normalForm,normalForm,pairing,pairing,ht]
  simp only [_root_.add_apply,ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply, show (σ • A.ell) p = σ p • A.ell p from rfl,
    show (σ⁻¹ • A.inward) p = (σ p)⁻¹ • A.inward p from rfl]
  rw [hc,physical_left,physical_scale_left,physical_scale_left,physical_scale,
    physical_scale,hu.2.2.2.1]
  field_simp
  ring
lemma mean_rescaled (A : Data) : ∀ᶠ p in collar,
    ∀ (W : X → Cyl), DifferentiableAt ℝ W p →
    (∀ i, A.physical (A.atGraph p) (A.test i p) (W p) = 0) →
    ∀ (σ : Scalar), DifferentiableAt ℝ σ p → A.mean (σ • W) p = σ p * A.mean W p := by
  filter_upwards [A.second_eq,A.physical_symmetric] with p he hg W hw hp σ hs
  have hd (i : J) : dfield (σ • W) i p =
      σ p • dfield W i p + da i σ p • W p := by
    rw [dfield, (hs.hasFDerivAt.smul hw.hasFDerivAt).fderiv]
    rfl
  have h' (i : J) : A.physical (A.atGraph p) (W p) (A.test i p) = 0 :=
    (hg _ _).trans (hp i)
  have ht : A.second (σ • W) p = σ p • A.second W p := by
    ext i j
    rw [he _ (hs.smul hw), Matrix.smul_apply,smul_eq_mul,he _ hw,hd,hd,
      show (σ • W) p = σ p • W p from rfl,variation,variation,dphysical_smul,
      physical_right,physical_left,physical_scale,physical_scale,physical_scale_left,
      physical_scale_left,hp,h']
    ring
  rw [mean,mean,contract,contract,ht,mul_smul_comm,Matrix.trace_smul,smul_eq_mul]

lemma expansion_scale (hn : A.IsNull) : ∀ᶠ p in collar,
    ∀ (σ : Scalar), DifferentiableAt ℝ σ p → 0 < σ p →
      A.mean (σ • A.ell) p = σ p * A.theta p ∧
      A.mean (σ⁻¹ • A.inward) p = (σ p)⁻¹ * A.mean A.inward p := by
  filter_upwards [A.mean_rescaled,A.diff_ell,A.diff_inward,null_frame hn,A.mean_null]
    with p hs he hi hf hm σ hd hp
  rw [hs A.ell he (fun i => (hf.2.2.2.2 _).1) σ hd, hm.1,
    hs A.inward hi (fun i => (hf.2.2.2.2 _).2) σ⁻¹ (hd.inv hp.ne')]
  exact ⟨rfl,rfl⟩

end Data

end NullPenrose.Uniformization.FG
end
