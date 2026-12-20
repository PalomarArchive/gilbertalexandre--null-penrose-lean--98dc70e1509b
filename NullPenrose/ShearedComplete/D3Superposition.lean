module

public import NullPenrose.ShearedComplete.D3JointMoments

/-!
# Differentiating a pointwise kernel in the uniform norm

A continuously differentiable kernel induces a
continuously Fréchet differentiable map of continuous fields on a compact
space.  The estimate is uniform in the base point of the field, and the
formula for the derivative is pointwise.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.Superposition

open Filter Topology MeasureTheory Set
open scoped ContDiff

open Function Metric

noncomputable section

variable {S E F : Type*} [TopologicalSpace S] [CompactSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set E} {p : E}

omit [CompactSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A function on the ambient Banach space realizing a given pointwise
field throughout its regularity domain. -/
theorem realize {f : E → S → F} (hs : ∀ p ∈ U, Continuous (f p)) :
    ∃ P : E → C(S,F), ∀ p ∈ U, ∀ x, P p x = f p x := by
  let G (u : U) : C(S,F) := ⟨f u,hs u u.property⟩
  refine ⟨extend ((↑) : U → E) G 0,fun p hp x => ?_⟩
  exact congrArg (fun h : C(S,F) => h x) (Subtype.val_injective.extend_apply G 0 ⟨p,hp⟩)

/-- A continuous field of linear maps gives a bounded operator into the
continuous fields, with its norm controlled by the supremum norm. -/
def assemble : C(S,E →L[ℝ] F) →L[ℝ] C(S,E) →L[ℝ] C(S,F) := by
  let L (d : C(S,E →L[ℝ] F)) : C(S,E) →ₗ[ℝ] C(S,F) :=
    { toFun := fun v => ⟨fun x => d x (v x),d.continuous.clm_apply v.continuous⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let B : C(S,E →L[ℝ] F) →ₗ[ℝ] C(S,E) →ₗ[ℝ] C(S,F) :=
    { toFun := L
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  refine LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := C(S,E →L[ℝ] F)) (F := C(S,E)) (G := C(S,F))
    (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ) B 1 fun d v => ?_
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  exact ((d x).le_opNorm (v x)).trans (mul_le_mul (d.norm_coe_le_norm x)
    (v.norm_coe_le_norm x) (norm_nonneg (v x)) (norm_nonneg d))

variable {p : C(S,E)} {U : Set C(S,E)}

theorem hasFDerivAt {P : C(S,E) → C(S,F)} {D : C(S,E) → C(S,E →L[ℝ] F)}
    (h : ∀ᶠ y in 𝓝 p, ∀ x, HasFDerivAt (fun z => P z x)
      ((D y x).comp (ContinuousMap.evalCLM ℝ x)) y)
    (hc : ContinuousAt D p) : HasFDerivAt P (assemble (D p)) p := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp
    (inter_mem h (hc (ball_mem_nhds (D p) hε)))
  filter_upwards [ball_mem_nhds p hr] with y hy
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  refine (convex_ball p r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (C := ε) (f := fun z => P z x) (f' := fun z => (D z x).comp (ContinuousMap.evalCLM ℝ x))
    (φ := (D p x).comp (ContinuousMap.evalCLM ℝ x))
    (fun _ hz => ((hB hz).1 x).hasFDerivWithinAt) ?_ (mem_ball_self hr) hy
  intro z hz
  have hd := ((D z - D p).norm_coe_le_norm x).trans
    ((dist_eq_norm _ _).symm.trans_le (le_of_lt (hB hz).2))
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
  exact (((D z - D p) x).le_opNorm (v x)).trans
    (mul_le_mul hd (v.norm_coe_le_norm x) (norm_nonneg _) hε.le)

theorem contDiffOn_one {P : C(S,E) → C(S,F)} {d : C(S,E) → S → E →L[ℝ] F}
    (ho : IsOpen U) (hd : ∀ y ∈ U, ∀ x, HasFDerivAt (fun z => P z x) ((d y x).comp (ContinuousMap.evalCLM ℝ x)) y)
    (hc : ∀ y ∈ U, ∀ x, ContinuousAt d.uncurry (y,x)) :
    ContDiffOn ℝ 1 P U ∧ ∀ y ∈ U, ∀ v x, fderiv ℝ P y v x = d y x (v x) := by
  obtain ⟨D,hD⟩ := realize (f := d) (U := U) fun y hy =>
    continuous_iff_continuousAt.mpr fun x =>
      (hc y hy x).comp (f := fun x => (y,x)) (continuousAt_const.prodMk continuousAt_id)
  have hcD : ContinuousOn D U := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply ContinuousMap.continuous_of_continuous_uncurry
    have h : Continuous (fun p : U × S => d p.1 p.2) := by
      apply continuous_iff_continuousAt.mpr
      intro p
      exact (hc _ p.1.property p.2).comp (f := fun q : U × S => (q.1.val,q.2))
        ((continuousAt_subtype_val.comp continuousAt_fst).prodMk continuousAt_snd)
    exact h.congr fun p => (hD _ p.1.property p.2).symm
  have hF (y) (hy : y ∈ U) : HasFDerivAt P (assemble (D y)) y := by
    refine hasFDerivAt ?_ (hcD.continuousAt (ho.mem_nhds hy))
    filter_upwards [ho.mem_nhds hy] with z hz x
    rw [hD _ hz x]
    exact hd _ hz x
  constructor
  · rw [← zero_add (1 : ℕ∞ω),contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun y hy => (hF y hy).differentiableAt.differentiableWithinAt,
      by simp,contDiffOn_zero.mpr ?_⟩
    exact (assemble.continuous.comp_continuousOn hcD).congr fun y hy => (hF y hy).fderiv
  intro y hy v x
  rw [(hF y hy).fderiv]
  exact congrArg (fun L : E →L[ℝ] F => L (v x)) (hD y hy x)

/-- Superposition on the open set of fields whose image lies in `V`.
Only values on that open set enter the derivative formula. -/
theorem superpose [T2Space S] {V : Set E} {g : E → F}
    (ho : IsOpen V) (hg : ∀ y ∈ V, ContDiffAt ℝ 1 g y) :
    ∃ P : C(S,E) → C(S,F),
      ContDiffOn ℝ 1 P {y | range y ⊆ V} ∧
      ∀ y : C(S,E), range y ⊆ V → (∀ x, P y x = g (y x)) ∧
        ∀ v x, fderiv ℝ P y v x = fderiv ℝ g (y x) (v x) := by
  let U := {y : C(S,E) | range y ⊆ V}
  have hU : IsOpen U := ContinuousMap.isOpen_setOfPred_range_subset ho
  obtain ⟨P,hP⟩ := realize (f := fun y : C(S,E) => fun x => g (y x)) (U := U) fun y hy =>
    continuous_iff_continuousAt.mpr fun x =>
      (hg _ (hy (mem_range_self x))).continuousAt.comp y.continuous.continuousAt
  let d (y : C(S,E)) (x : S) := fderiv ℝ g (y x)
  have hd (y) (hy : y ∈ U) (x : S) :
      HasFDerivAt (fun z => P z x) ((d y x).comp (ContinuousMap.evalCLM ℝ x)) y := by
    have h := ((hg _ (hy (mem_range_self x))).differentiableAt one_ne_zero).hasFDerivAt
    refine (h.comp y (ContinuousMap.evalCLM ℝ x).hasFDerivAt).congr_of_eventuallyEq ?_
    exact eventually_of_mem (hU.mem_nhds hy) fun z hz => hP z hz x
  have hc (y) (hy : y ∈ U) (x : S) : ContinuousAt d.uncurry (y,x) :=
    ((hg _ (hy (mem_range_self x))).continuousAt_fderiv one_ne_zero).comp
      (f := fun w : C(S,E) × S => w.1 w.2) (continuousAt_fst.eval continuousAt_snd)
  obtain ⟨h₁,h₂⟩ := contDiffOn_one hU hd hc
  exact ⟨P,h₁,fun y hy => ⟨hP _ hy,h₂ _ hy⟩⟩

end

end NullPenrose.ShearedFit.RN.Superposition
