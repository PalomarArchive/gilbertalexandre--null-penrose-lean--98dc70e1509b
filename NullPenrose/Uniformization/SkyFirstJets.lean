module

public import NullPenrose.Uniformization.SkyAlgebra

/-!
# The Banach domain of the geometric uniformization map

Encode a tangent field by its three values and the nine components
of the derivative of its radial extension. The compatibility condition
is a genuine Fréchet derivative on a fixed open annulus. It is closed
because norm convergence gives uniform convergence of the derivatives
on that annulus. Every ambient `C¹` tangent field with Hölder first
derivatives on the sky has such a representative.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sky

noncomputable section

variable {α : Exponent} [S : FunctionScale α]

open MeasureTheory Filter Topology Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder CK

abbrev Raw := V × M

def extension (v : V) (p : V3) := value (pole p) v

def extensionD (D : M) (p : V3) : End3 := (mat D (pole p)).comp (fderiv ℝ radial p)

@[simp] lemma extension_pt (v : V) (x : Sph) : extension v (pt x) = value x v := by
  rw [extension, pole_pt]

lemma extensionD_cont (D : M) : ContinuousOn (extensionD D) shell := by
  have hp : ContinuousOn pole shell := fun _ hv => (pole_cont (shell_ne hv)).continuousWithinAt
  exact ((mat_cont D).comp_continuousOn hp).clm_comp shell_cont_der

lemma extensionD_limit {D : M} {u : ℕ → M} (h : Tendsto u atTop (𝓝 D)) :
    TendstoUniformlyOn (fun n => extensionD (u n)) (extensionD D) atTop shell := by
  obtain ⟨B, hB, hb⟩ := shell_bound
  have ht : Tendsto (fun n => 3 * ‖u n - D‖ * B) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp h).const_mul 3).mul_const B
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn p hp
  rw [dist_comm, dist_eq_norm, extensionD, extensionD, ← ContinuousLinearMap.sub_comp, ← mat_sub]
  exact lt_of_le_of_lt ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (mat_norm _ _) (hb _ hp) (norm_nonneg _) (by positivity))) hn

/-- The tangent condition, radial normalization of the derivative, six
orthogonality equations and first-jet compatibility. -/
structure IsJet (r : Raw) : Prop where
  tan : ∀ x, pt x ⬝ᵥ value x r.1 = 0
  normal : ∀ x, mat r.2 x (pt x) = 0
  gauge : ∀ ω w, test ω w r.1 = 0
  diff : ∀ p ∈ shell, HasFDerivAt (extension r.1) (extensionD r.2 p) p

lemma IsJet.zero : IsJet 0 := by
  refine ⟨by simp, by simp [mat_zero], by simp, ?_⟩
  intro p _
  have he : extension 0 = fun _ => 0 := funext fun _ => map_zero _
  rw [Prod.fst_zero, Prod.snd_zero, he, extensionD, mat_zero, ContinuousLinearMap.zero_comp]
  exact hasFDerivAt_const (0:V3) p

lemma IsJet.add {a b : Raw} (ha : IsJet a) (hb : IsJet b) : IsJet (a + b) := by
  refine ⟨fun x => ?_, fun x => ?_, fun ω w => ?_, fun p hp => ?_⟩
  · simp [dotProduct_add, ha.tan, hb.tan]
  · simp [mat_add, ha.normal, hb.normal]
  · simp [ha.gauge, hb.gauge]
  · have he : extension (a.1 + b.1) = fun z => extension a.1 z + extension b.1 z :=
      funext fun z => map_add (value (pole z)) _ _
    rw [Prod.fst_add, Prod.snd_add, he, extensionD, mat_add, ContinuousLinearMap.add_comp]
    exact (ha.diff p hp).add (hb.diff p hp)

lemma IsJet.smul {a : Raw} (ha : IsJet a) (c : ℝ) : IsJet (c • a) := by
  refine ⟨fun x => ?_, fun x => ?_, fun ω w => ?_, fun p hp => ?_⟩
  · simp [dotProduct_smul, ha.tan]
  · simp [mat_smul, ha.normal]
  · simp [ha.gauge]
  · have he : extension (c • a.1) = fun z => c • extension a.1 z :=
      funext fun z => map_smul (value (pole z)) _ _
    rw [Prod.smul_fst, Prod.smul_snd, he, extensionD, mat_smul, ContinuousLinearMap.smul_comp]
    exact (ha.diff p hp).const_smul c

/-- The subspace of normalized first jets. -/
def W : Submodule ℝ Raw where
  carrier := {a | IsJet a}
  zero_mem' := IsJet.zero
  add_mem' := IsJet.add
  smul_mem' c _ ha := IsJet.smul ha c

lemma vanishes_at_limit {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    [Zero B] {a : A} {u : ℕ → A} (hu : Tendsto u atTop (𝓝 a)) {f : A → B}
    (hf : Continuous f) (he : ∀ n, f (u n) = 0) : f a = 0 :=
  tendsto_nhds_unique ((hf.tendsto a).comp hu)
    (tendsto_const_nhds.congr (fun n => (he n).symm))

theorem W_closed : IsClosed (W : Set Raw) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u a hu ha
  have h (n : ℕ) : IsJet (u n) := hu n
  refine (show IsJet a from ⟨fun x => ?_, fun x => ?_, fun ω w => ?_, fun p hp => ?_⟩)
  · exact vanishes_at_limit ha ((dotLV (pt x)).continuous.comp
      ((value x).continuous.comp continuous_fst)) (fun n => (h n).tan x)
  · exact vanishes_at_limit ha (show Continuous (fun b : Raw => mat b.2 x (pt x)) from
      ((matL x).continuous.comp continuous_snd).clm_apply continuous_const)
      (fun n => (h n).normal x)
  · exact vanishes_at_limit ha ((test ω w).continuous.comp continuous_fst)
      (fun n => (h n).gauge ω w)
  · exact hasFDerivAt_of_tendstoUniformlyOn shell_open
      (extensionD_limit (continuous_snd.continuousAt.tendsto.comp ha))
      (fun n => (h n).diff)
      (fun z _ => (((value (pole z)).continuous.comp continuous_fst).tendsto a).comp ha) hp

instance : CompleteSpace W := W_closed.completeSpace_coe

variable {r : Raw}

theorem IsJet.regular (hr : IsJet r) : ContDiffOn ℝ 1 (extension r.1) shell := by
  have hd : DifferentiableOn ℝ (extension r.1) shell :=
    fun p hp => (hr.diff p hp).differentiableAt.differentiableWithinAt
  have hc : ContinuousOn (fderiv ℝ (extension r.1)) shell :=
    (extensionD_cont r.2).congr (fun p hp => (hr.diff p hp).fderiv)
  exact (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (f := extension r.1)
    (n := 0) shell_open).mpr ⟨hd, by simpa using hc⟩

lemma IsJet.fderiv_pt (hr : IsJet r) (x : Sph) :
    fderiv ℝ (extension r.1) (pt x) = mat r.2 x := by
  rw [(hr.diff _ (shell_pt x)).fderiv, extensionD, pole_pt, fderiv_radial_pt]
  ext1 u
  rw [ContinuousLinearMap.comp_apply, project_apply, map_sub, map_smul, hr.normal,
    smul_zero, sub_zero]

lemma IsJet.toField (hr : IsJet r) : Field (extension r.1) := by
  refine ⟨fun x => hr.regular.contDiffAt (shell_open.mem_nhds (shell_pt x)), fun i => ?_,
    fun u i => ?_, fun x => ?_⟩
  · simp_rw [extension_pt]
    exact value_holder _ _
  · simp_rw [hr.fderiv_pt]
    exact mat_holder_apply _ _ _
  · rw [extension_pt, hr.tan]

lemma IsJet.toGauge (hr : IsJet r) : Gauge (extension r.1 ∘ pt) := by
  simpa [Function.comp_def] using (gauge_iff r.1).mpr hr.gauge

/-- The derivative is determined by the values. -/
theorem W_ext {a b : W} (h : ∀ x, value x a.val.1 = value x b.val.1) : a = b := by
  have hv : a.val.1 = b.val.1 := V_ext h
  apply Subtype.ext
  apply Prod.ext hv
  apply M_ext
  intro x
  rw [← IsJet.fderiv_pt a.property, ← IsJet.fderiv_pt b.property, hv]

/-- Ambient derivative restricted to the tangent plane by precomposition
with the orthogonal projection. -/
def angular (Y : V3 → V3) (x : Sph) : End3 :=
  (fderiv ℝ Y (pt x)).comp (project (pt x))

variable {Y : V3 → V3}

lemma angular_tan (Y : V3 → V3) {x : Sph} {u : V3} (hu : pt x ⬝ᵥ u = 0) :
    angular Y x u = fderiv ℝ Y (pt x) u := by
  rw [angular, ContinuousLinearMap.comp_apply, project_eq hu]

lemma angular_holder (h : Field Y) : IsTensor (angular Y) := by
  intro i j
  have hn : Regular (fun x => fderiv ℝ Y (pt x) (pt x) i) := by
    have he : (fun x => fderiv ℝ Y (pt x) (pt x) i) =
        fun x => ∑ l, fderiv ℝ Y (pt x) (basis l) i * pt x l :=
      funext fun x => (component_sum (fderiv ℝ Y (pt x)) (pt x) i).symm
    rw [he]
    exact holder_sum _ fun l => holder_mul (h.der (basis l) i) (holder_coord l)
  have hc : Regular (fun x => pt x ⬝ᵥ basis j) := by
    simp_rw [dotProduct_comm _ (basis j)]
    exact holder_pt (dotLV (basis j))
  simp only [angular, ContinuousLinearMap.comp_apply, project_apply, map_sub, map_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact holder_sub (h.der (basis j) i) (holder_mul hc hn)

def pack (h : Field Y) : Raw :=
  (fun i => Scalar.ofRegular _ (h.val i), entries (angular Y) (angular_holder h))

lemma pack_value (h : Field Y) (x : Sph) : value x (pack h).1 = Y (pt x) := rfl

lemma pack_mat (h : Field Y) (x : Sph) : mat (pack h).2 x = angular Y x :=
  mat_entries _ (angular_holder h) x

theorem pack_isJet (h : Field Y) (hg : Gauge (Y ∘ pt)) : IsJet (pack h) := by
  refine ⟨h.tan, fun x => ?_, (gauge_iff _).mp hg, fun p hp => ?_⟩
  · rw [pack_mat, angular, ContinuousLinearMap.comp_apply, project_self, map_zero]
  · have hn := shell_ne hp
    have hd : HasFDerivAt Y (fderiv ℝ Y (radial p)) (radial p) :=
      ((h.c1 (pole p)).differentiableAt one_ne_zero).hasFDerivAt
    have hr := ((radial_smooth hn).differentiableAt one_ne_zero).hasFDerivAt
    refine (hd.comp p hr).congr_fderiv ?_
    ext1 u
    rw [extensionD, pack_mat, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      angular_tan _ (radial_der_tan hn u)]
    rfl

/-- The normalized representative of an ambient field. -/
def bundle (h : Field Y) (hg : Gauge (Y ∘ pt)) : W := ⟨pack h, pack_isJet h hg⟩

lemma bundle_value (h : Field Y) (hg : Gauge (Y ∘ pt)) (x : Sph) :
    value x (bundle h hg).val.1 = Y (pt x) := rfl

lemma bundle_mat (h : Field Y) (hg : Gauge (Y ∘ pt)) {x : Sph} {u : V3}
    (hu : pt x ⬝ᵥ u = 0) :
    mat (bundle h hg).val.2 x u = fderiv ℝ Y (pt x) u := by
  change mat (pack h).2 x u = _
  rw [pack_mat, angular_tan _ hu]

end

end NullPenrose.Uniformization.Sky
