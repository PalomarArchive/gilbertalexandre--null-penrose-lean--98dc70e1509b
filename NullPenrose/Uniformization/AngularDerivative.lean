module

public import NullPenrose.Uniformization.FunctionScale

/-!
# Angular differentiation on the unit sphere

A scalar function is extended constantly along the rays in the punctured
ambient space. All three first partial derivatives are measured on the
unit sphere. The derivative elsewhere is obtained by precomposing this
row with the differential of the radial projection.
-/

@[expose] public section

namespace NullPenrose.Uniformization

noncomputable section

open Set Filter Topology
open NullPenrose.Fit NullPenrose.SphereGreenOperator NullPenrose.Potential
open NullPenrose.Potential.Schauder NullPenrose.SphereCalculus

namespace Angular

def extend (f : Sph → ℝ) (p : Fit.E3) := f (radE p)

@[simp] lemma extend_sph (f : Sph → ℝ) (x : Sph) : extend f x = f x := by
  rw [extend, radE_sph]

lemma rad_cont {p : Fit.E3} (hp : p ≠ 0) : ContinuousAt radE p := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  exact ((hasFDerivAt_nrmE hp).continuousAt).congr
    (by filter_upwards [isOpen_ne_zero.mem_nhds hp] with y hy; exact (radE_coe hy).symm)

lemma extend_comp (f : Sph → ℝ) {p : Fit.E3} (hp : p ≠ 0) :
    extend f ∘ nrmE =ᶠ[𝓝 p] extend f := by
  filter_upwards [isOpen_ne_zero.mem_nhds hp] with x hx
  rw [Function.comp_apply, ← radE_coe hx, extend_sph]
  rfl

lemma derivative_off (f : Sph → ℝ) {p : Fit.E3} (hp : p ≠ 0)
    (hf : DifferentiableAt ℝ (extend f) (radE p)) :
    HasFDerivAt (extend f) ((fderiv ℝ (extend f) (radE p)).comp (fderiv ℝ nrmE p)) p := by
  rw [radE_coe hp] at *
  exact (hf.hasFDerivAt.comp p (hasFDerivAt_nrmE hp)).congr_of_eventuallyEq
    (extend_comp f hp).symm

def axis (i : Fin 3) : Fit.E3 := WithLp.toLp 2 (Pi.single i 1)

def component (i : Fin 3) : Fit.E3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp ofLpL

lemma decompose (v : Fit.E3) : ∑ i, component i v • axis i = v := by
  ext j
  simp [component, axis, Finset.sum_apply, Pi.single_apply]
  rfl

lemma row_sum (D : Fit.E3 →L[ℝ] ℝ) (v : Fit.E3) :
    ∑ i, D (axis i) * component i v = D v := by
  conv_rhs => rw [← decompose v]
  simp [map_sum, mul_comm]

def partialD (f : Sph → ℝ) (i : Fin 3) (x : Sph) := fderiv ℝ (extend f) x (axis i)

end Angular

variable {e : Exponent} [s : FunctionScale e]

/-- One additional derivative in the given scalar space. -/
structure OneMore (f : Sph → ℝ) : Prop where
  val : Regular f
  c1 : ContDiffOn ℝ 1 (Angular.extend f) {x | x ≠ 0}
  partialD : ∀ i, Regular (Angular.partialD f i)

lemma Regular.sum (f : Fin 3 → Sph → ℝ) (hf : ∀ i, Regular (f i)) :
    Regular (fun x => ∑ i, f i x) := by
  simp only [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

namespace OneMore

open Angular

variable {f g : Sph → ℝ}

lemma diff (h : OneMore f) (x : Sph) : DifferentiableAt ℝ (extend f) x :=
  (h.c1.contDiffAt (isOpen_ne_zero.mem_nhds (sph_ne_zero x))).differentiableAt one_ne_zero

lemma varying (h : OneMore f) (L : Fit.E3 →L[ℝ] Fit.E3) :
    Regular (fun x => fderiv ℝ (extend f) x (L x)) := by
  have he (x : Sph) : fderiv ℝ (extend f) x (L x) =
      ∑ i, Angular.partialD f i x * component i (L x) := (row_sum _ _).symm
  simp_rw [he]
  exact Regular.sum _ fun i => (h.partialD i).mul (Regular.coord ((component i).comp L))

lemma const (c : ℝ) : OneMore (fun _ : Sph => c) := by
  refine ⟨Regular.const c, contDiffOn_const, fun i => ?_⟩
  have hz : Angular.partialD (fun _ => c) i = fun _ => 0 := by
    funext x
    change fderiv ℝ (fun _ : Fit.E3 => c) x (axis i) = 0
    simp
  rw [hz]
  exact Regular.const _

lemma add (hf : OneMore f) (hg : OneMore g) : OneMore (fun x => f x + g x) := by
  refine ⟨hf.val.add hg.val, hf.c1.add hg.c1, fun i => ?_⟩
  have he (x : Sph) : Angular.partialD (fun y => f y + g y) i x =
      Angular.partialD f i x + Angular.partialD g i x := by
    change fderiv ℝ (fun y => extend f y + extend g y) x (axis i) = _
    rw [fderiv_fun_add (hf.diff x) (hg.diff x)]
    rfl
  rw [funext he]
  exact (hf.partialD i).add (hg.partialD i)

lemma mul_rule (hf : OneMore f) (hg : OneMore g) (i : Fin 3) (x : Sph) :
    Angular.partialD (fun y => f y * g y) i x =
      f x * Angular.partialD g i x + g x * Angular.partialD f i x := by
  change fderiv ℝ (extend f * extend g) x (axis i) = _
  rw [((hf.diff x).hasFDerivAt.mul (hg.diff x).hasFDerivAt).fderiv]
  simp [Angular.partialD]

lemma mul (hf : OneMore f) (hg : OneMore g) : OneMore (fun x => f x * g x) := by
  refine ⟨hf.val.mul hg.val, hf.c1.mul hg.c1, fun i => ?_⟩
  rw [funext (hf.mul_rule hg i)]
  exact (hf.val.mul (hg.partialD i)).add (hg.val.mul (hf.partialD i))

lemma sum (f : Fin 3 → Sph → ℝ) (hf : ∀ i, OneMore (f i)) :
    OneMore (fun x => ∑ i, f i x) := by
  simp only [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

/-- Restriction of an ambient scalar function. The tangential projection
of the input vector accounts for the radial extension. -/
lemma of_trace {F : Fit.E3 → ℝ} (hF : ContDiffOn ℝ 1 F {x | x ≠ 0})
    (hv : Regular (fun x => F x)) (hd : ∀ v, Regular (fun x => fderiv ℝ F x v)) :
    OneMore (fun x => F x) := by
  have hcomp : ∀ p : Fit.E3, p ≠ 0 → nrmE p ≠ 0 :=
    fun _ hp => norm_ne_zero_iff.mp (by rw [norm_nrmE hp]; exact one_ne_zero)
  refine ⟨hv, ?_, fun i => ?_⟩
  · exact (hF.comp contDiffOn_nrmE hcomp).congr (fun _ hp => congrArg F (radE_coe hp))
  · have he (x : Sph) : Angular.partialD (fun y => F y) i x =
        fderiv ℝ F x (axis i) - inner ℝ (x:Fit.E3) (axis i) *
          (∑ j, fderiv ℝ F x (axis j) * component j x) := by
      have heq : extend (fun y => F y) =ᶠ[𝓝 (x:Fit.E3)] F ∘ nrmE := by
        filter_upwards [isOpen_ne_zero.mem_nhds (sph_ne_zero x)] with p hp
        exact congrArg F (radE_coe hp)
      have hd' := (hF.contDiffAt (isOpen_ne_zero.mem_nhds (hcomp _ (sph_ne_zero x)))).differentiableAt
        one_ne_zero
      rw [Angular.partialD, heq.fderiv_eq, fderiv_comp _ hd' (hasFDerivAt_nrmE
        (sph_ne_zero x)).differentiableAt, nrmE_sph, ContinuousLinearMap.comp_apply,
        fderiv_nrmE_sph, sub_apply, ContinuousLinearMap.id_apply, rk1_apply, map_sub,
        map_smul, smul_eq_mul, row_sum]
    rw [funext he]
    have hi : Regular (fun x => inner ℝ (x:Fit.E3) (axis i)) := by
      rw [show (fun x : Sph => inner ℝ (x:Fit.E3) (axis i)) =
        fun x : Sph => inner ℝ (axis i) (x:Fit.E3) from funext fun x => real_inner_comm _ _]
      exact Regular.coord (innerSL ℝ (axis i))
    exact (hd _).sub (hi.mul (Regular.sum _ fun j => (hd _).mul (Regular.coord _)))

lemma coord (L : Fit.E3 →L[ℝ] ℝ) : OneMore (fun x => L x) := by
  apply of_trace L.contDiff.contDiffOn (Regular.coord L)
  intro v
  simp_rw [L.hasFDerivAt.fderiv]
  exact Regular.const _

end OneMore

end

end NullPenrose.Uniformization
