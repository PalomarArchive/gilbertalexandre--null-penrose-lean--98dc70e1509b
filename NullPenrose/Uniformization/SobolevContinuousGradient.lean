module

public import NullPenrose.Uniformization.SobolevDistribution

/-!
# Recovering continuous derivatives from a weak gradient

Each rotation component of a continuous weak gradient is itself
a continuous weak derivative. The polynomial regularizations then
converge uniformly with their first angular derivatives.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon
open scoped ContDiff


open CK

namespace ContinuousGradient

variable {p : Index} {F : V3 → ℝ}

lemma resolve_rotation (x : Sph) (j : Fin 3) :
    ∑ k, entry k j (pt x) • project (pt x) (basis k) = Calderon.axis j (pt x) := by
  have he : ∑ k, entry k j (pt x) • basis k = Calderon.axis j (pt x) :=
    basis_decomp (Calderon.axis j _)
  rw [← show ∑ k, project (pt x) (entry k j (pt x) • basis k) =
      ∑ k, entry k j (pt x) • project (pt x) (basis k) by simp only [map_smul],
    ← map_sum, he, project_eq]
  exact (dotProduct_comm _ _).trans (axis_perp j _)

lemma rotation_formula (j : Fin 3) (F : V3 → ℝ) (x : Sph) :
    ∑ k, entry k j (pt x) * tangentD k F (pt x) = rotD j F (pt x) := by
  rw [rotD, ← resolve_rotation, map_sum]
  simp only [tangentD, map_smul, smul_eq_mul]

lemma coordinate_dot (v : V3) (k : Fin 3) : v ⬝ᵥ basis k = v k := by
  simp [dotProduct, basis, Pi.single_apply, mul_ite]

lemma div_axis (x : Sph) (j : Fin 3) : ∑ k, tangentD k (entry k j) (pt x) = 0 := by
  have hd (k : Fin 3) : entry k j (basis k) = 0 :=
    (coordinate_dot _ k).symm.trans (axis_perp j _)
  simp only [tangentD, ContinuousLinearMap.fderiv, project_apply, coordinate_dot, map_sub,
    map_smul, smul_eq_mul, hd, zero_sub, Finset.sum_neg_distrib]
  exact neg_eq_zero.mpr ((dotProduct_comm _ _).trans (axis_perp j _))

lemma div_axis_mul (x : Sph) (j : Fin 3) (hF : ContDiff ℝ 1 F) :
    roundDiv (fun k => entry k j * F) x = rotD j F (pt x) := by
  simp only [roundDiv, tangentD_mul _ (ContinuousLinearMap.contDiff _) hF,
    Finset.sum_add_distrib, ← Finset.sum_mul, div_axis, zero_mul, zero_add,
    rotation_formula]

def rotateD (D : Fin 3 → SF) (j : Fin 3) : SF :=
  ⟨fun x => ∑ k, D k x * entry k j (pt x),
    continuous_finsetSum _ fun k _ => (D k).continuous.mul ((entry k j).continuous.comp continuous_pt)⟩

theorem weak {f : ScalarAt p} {D : Fin 3 → SF}
    (hd : ∀ᵐ x ∂skyMeasure, ∀ k, weakGrad p f x k = D k x) :
    Weak p (includeC p (values f)) (fun j => includeC p (rotateD D j)) := by
  intro j H
  let Y (k : Fin 3) := entry k j * H.val
  have ht (x : Sph) : ∑ k, pt x k * Y k (pt x) = 0 := by
    simp only [Y, Pi.mul_apply, ← mul_assoc, ← Finset.sum_mul]
    rw [show ∑ k, pt x k * entry k j (pt x) = 0 from
      (dotProduct_comm _ _).trans (axis_perp j _), zero_mul]
  have hb := divergence_parts f (X := Y) (fun k => (entry k j).contDiff.mul H.c1) ht
  have he : roundDiv Y = angular H.c1 j := funext fun x => div_axis_mul x j H.c1
  rw [he] at hb
  rw [pair_includeC, pair_includeC, hb, neg_neg]
  apply integral_congr_ae
  filter_upwards [hd] with x hx
  change (∑ k, D k x * entry k j (pt x)) * H.val (pt x) = _
  simp only [hx, Y, Pi.mul_apply, Finset.sum_mul, mul_assoc]

lemma tangent {f : ScalarAt p} {D : Fin 3 → SF}
    (hd : ∀ᵐ x ∂skyMeasure, ∀ k, weakGrad p f x k = D k x) (x : Sph) :
    pt x ⬝ᵥ (fun k => D k x) = 0 := by
  let _ := sky_full
  let g (x : Sph) := ∑ k, pt x k * D k x
  have hc : Continuous g := continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp continuous_pt).mul (D k).continuous
  have he : g =ᵐ[skyMeasure] fun _ => 0 := by
    let s := scale p
    filter_upwards [(bondiGradient p).tangent f, hd] with y hy h
    rw [← dotE_eq_inner] at hy
    change ∑ k, pt y k * weakGrad p f y k = 0 at hy
    simp only [h] at hy
    exact hy
  exact congrFun (Measure.eq_of_ae_eq he hc continuous_const) x

lemma reconstructed (D : Fin 3 → SF) (x : Sph) (i : Fin 3)
    (hn : pt x ⬝ᵥ (fun k => D k x) = 0) :
    ∑ j, entry i j (pt x) * rotateD D j x = D i x := by
  let v (k : Fin 3) := D k x
  have he := congrArg (fun w => w ⬝ᵥ v) (resolve_axis x i)
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul] at he
  rw [project_symm, project_eq hn, coordinate_dot] at he
  simp_rw [show ∀ j, rotateD D j x = Calderon.axis j (pt x) ⬝ᵥ v from
    fun _ => dotProduct_comm v _]
  exact he

def derivative (F : Smooth) (i : Fin 3) : SF :=
  ∑ j, trace (entry i j) (entry i j).continuous * angular F.c1 j

lemma derivative_apply (F : Smooth) (i : Fin 3) (x : Sph) :
    derivative F i x = tangentD i F.val (pt x) := by
  rw [derivative, ContinuousMap.sum_apply, tangentD_eq]
  rfl

theorem approximate {f : ScalarAt p} {D : Fin 3 → SF}
    (hd : ∀ᵐ x ∂skyMeasure, ∀ k, weakGrad p f x k = D k x) :
    ∃ U : ℕ → Smooth, Tendsto (fun n => (U n).sf) atTop (𝓝 (values f)) ∧
      Tendsto (fun n => derivative (U n)) atTop (𝓝 D) := by
  let U (n : ℕ) := Mollifier.average p n (includeC p (values f))
  refine ⟨U, Mollifier.uniform p _, tendsto_pi_nhds.mpr fun i => ?_⟩
  have he : D i = ∑ j, trace (entry i j) (entry i j).continuous * rotateD D j := by
    ext x
    rw [ContinuousMap.sum_apply]
    exact (reconstructed D x i (tangent hd x)).symm
  rw [he]
  unfold derivative U
  simp only [Mollifier.average_rot p _ (weak hd)]
  exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (Mollifier.uniform p _)

def row (D : Fin 3 → SF) (x : Sph) : V3 →L[ℝ] ℝ := ∑ i, D i x • coord i

lemma row_apply (D : Fin 3 → SF) (x : Sph) (v : V3) :
    row D x v = ∑ i, D i x * v i := by
  simp only [row, sum_apply, smul_apply, smul_eq_mul, coord_apply]

lemma row_smooth (F : Smooth) (x : Sph) (v : V3) :
    row (derivative F) x v = fderiv ℝ F.val (pt x) (project (pt x) v) := by
  rw [row_apply]
  conv_rhs => rw [← basis_decomp v, map_sum, map_sum]
  simp only [derivative_apply, tangentD, map_smul, smul_eq_mul, mul_comm]

def read (D : Fin 3 → SF) (v : V3) : V3 →L[ℝ] ℝ :=
  (row D (pole v)).comp (fderiv ℝ CK.radial v)

lemma read_joint (D : Fin 3 → SF) {v : V3} (hv : v ∈ shell) :
    ContinuousAt (fun z : (Fin 3 → SF) × V3 => read z.1 z.2) (D,v) := by
  have hr : Continuous (fun z : (Fin 3 → SF) × Sph => row z.1 z.2) :=
    continuous_finsetSum _ fun i _ => by
      have he : Continuous (fun z : (Fin 3 → SF) × Sph => z.1 i z.2) :=
        ((continuous_apply i).comp continuous_fst).eval continuous_snd
      exact he.smul continuous_const
  have hp : ContinuousAt (fun z : (Fin 3 → SF) × V3 => pole z.2) (D,v) :=
    ContinuousAt.comp (g := pole) (f := Prod.snd) (pole_cont (shell_ne hv))
      (continuousAt_snd (p := (D,v)))
  have hd := shell_cont_der.continuousAt (shell_open.mem_nhds hv)
  exact (hr.continuousAt.comp (continuousAt_fst.prodMk_nhds hp)).clm_comp (hd.comp continuousAt_snd)

lemma read_limit {U : ℕ → Fin 3 → SF} {D : Fin 3 → SF} (h : Tendsto U atTop (𝓝 D)) :
    TendstoLocallyUniformlyOn (fun n => read (U n)) (read D) atTop shell := by
  rw [shell_open.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have hc := read_joint D hx
  have h₁ : Tendsto (fun p : ℕ × V3 => (D,p.2)) (atTop ×ˢ 𝓝 x) (𝓝 (D,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_snd
  have h₂ : Tendsto (fun p : ℕ × V3 => (U p.1,p.2)) (atTop ×ˢ 𝓝 x) (𝓝 (D,x)) :=
    (h.comp tendsto_fst).prodMk_nhds tendsto_snd
  exact ((hc.tendsto.comp h₁).prodMk_nhds (hc.tendsto.comp h₂)).mono_right (nhds_le_uniformity _)

lemma read_smooth (F : Smooth) {v : V3} (hv : v ∈ shell) :
    HasFDerivAt (F.val ∘ CK.radial) (read (derivative F) v) v := by
  have h := ((F.c1.differentiable one_ne_zero _).hasFDerivAt).comp v
    ((CK.radial_smooth (shell_ne hv)).differentiableAt one_ne_zero).hasFDerivAt
  have he : read (derivative F) v =
      (fderiv ℝ F.val (CK.radial v)).comp (fderiv ℝ CK.radial v) := by
    ext1 u
    rw [read, ContinuousLinearMap.comp_apply, row_smooth,
      ← show CK.radial v = pt (pole v) from rfl, project_eq (radial_der_tan (shell_ne hv) u)]
    rfl
  rw [he]
  exact h

theorem differentiable {f : ScalarAt p} {D : Fin 3 → SF}
    (hd : ∀ᵐ x ∂skyMeasure, ∀ k, weakGrad p f x k = D k x) {v : V3} (hv : v ∈ shell) :
    HasFDerivAt (values f ∘ pole) (read D v) v := by
  obtain ⟨U,hU,hdU⟩ := approximate hd
  exact hasFDerivAt_of_tendstoLocallyUniformlyOn shell_open (read_limit hdU)
    (fun n _ h => read_smooth (U n) h)
    (fun y _ => ((ContinuousMap.evalCLM ℝ (pole y)).continuous.tendsto _).comp hU) hv

/-- A continuous representative of the weak gradient is the derivative
of the canonical radial extension. -/
theorem classical {f : ScalarAt p} {D : Fin 3 → SF}
    (hd : ∀ᵐ x ∂skyMeasure, ∀ k, weakGrad p f x k = D k x) :
    ContDiffOn ℝ 1 (values f ∘ pole) shell ∧
    ∀ (x : Sph) (i : Fin 3), fderiv ℝ (values f ∘ pole) (pt x) (basis i) = D i x := by
  constructor
  · have hc : ContinuousOn (read D) shell := fun y hy =>
      ((read_joint D hy).comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
    have hf : ContinuousOn (fderiv ℝ (values f ∘ pole)) shell :=
      hc.congr fun _ hv => (differentiable hd hv).fderiv
    exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) shell_open).mpr
      ⟨fun _ hv => (differentiable hd hv).differentiableAt.differentiableWithinAt,
        by simpa using hf⟩
  intro x i
  rw [(differentiable hd (shell_pt x)).fderiv, read, ContinuousLinearMap.comp_apply,
    fderiv_radial_pt, pole_pt, row_apply]
  change (fun k => D k x) ⬝ᵥ project (pt x) (basis i) = _
  rw [dotProduct_comm,project_symm,project_eq (tangent hd x),coordinate_dot]

end ContinuousGradient

end

end NullPenrose.Uniformization.Sobolev
