module

public import NullPenrose.Uniformization.AngularDerivative

/-!
# Closedness of the scalar first derivative on the sphere

Convergence of the three angular columns implies locally uniform
convergence of the full radial derivatives. The limit is consequently
a genuine `C¹` function, with the limiting columns as its derivatives.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Angular

noncomputable section

open Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereGreenOperator NullPenrose.Potential.Schauder

variable {e : Exponent} [s : FunctionScale e]

abbrev Columns := Fin 3 → Scalar

def row (D : Columns) (x : Sph) : Fit.E3 →L[ℝ] ℝ :=
  ∑ i, D i x • component i

lemma row_eval (D : Columns) (x : Sph) (u : Fit.E3) :
    row D x u = ∑ i, D i x * component i u := by
  simp [row]

lemma row_axis (D : Columns) (x : Sph) (i : Fin 3) :
    row D x (axis i) = D i x := by
  rw [row_eval]
  have he (j : Fin 3) : component j (axis i) = (Pi.single i 1 : Fin 3 → ℝ) j := rfl
  simp [he, Pi.single_apply]

lemma row_joint : Continuous (fun p : Columns × Sph => row p.1 p.2) := by
  unfold row
  refine continuous_finsetSum _ fun i _ => ?_
  have hi : Continuous (fun p : Columns × Sph => p.1 i p.2) :=
    (Scalar.forget.continuous.comp ((continuous_apply i).comp continuous_fst)).eval continuous_snd
  exact hi.smul continuous_const

def read (D : Columns) (p : Fit.E3) := (row D (radE p)).comp (fderiv ℝ nrmE p)

lemma read_joint {z : Columns × Fit.E3} (hz : z.2 ≠ 0) :
    ContinuousAt (fun p : Columns × Fit.E3 => read p.1 p.2) z := by
  have h : ContinuousAt (fun p : Columns × Fit.E3 => row p.1 (radE p.2)) z :=
    row_joint.continuousAt.comp (continuousAt_fst.prodMk_nhds ((rad_cont hz).comp continuousAt_snd))
  have hD := continuousOn_fderiv_nrmE.continuousAt (isOpen_ne_zero.mem_nhds hz)
  exact h.clm_comp (hD.comp continuousAt_snd)

lemma read_tendsto {D : ℕ → Columns} {V : Columns} (h : Tendsto D atTop (𝓝 V)) :
    TendstoLocallyUniformlyOn (fun n => read (D n)) (read V) atTop {x | x ≠ 0} := by
  rw [isOpen_ne_zero.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have hc := read_joint (z := (V,x)) hx
  have h₁ : Tendsto (fun p : ℕ × Fit.E3 => (V,p.2)) (atTop ×ˢ 𝓝 x) (𝓝 (V,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_snd
  have h₂ : Tendsto (fun p : ℕ × Fit.E3 => (D p.1,p.2)) (atTop ×ˢ 𝓝 x) (𝓝 (V,x)) :=
    (h.comp tendsto_fst).prodMk_nhds tendsto_snd
  exact ((hc.tendsto.comp h₁).prodMk_nhds (hc.tendsto.comp h₂)).mono_right (nhds_le_uniformity _)

lemma read_derivative {f : Scalar} {D : Columns} (hf : OneMore f)
    (hD : ∀ i x, D i x = partialD f i x) (p : Fit.E3) (hp : p ≠ 0) :
    HasFDerivAt (extend f) (read D p) p := by
  have h (x : Sph) : row D x = fderiv ℝ (extend f) x := by
    ext1 v
    simp_rw [row_eval, hD, partialD]
    exact row_sum _ _
  rw [read, h]
  exact derivative_off f hp (hf.diff _)

set_option maxHeartbeats 600000 in
theorem closed {f : ℕ → Scalar} {D : ℕ → Columns} {g : Scalar} {V : Columns}
    (hf : ∀ n, OneMore (f n)) (hD : ∀ n i x, D n i x = partialD (f n) i x)
    (hg : Tendsto f atTop (𝓝 g)) (hv : Tendsto D atTop (𝓝 V)) :
    OneMore g ∧ ∀ i x, V i x = partialD g i x := by
  have hder (p : Fit.E3) (hp : p ≠ 0) : HasFDerivAt (extend g) (read V p) p :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_ne_zero (read_tendsto hv)
      (fun n => read_derivative (hf n) (hD n))
      (fun q _ => ((Scalar.atSky (radE q)).continuous.tendsto g).comp hg) hp
  have hread : ContinuousOn (read V) {x | x ≠ 0} := fun x hx =>
    (show ContinuousAt (read V) x from
      (read_joint (z := (V,x)) hx).comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hc : ContDiffOn ℝ 1 (extend g) {x | x ≠ 0} := by
    rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ne_zero]
    refine ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt,
      fun h0 => absurd h0 (by simp), ?_⟩
    rw [contDiffOn_zero]
    exact hread.congr fun x hx => (hder x hx).fderiv
  have hr (x : Sph) : row V x = read V x := by
    have h₁ : Tendsto (fun n => row (D n) x) atTop (𝓝 (row V x)) :=
      (row_joint.tendsto (V,x)).comp (hv.prodMk_nhds tendsto_const_nhds)
    have h₂ : Tendsto (fun n => read (D n) x) atTop (𝓝 (read V x)) :=
      (read_tendsto hv).tendsto_at (sph_ne_zero x)
    apply tendsto_nhds_unique h₁
    refine h₂.congr' (Eventually.of_forall fun n => ?_)
    rw [← (read_derivative (hf n) (hD n) _ (sph_ne_zero x)).fderiv]
    ext1 u
    simp_rw [row_eval, hD, partialD]
    exact (row_sum _ _).symm
  have he (i : Fin 3) (x : Sph) : V i x = partialD g i x := by
    rw [partialD, (hder _ (sph_ne_zero x)).fderiv, ← hr, row_axis]
  exact ⟨⟨g.regular, hc, fun i => by rw [← funext (he i)]; exact (V i).regular⟩, he⟩

end

end NullPenrose.Uniformization.Angular
