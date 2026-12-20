module

public import NullPenrose.Characteristic.QuasilinearLimitComposite

/-!
# Commuting the time derivative through spatial jets

The time derivative of a spatial quotient is the same quotient of
the evolution law. A uniform one-dimensional mean value estimate
gives locally uniform convergence of these derivatives as the spatial
increment tends to zero. Thus every spatial jet evolves by a smooth
function of a finite collection of jets.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Limit

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : MatrixField F} {f : Point × F × V → F} {v : Point → V} {a b δ : ℝ}

variable {U W : Arrays F} {g : List Axis → Point → F}

variable {u y φ ψ : Point → F} {j : Axis}

theorem spatialD.shift (hs : spatialD a b j u y)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : Space) (s : ℝ) :
    HasDerivAt (fun r : ℝ => u (t,x + r • axis j)) (y (t,x + s • axis j)) s := by
  have hd := hs t ht (x + s • axis j)
  rw [← sub_self s] at hd
  simpa only [add_assoc,← add_smul,show ∀ r, s + (r-s) = r by intro r; ring] using hd.comp_sub_const s s

theorem remainder {r ε s : ℝ} (hr : 0 < r) (hs : |s| < r)
    {h k : ℝ → F} (hd : ∀ x ∈ ball (0 : ℝ) r, HasDerivAt h (k x) x) (z : F)
    (hh : ∀ x ∈ ball (0 : ℝ) r, ‖k x-z‖ ≤ ε) :
    ‖h s-h 0-s • z‖ ≤ ε * |s| := by
  have he (x) (hx : x ∈ ball (0 : ℝ) r) :
      HasDerivAt (fun x => h x - x • z) (k x-z) x := by
    simpa using (hd x hx).fun_sub ((hasDerivAt_id' x).smul_const z)
  have hu : s ∈ ball (0 : ℝ) r := by simpa using hs
  have hn := (convex_ball (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => h x - x • z) (f' := fun x => k x - z)
    (fun x hx => (he _ hx).hasDerivWithinAt) hh (mem_ball_self hr) hu
  rwa [zero_smul,sub_zero,sub_zero,Real.norm_eq_abs,sub_right_comm] at hn

def quotient (u : Point → F) (j : Axis) (x : Space) (s t : ℝ) :=
  s⁻¹ • (u (t,x + s • axis j) - u (t,x))

theorem spatialD.approx (hs : spatialD a b j φ ψ) (hc : ContinuousOn ψ (slab a b))
    (x : Space) (t : ℝ) (ht : t ∈ Ioo a b) :
    Tendsto (fun q : ℝ × ℝ => quotient φ j x q.1 q.2) ((𝓝[≠] 0) ×ˢ 𝓝 t) (𝓝 (ψ (t,x))) := by
  have hx : ContinuousAt ψ (t,x) := hc.continuousAt
    ((slab_open a b).mem_nhds ⟨ht,trivial⟩)
  let P := fun q : ℝ × ℝ => (q.2,x + q.1 • axis j)
  have hp : Tendsto P (𝓝 (0,t)) (𝓝 (t,x)) := by
    have hh : Continuous P := by unfold P; fun_prop
    simpa [P] using (hh.continuousAt (x := (0,t))).tendsto
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnear := Metric.tendsto_nhds.mp (hx.tendsto.comp hp) (ε/2) (half_pos hε)
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp hnear
  have h₁ : ∀ᶠ q : ℝ × ℝ in (𝓝[≠] 0) ×ˢ 𝓝 t, q.1 ≠ 0 ∧ |q.1| < r := by
    refine tendsto_fst.eventually (p := fun s : ℝ => s ≠ 0 ∧ |s| < r) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) hr)]
      with s hn hs
    exact ⟨hn,by simpa using hs⟩
  filter_upwards [h₁,tendsto_snd.eventually (isOpen_Ioo.mem_nhds ht),
    tendsto_snd.eventually (ball_mem_nhds t hr)] with q hs₁ hs₂ hs₃
  have hbound (s : ℝ) (h : s ∈ ball (0:ℝ) r) :
      ‖ψ (q.2,x + s • axis j) - ψ (t,x)‖ ≤ ε/2 := by
    have h₀ := hh (y := (s,q.2)) (by rw [Prod.dist_eq]; exact max_lt h hs₃)
    rw [dist_eq_norm] at h₀
    exact h₀.le
  have hm := remainder hr hs₁.2 (h := fun s => φ (q.2,x + s • axis j))
    (k := fun s => ψ (q.2,x + s • axis j)) (fun s _ => hs.shift hs₂ x s) _ hbound
  rw [zero_smul,add_zero] at hm
  rw [dist_eq_norm,quotient,← inv_smul_smul₀ hs₁.1 (ψ (t,x)),← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_inv]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [inv_mul_le_iff₀ (abs_pos.mpr hs₁.1),mul_comm]
  exact hm

theorem commute (hu : spatialD a b j u y) (ht : timeD a b u φ)
    (hs : spatialD a b j φ ψ) (hc : ContinuousOn ψ (slab a b)) :
    timeD a b y ψ := by
  intro t h x
  refine hasDerivAt_of_tendstoLocallyUniformlyOn
    (f := quotient u j x) (f' := quotient φ j x) (g' := fun r => ψ (r,x))
    (l := 𝓝[≠] (0:ℝ)) isOpen_Ioo ?_ ?_ ?_ h
  · apply isOpen_Ioo.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro r hr
    have hd := (hc.continuousAt ((slab_open a b).mem_nhds (show (r,x) ∈ slab a b
      from ⟨hr,trivial⟩))).tendsto.comp
        ((tendsto_snd (f := 𝓝[≠] (0:ℝ))).prodMk_nhds (tendsto_const_nhds (x := x)))
    exact (hd.prodMk_nhds (hs.approx hc x r hr)).mono_right (nhds_le_uniformity _)
  · exact Eventually.of_forall fun s r hr =>
      ((ht r hr (x + s • axis j)).sub (ht r hr x)).const_smul (s⁻¹)
  intro r hr
  simpa only [quotient,zero_add,zero_smul,add_zero] using
    hasDerivAt_iff_tendsto_slope_zero.mp (hu r hr x)

theorem Converges.basic (L : Converges a b U g) (H : Scheme A f v a b δ U W)
    (w : List Axis) : ContinuousOn (g w) (slab a b) :=
  (L.continuous H w).mono (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _))

theorem Converges.axes (L : Converges a b U g) (H : Scheme A f v a b δ U W)
    (w : List Axis) (j : Axis) : spatialD a b j (g w) (g (j::w)) :=
  fun _ ht x => L.spatial H w (Ioo_subset_Icc_self ht) x j

theorem Converges.evolution (L : Converges a b U g) (H : Scheme A f v a b δ U W)
    (w : List Axis) : ∃ ψ, Composite g ψ ∧ timeD a b (g w) ψ := by
  induction w with
  | nil => exact ⟨_,field_composite H.coefficients g,fun _ ht x => L.time H x ht⟩
  | cons j w ih =>
    obtain ⟨φ,hφ,h⟩ := ih
    obtain ⟨ψ,hψ,hd⟩ := hφ.derive (L.axes H) j
    exact ⟨ψ,hψ,commute (L.axes H w j) h hd (hψ.continuous (L.basic H))⟩

end Limit

end NullPenrose.Characteristic.Quasilinear
