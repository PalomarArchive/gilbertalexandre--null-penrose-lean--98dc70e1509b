module

public import NullPenrose.Characteristic.QuasilinearLimitJets

/-!
# Consistency at varying times

The central differences converge to the same derivatives as forward
differences. Exact spatial periodicity converts the wrapped coefficients
to their values at the real lifts. The locally uniform derivative limit
then gives the differential equation in time.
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

theorem walk (x y : Space) :
    x + (y 0-x 0) • axis 0 + (y 1-x 1) • axis 1 + (y 2-x 2) • axis 2 = y := by
  funext i
  fin_cases i <;> simp [axis]

omit [NormedSpace ℝ F] in
theorem space_lip {u : Space → F} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (x : Space) (j : Axis) (s : ℝ), ‖u (x + s • axis j) - u x‖ ≤ |s| * K)
    (x y : Space) : ‖u y-u x‖ ≤ 3 * K * ‖y-x‖ := by
  let p := x + (y 0-x 0) • axis 0
  let q := p + (y 1-x 1) • axis 1
  have hs (z : Space) (j : Axis) :
      ‖u (z + (y j-x j) • axis j) - u z‖ ≤ ‖y-x‖*K :=
    (h z j _).trans (mul_le_mul_of_nonneg_right
      (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (y-x) j) hK)
  have h₁ := hs x 0
  have h₂ := hs p 1
  have h₃ := hs q 2
  rw [show q + (y 2-x 2) • axis 2 = y from walk x y] at h₃
  have hh := dist_triangle4 (u y) (u q) (u p) (u x)
  simp only [dist_eq_norm] at hh
  change ‖u p-u x‖ ≤ _ at h₁
  change ‖u q-u p‖ ≤ _ at h₂
  linarith

theorem Converges.continuous (L : Converges a b U g) (H : Scheme A f v a b δ U W)
    (w : List Axis) : ContinuousOn (g w) (Icc a b ×ˢ (univ : Set Space)) := by
  obtain ⟨K,hK,hk⟩ := L.time_lipschitz H w
  obtain ⟨M,hM,hm⟩ := L.one_direction H w
  rintro ⟨t,x⟩ hp
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  have hc : ContinuousAt (fun q : Point => K * ‖q.1-t‖ + 3*M*‖q.2-x‖) (t,x) := by fun_prop
  have ht := hc.continuousWithinAt (s := Icc a b ×ˢ (univ : Set Space))
  rw [ContinuousWithinAt] at ht
  simp only [sub_self,norm_zero,mul_zero,add_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [self_mem_nhdsWithin] with q hq
  have h₁ := hk q.2 q.1 t hq.1 hp.1
  have h₂ := space_lip (u := fun z => g w (t,z)) hM.le (hm t hp.1) x q.2
  have h₃ := dist_triangle (g w q) (g w (t,q.2)) (g w (t,x))
  simp only [dist_eq_norm] at h₃
  exact h₃.trans (add_le_add h₁ h₂)

variable {ι : Type*} {l : Filter ι} {T : ι → ℝ} {N : ι → ℕ} {t : ℝ}

theorem Converges.moving (L : Converges a b U g) (H : Scheme A f v a b δ U W)
    (w : List Axis) (x : Space) (hn : Tendsto N l meshFilter)
    (ht : Tendsto T l (𝓝 t)) (he : ∀ᶠ i in l, T i ∈ Icc a b) (h : t ∈ Icc a b) :
    Tendsto (fun i => evaluate U w (N i) (T i,x)) l (𝓝 (g w (t,x))) := by
  obtain ⟨K,hK,hk⟩ := H.time_lipschitz w
  have ht₀ := (ht.sub_const t).norm.const_mul K
  simp only [sub_self,norm_zero,mul_zero] at ht₀
  have h₀ := (L.pointwise w (t,x) h).comp hn
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := ht₀.add (tendsto_iff_norm_sub_tendsto_zero.mp h₀)
  rw [zero_add] at hh
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hh
  filter_upwards [he] with i hi
  have h₂ := dist_triangle (evaluate U w (N i) (T i,x))
    (evaluate U w (N i) (t,x)) (g w (t,x))
  simp only [dist_eq_norm] at h₂
  exact h₂.trans (add_le_add_left (hk _ _ _ _ hi h) _)

theorem central_error {m : ℕ} [NeZero m] {z : Grid m → F} {K : ℝ} (j : Axis)
    (hk : ∀ i, ‖diff j (diff j z) i‖ ≤ K) (i : Grid m) :
    ‖central j z i - diff j z i‖ ≤ 2⁻¹ * ((m:ℝ)⁻¹*K) := by
  have he : central j z i - diff j z i =
      (2:ℝ)⁻¹ • (diff j z (i-Pi.single j 1) - diff j z i) := by
    unfold central
    module
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa [sub_eq_add_neg,abs_div,abs_of_pos (positive m)] using one_bound hk i (-1)

theorem Converges.central_limit (L : Converges a b U g) (H : Scheme A f v a b δ U W)
    (j : Axis) (x : Space) (hn : Tendsto N l meshFilter)
    (ht : Tendsto T l (𝓝 t)) (he : ∀ᶠ i in l, T i ∈ Icc a b) (h : t ∈ Icc a b) :
    Tendsto (fun i => central j (U (N i + 1) (T i)) (sample (N i + 1) x))
      l (𝓝 (g [j] (t,x))) := by
  obtain ⟨K,_,hk⟩ := H.uniform 2
  have h₀ := L.moving H [j] x hn ht he h
  have h₁ := ((mesh_small.comp hn).mul_const K).const_mul ((2:ℝ)⁻¹)
  simp only [zero_mul,mul_zero] at h₁
  have hh : Tendsto (fun i => central j (U (N i + 1) (T i)) (sample (N i + 1) x) -
      evaluate U [j] (N i) (T i,x)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h₁
    filter_upwards [he] with i hi
    exact central_error j (z := U (N i + 1) (T i))
      (fun k => (hk (N i + 1) _ hi [j,j] (by simp) k).1) (sample (N i + 1) x)
  simpa only [sub_add_cancel,zero_add] using hh.add h₀

def field (A : MatrixField F) (f : Point × F × V → F) (v : Point → V)
    (g : List Axis → Point → F) (p : Point) :=
  (∑ j, A j (p,g [] p) (g [j] p)) + f (p,g [] p,v p)

theorem rhs_lift (h : Coefficients A f v) (m : ℕ) [NeZero m] (x : Space)
    (t : ℝ) (z : Grid m → F) :
    rhs A f v t z (sample m x) =
      (∑ j, A j ((t,site m x),z (sample m x)) (central j z (sample m x))) +
        f ((t,site m x),z (sample m x),v (t,site m x)) := by
  obtain ⟨e,he⟩ := mesh_period m t x
  rw [he]
  simp only [rhs,h.matrix_period,h.source_period,h.forcing_period]

theorem Converges.rhs_limit (L : Converges a b U g) (H : Scheme A f v a b δ U W)
    (x : Space) (hn : Tendsto N l meshFilter)
    (ht : Tendsto T l (𝓝 t)) (he : ∀ᶠ i in l, T i ∈ Icc a b) (h : t ∈ Icc a b) :
    Tendsto (fun i => evaluate W [] (N i) (T i,x)) l (𝓝 (field A f v g (t,x))) := by
  have hc := H.coefficients
  have hp := ht.prodMk_nhds ((mesh_approaches x).comp hn)
  have hu := L.moving H [] x hn ht he h
  have h₁ := hc.forcing.continuous.continuousAt.tendsto.comp hp
  have h₂ := hc.source.continuous.continuousAt.tendsto.comp
    (hp.prodMk_nhds (hu.prodMk_nhds h₁))
  have h₃ (j : Axis) := (hc.matrix j).continuous.continuousAt.tendsto.comp (hp.prodMk_nhds hu)
  have h₄ (j : Axis) := L.central_limit H j x hn ht he h
  have hv : Continuous (fun y : (F →L[ℝ] F) × F => y.1 y.2) :=
    continuous_fst.clm_apply continuous_snd
  have h₅ := tendsto_finsetSum Finset.univ (fun j _ => hv.continuousAt.tendsto.comp
    ((h₃ j).prodMk_nhds (h₄ j)))
  refine (h₅.add h₂).congr' ?_
  filter_upwards [he] with i hi
  simp only [evaluate,jet,Function.comp_apply,H.equation _ _ hi,rhs_lift hc]

theorem Converges.field_continuous (L : Converges a b U g) (H : Scheme A f v a b δ U W) :
    ContinuousOn (field A f v g) (Icc a b ×ˢ (univ : Set Space)) := by
  have hc := H.coefficients
  have hu := L.continuous H []
  exact (continuousOn_finsetSum _ fun j _ =>
    (((hc.matrix j).continuous.comp_continuousOn (continuousOn_id.prodMk hu)).clm_apply
      (L.continuous H [j]))).add
    (hc.source.continuous.comp_continuousOn
      (continuousOn_id.prodMk (hu.prodMk hc.forcing.continuous.continuousOn)))

theorem Converges.time (L : Converges a b U g) (H : Scheme A f v a b δ U W)
    (x : Space) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun r => g [] (r,x)) (field A f v g (t,x)) t := by
  refine hasDerivAt_of_tendstoLocallyUniformlyOn (l := meshFilter)
    (f := fun n r => evaluate U [] n (r,x)) (f' := fun n r => evaluate W [] n (r,x))
    (g' := fun r => field A f v g (r,x)) isOpen_Ioo ?_ ?_ ?_ ht
  · apply isOpen_Ioo.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro s hs
    have hs' : ∀ᶠ i : ℕ × ℝ in meshFilter ×ˢ 𝓝 s, i.2 ∈ Icc a b :=
      tendsto_snd.eventually (mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self)
    have hh := L.rhs_limit H x tendsto_fst tendsto_snd hs' (Ioo_subset_Icc_self hs)
    have hc := (L.field_continuous H).continuousAt
      (prod_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self)
        (show (univ : Set Space) ∈ 𝓝 x from univ_mem))
    have hm := hc.tendsto.comp ((tendsto_snd (f := meshFilter)).prodMk_nhds
      (tendsto_const_nhds (x := x)))
    exact (hm.prodMk_nhds hh).mono_right (nhds_le_uniformity _)
  · exact Eventually.of_forall fun n r hr => H.jet_time (n+1) [] r (Ioo_subset_Icc_self hr)
      (sample (n+1) x)
  · exact fun s hs => L.pointwise [] (s,x) (Ioo_subset_Icc_self hs)

theorem Converges.bounds (L : Converges a b U g) (H : Scheme A f v a b δ U W)
    (x : Space) (ht : t ∈ Icc a b) :
    ‖g [] (t,x)‖ ≤ δ ∧ ‖field A f v g (t,x)‖ ≤ δ ∧ ∀ j, ‖g [j] (t,x)‖ ≤ δ := by
  have hw := L.rhs_limit H x (show Tendsto id meshFilter meshFilter from tendsto_id) tendsto_const_nhds
    (Eventually.of_forall fun _ => ht) ht
  have hh (n : ℕ) := H.small (n+1) t ht (sample (n+1) x)
  exact ⟨le_of_tendsto (L.pointwise [] (t,x) ht).norm (Eventually.of_forall fun n => (hh n).1),
    le_of_tendsto hw.norm (Eventually.of_forall fun n => (hh n).2.1),
    fun j => le_of_tendsto (L.pointwise [j] (t,x) ht).norm
      (Eventually.of_forall fun n => (hh n).2.2 j)⟩

end Limit

end NullPenrose.Characteristic.Quasilinear
