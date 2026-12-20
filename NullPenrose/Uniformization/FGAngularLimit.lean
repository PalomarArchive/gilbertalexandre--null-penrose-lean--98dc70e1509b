module

public import NullPenrose.Uniformization.FGAngularFrame

/-!
# Convergence of changing angular frames

Use continuously varying points and tangent vectors on the sphere as
probes. Composition and inversion preserve convergence through order two,
and the oriented angular Jacobians converge through order one. Compactness
is used to control inverse images without any off-sphere extension estimates.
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
open NullPenrose.SphereGreenOperator
open NullPenrose.Uniformization.Bondi.AngularMeasure

namespace AngularFlow

abbrev Field (E : Type) := ℕ → V3 → E

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Continuous convergence of values and first derivatives on the sphere.
The input point and the tangent vector may vary with the index. -/
structure Along (u : Field E) (u₀ : V3 → E) : Prop where
  diff : ∀ n (x : Sph), DifferentiableAt ℝ (u n) (pt x)
  diff₀ : ∀ x : Sph, DifferentiableAt ℝ u₀ (pt x)
  value : ∀ {ι : Type} {l : Filter ι} {n : ι → ℕ} {x : ι → Sph} {y},
    Tendsto n l atTop → Tendsto x l (𝓝 y) →
    Tendsto (fun i => u (n i) (pt (x i))) l (𝓝 (u₀ (pt y)))
  tangent : ∀ {ι : Type} {l : Filter ι} {n : ι → ℕ} {x : ι → Sph} {y}
    {v : ι → V3} {b : V3}, Tendsto n l atTop → Tendsto x l (𝓝 y) →
    Tendsto v l (𝓝 b) → (∀ i, pt (x i) ⬝ᵥ v i = 0) → pt y ⬝ᵥ b = 0 →
    Tendsto (fun i => fderiv ℝ (u (n i)) (pt (x i)) (v i)) l
      (𝓝 (fderiv ℝ u₀ (pt y) b))

lemma app_limit {ι : Type} {l : Filter ι} {f : ι → E →L[ℝ] H} {g : E →L[ℝ] H}
    {x : ι → E} {y : E} (hf : Tendsto f l (𝓝 g)) (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => f i (x i)) l (𝓝 (g y)) := by
  have h : Continuous (fun z : (E →L[ℝ] H) × E => z.1 z.2) := by fun_prop
  exact (h.tendsto (g,y)).comp (hf.prodMk_nhds hx)

namespace Along

variable {u v : Field E} {u₀ v₀ : V3 → E}

lemma const (h : ∀ x : Sph, ContDiffAt ℝ 1 u₀ (pt x)) :
    Along (fun _ => u₀) u₀ := by
  refine ⟨fun _ x => (h x).differentiableAt one_ne_zero,
    fun x => (h x).differentiableAt one_ne_zero,?_,?_⟩
  · intro ι l n x y _ hx
    exact (h y).continuousAt.tendsto.comp ((continuous_pt.tendsto _).comp hx)
  · intro ι l n x y w b _ hx hw _ _
    have hd := (h y).continuousAt_fderiv one_ne_zero
    exact app_limit (hd.tendsto.comp ((continuous_pt.tendsto _).comp hx)) hw

lemma congr (h : Along u u₀)
    (hd : ∀ n (x : Sph), DifferentiableAt ℝ (v n) (pt x))
    (hd₀ : ∀ x : Sph, DifferentiableAt ℝ v₀ (pt x))
    (he : ∀ n (x : Sph), u n (pt x) = v n (pt x))
    (he₀ : ∀ x : Sph, u₀ (pt x) = v₀ (pt x)) : Along v v₀ := by
  refine ⟨hd,hd₀,?_,?_⟩
  · intro ι l n x y hn hx
    rw [← he₀ y]
    exact (h.value hn hx).congr (fun i => he _ _)
  · intro ι l n x y w b hn hx hw ht hb
    rw [← derivative_on_sphere (h.diff₀ y) (hd₀ y) he₀ hb]
    exact (h.tangent hn hx hw ht hb).congr fun i =>
      derivative_on_sphere (h.diff _ _) (hd _ _) (he _) (ht i)

lemma map {g : E → H} (h : Along u u₀)
    (hg : ∀ n (x : Sph), ContDiffAt ℝ 1 g (u n (pt x)))
    (hg₀ : ∀ x : Sph, ContDiffAt ℝ 1 g (u₀ (pt x))) :
    Along (fun n => g ∘ u n) (g ∘ u₀) := by
  have hd (n : ℕ) (x : Sph) := (hg n x).differentiableAt one_ne_zero
  have hd₀ (x : Sph) := (hg₀ x).differentiableAt one_ne_zero
  refine ⟨fun n x => (hd n x).comp _ (h.diff n x),fun x => (hd₀ x).comp _ (h.diff₀ x),?_,?_⟩
  · intro ι l n x y hn hx
    exact (hg₀ y).continuousAt.tendsto.comp (h.value hn hx)
  · intro ι l n x y w b hn hx hw ht hb
    have h₀ := ((hg₀ y).continuousAt_fderiv one_ne_zero).tendsto.comp (h.value hn hx)
    rw [fderiv_comp _ (hd₀ y) (h.diff₀ y),ContinuousLinearMap.comp_apply]
    refine (app_limit h₀ (h.tangent hn hx hw ht hb)).congr (fun i => ?_)
    rw [fderiv_comp _ (hd _ _) (h.diff _ _),ContinuousLinearMap.comp_apply]
    rfl

lemma smooth {g : E → H} (h : Along u u₀) (hg : ContDiff ℝ 1 g) :
    Along (fun n => g ∘ u n) (g ∘ u₀) :=
  h.map (fun _ _ => hg.contDiffAt) (fun _ => hg.contDiffAt)

lemma prod {w : Field H} {w₀ : V3 → H} (h : Along u u₀) (g : Along w w₀) :
    Along (fun n v => (u n v,w n v)) (fun v => (u₀ v,w₀ v)) := by
  refine ⟨fun n x => (h.diff n x).prodMk (g.diff n x),
    fun x => (h.diff₀ x).prodMk (g.diff₀ x),?_,?_⟩
  · intro ι l n x y hn hx
    exact (h.value hn hx).prodMk_nhds (g.value hn hx)
  · intro ι l n x y a b hn hx ha ht hb
    have h₀ := ((h.diff₀ y).hasFDerivAt.prodMk (g.diff₀ y).hasFDerivAt).fderiv
    rw [h₀,ContinuousLinearMap.prod_apply]
    refine ((h.tangent hn hx ha ht hb).prodMk_nhds
      (g.tangent hn hx ha ht hb)).congr (fun i => ?_)
    rw [((h.diff (n i) (x i)).hasFDerivAt.prodMk
      (g.diff (n i) (x i)).hasFDerivAt).fderiv]
    rfl

lemma param {s : ℕ → E} {s₀ : E} (hs : Tendsto s atTop (𝓝 s₀)) :
    Along (fun n _ => s n) (fun _ => s₀) := by
  refine ⟨fun _ _ => differentiableAt_const _,fun _ => differentiableAt_const _,
    fun hn _ => hs.comp hn,?_⟩
  intro ι l n x y a b hn hx ha ht hb
  simp
  exact tendsto_const_nhds

lemma joint {s : ℕ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀))
    {f : ℝ × V3 → E} (hf : ContDiff ℝ 1 f) :
    Along (fun n v => f (s n,v)) (fun v => f (s₀,v)) :=
  ((param hs).prod (const (u₀ := id) (fun _ => contDiffAt_id))).smooth hf


lemma add (h : Along u u₀) (g : Along v v₀) :
    Along (fun n p => u n p + v n p) (fun p => u₀ p + v₀ p) :=
  (h.prod g).smooth (g := fun p : E × E => p.1 + p.2) (by fun_prop)

lemma pi {I : Type} [Fintype I] {a : I → Field E} {a₀ : I → V3 → E}
    (h : ∀ i, Along (a i) (a₀ i)) :
    Along (fun n p i => a i n p) (fun p i => a₀ i p) := by
  refine ⟨fun n x => differentiableAt_pi.mpr (fun i => (h i).diff n x),
    fun x => differentiableAt_pi.mpr (fun i => (h i).diff₀ x),?_,?_⟩
  · intro ι l n x y hn hx
    exact tendsto_pi_nhds.mpr (fun i => (h i).value hn hx)
  · intro ι l n x y v b hn hx hv ht hb
    rw [(hasFDerivAt_pi.mpr (fun i => ((h i).diff₀ y).hasFDerivAt)).fderiv]
    refine tendsto_pi_nhds.mpr fun i => ((h i).tangent hn hx hv ht hb).congr (fun j => ?_)
    rw [(hasFDerivAt_pi.mpr (fun i => ((h i).diff (n j) (x j)).hasFDerivAt)).fderiv]
    rfl

end Along

variable {f : ℕ → Diffeo} {f₀ : Diffeo}

def Points (f : ℕ → Diffeo) (f₀ : Diffeo) : Prop :=
  ∀ {ι : Type} {l : Filter ι} {n : ι → ℕ} {x : ι → Sph} {y},
    Tendsto n l atTop → Tendsto x l (𝓝 y) →
    Tendsto (fun i => (f (n i)).φ (x i)) l (𝓝 (f₀.φ y))

def Frames (f : ℕ → Diffeo) (f₀ : Diffeo) : Prop :=
  ∀ {ι : Type} {l : Filter ι} {n : ι → ℕ} {x : ι → Sph} {y},
    Tendsto n l atTop → Tendsto x l (𝓝 y) →
    Tendsto (fun i => (f (n i)).frame (pt (x i))) l (𝓝 (f₀.frame (pt y)))

lemma Frames.derivative (h : Frames f f₀)
    {ι : Type} {l : Filter ι} {n : ι → ℕ} {x : ι → Sph} {y}
    {v : ι → V3} {b : V3} (hn : Tendsto n l atTop) (hx : Tendsto x l (𝓝 y))
    (hv : Tendsto v l (𝓝 b)) (ht : ∀ i, pt (x i) ⬝ᵥ v i = 0) (hb : pt y ⬝ᵥ b = 0) :
    Tendsto (fun i => fderiv ℝ (f (n i)).F (pt (x i)) (v i)) l
      (𝓝 (fderiv ℝ f₀.F (pt y) b)) := by
  rw [← f₀.frame_tangent hb]
  exact (app_limit (h hn hx) hv).congr (fun i => (f _).frame_tangent (ht i))

lemma Frames.symm (h : Frames f f₀) (hp : Points (fun n => (f n).symm) f₀.symm) :
    Frames (fun n => (f n).symm) f₀.symm := by
  intro ι l n x y hn hx
  have hv := ((f₀.frame_invertible (f₀.φ.symm y)).contDiffAt_map_inverse
    (n := 1)).continuousAt.tendsto.comp (h hn (hp hn hx))
  rw [f₀.frame_inverse]
  exact hv.congr (fun i => ((f _).frame_inverse _).symm)

lemma Along.precomp {u : Field E} {u₀ : V3 → E}
    (hu : Along u u₀) (hp : Points f f₀) (hf : Frames f f₀) :
    Along (fun n => u n ∘ (f n).F) (u₀ ∘ f₀.F) := by
  have hd (n : ℕ) (x : Sph) : DifferentiableAt ℝ (u n) ((f n).F (pt x)) := by
    rw [(f n).f_eq]
    exact hu.diff n _
  have hd₀ (x : Sph) : DifferentiableAt ℝ u₀ (f₀.F (pt x)) := by
    rw [f₀.f_eq]
    exact hu.diff₀ _
  refine ⟨fun n x => (hd n x).comp _ ((f n).diff x),
    fun x => (hd₀ x).comp _ (f₀.diff x),?_,?_⟩
  · intro ι l n x y hn hx
    simp only [Function.comp_apply,Diffeo.f_eq]
    exact hu.value hn (hp hn hx)
  · intro ι l n x y v b hn hx hv ht hb
    have h := hu.tangent hn (hp hn hx) (hf.derivative hn hx hv ht hb)
      (fun i => (f _).tangent _ _ (ht i)) (f₀.tangent _ _ hb)
    rw [fderiv_comp _ (hd₀ y) (f₀.diff _),ContinuousLinearMap.comp_apply,f₀.f_eq]
    exact h.congr (fun i => by
      rw [fderiv_comp _ (hd _ _) ((f _).diff _),ContinuousLinearMap.comp_apply,Diffeo.f_eq])

/-- Continuous angular convergence through the second derivative. -/
structure Converges (f : ℕ → Diffeo) (f₀ : Diffeo) : Prop where
  point : Points f f₀
  frame : Along (fun n => (f n).frame) f₀.frame

namespace Converges

lemma frames (h : Converges f f₀) : Frames f f₀ := h.frame.value

lemma const (g : Diffeo) : Converges (fun _ => g) g :=
  ⟨fun _ hx => (g.φ.continuous.tendsto _).comp hx,Along.const g.frame_regular⟩

lemma congr {g : ℕ → Diffeo} {g₀ : Diffeo} (h : Converges f f₀)
    (he : ∀ n x, (f n).φ x = (g n).φ x) (he₀ : ∀ x, f₀.φ x = g₀.φ x) :
    Converges g g₀ := by
  refine ⟨?_,h.frame.congr (fun n x => ((g n).frame_regular x).differentiableAt one_ne_zero)
    (fun x => (g₀.frame_regular x).differentiableAt one_ne_zero)
    (fun n => Diffeo.frame_congr (he n)) (Diffeo.frame_congr he₀)⟩
  intro ι l n x y hn hx
  rw [← he₀]
  exact (h.point hn hx).congr (fun i => he _ _)

lemma symm (h : Converges f f₀) (hp : Points (fun n => (f n).symm) f₀.symm) :
    Converges (fun n => (f n).symm) f₀.symm := by
  have h₁ := h.frame.precomp (f := fun n => (f n).symm) (f₀ := f₀.symm) hp (Frames.symm (f := f) (f₀ := f₀) h.frames hp)
  have h₂ := h₁.map (g := ContinuousLinearMap.inverse)
    (fun n x => by
      rw [Function.comp_apply,Diffeo.f_eq]
      exact ((f n).frame_invertible _).contDiffAt_map_inverse)
    (fun x => by
      rw [Function.comp_apply,Diffeo.f_eq]
      exact (f₀.frame_invertible _).contDiffAt_map_inverse)
  exact ⟨hp,h₂.congr
    (fun n x => ((f n).symm.frame_regular x).differentiableAt one_ne_zero)
    (fun x => (f₀.symm.frame_regular x).differentiableAt one_ne_zero)
    (fun n x => by rw [Function.comp_apply,Function.comp_apply,Diffeo.f_eq,Diffeo.frame_inverse]; rfl)
    (fun x => by rw [Function.comp_apply,Function.comp_apply,Diffeo.f_eq,Diffeo.frame_inverse]; rfl)⟩

lemma comp {g : ℕ → Diffeo} {g₀ : Diffeo} (h : Converges f f₀) (k : Converges g g₀) :
    Converges (fun n => (f n).comp (g n)) (f₀.comp g₀) := by
  have h₁ := ((h.frame.precomp (f := g) (f₀ := g₀) k.point k.frames).prod k.frame).smooth
    (g := fun p : End3 × End3 => p.1.comp p.2) (by fun_prop)
  exact ⟨fun hn hx => h.point hn (k.point hn hx),h₁.congr
    (fun n x => (((f n).comp (g n)).frame_regular x).differentiableAt one_ne_zero)
    (fun x => ((f₀.comp g₀).frame_regular x).differentiableAt one_ne_zero)
    (fun n x => by rw [Function.comp_apply,Function.comp_apply,Diffeo.f_eq,Diffeo.frame_comp])
    (fun x => by rw [Function.comp_apply,Function.comp_apply,Diffeo.f_eq,Diffeo.frame_comp])⟩

lemma jacobian (h : Converges f f₀) :
    Along (fun n => (f n).jacobian) f₀.jacobian :=
  h.frame.smooth (Diffeo.det_smooth.of_le (by simp))

end Converges

lemma uniform_sky {P : ℕ → Sph → Prop}
    (h : ∀ y, ∀ᶠ p : ℕ × Sph in atTop ×ˢ 𝓝 y, P p.1 p.2) :
    ∀ᶠ n in atTop, ∀ x, P n x := by
  have h' : ∀ᶠ p : ℕ × Sph in atTop ×ˢ 𝓝ˢ (univ : Set Sph), P p.1 p.2 := by
    rw [isCompact_univ.prod_nhdsSet_eq_biSup]
    exact eventually_iSup.mpr (fun x => eventually_iSup.mpr (fun _ => h x))
  exact h'.curry.mono fun _ hn x => hn.self_of_nhdsSet x (mem_univ x)

lemma points_of_frames (h : Frames f f₀) : Points f f₀ := by
  intro ι l n x y hn hx
  have ha := app_limit (h hn hx) ((continuous_pt.tendsto _).comp hx)
  simp only [Function.comp_apply,Diffeo.frame_normal] at ha
  rw [tendsto_subtype_rng]
  have hl := (lift.continuous.tendsto _).comp ha
  simpa only [Function.comp_def,lift_pt] using hl

lemma Points.inverse (h : Points f f₀) :
    Points (fun n => (f n).symm) f₀.symm := by
  intro ι l n x y hn hx
  have he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ u, dist ((f n).φ u) (f₀.φ u) < ε := by
    intro ε hε
    refine uniform_sky (fun u => ?_)
    have ht := (h tendsto_fst tendsto_snd).dist
      ((f₀.φ.continuous.tendsto u).comp tendsto_snd)
    rw [dist_self] at ht
    exact ht.eventually (gt_mem_nhds hε)
  have hu : Tendsto (fun i => f₀.φ ((f (n i)).φ.symm (x i))) l (𝓝 y) := by
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    filter_upwards [hn.eventually (he _ (half_pos hε)),
      Metric.tendsto_nhds.mp hx _ (half_pos hε)] with i hi hi'
    have hg := hi ((f (n i)).φ.symm (x i))
    rw [Homeomorph.apply_symm_apply,dist_comm] at hg
    exact lt_of_le_of_lt (dist_triangle _ (x i) y) ((add_lt_add hg hi').trans_eq (add_halves ε))
  exact ((f₀.φ.symm.continuous.tendsto y).comp hu).congr fun i =>
    f₀.φ.symm_apply_apply _

lemma Converges.inverse (h : Converges f f₀) :
    Converges (fun n => (f n).symm) f₀.symm :=
  h.symm (Points.inverse (f := f) (f₀ := f₀) h.point)

end AngularFlow

end NullPenrose.Uniformization.FG
end
