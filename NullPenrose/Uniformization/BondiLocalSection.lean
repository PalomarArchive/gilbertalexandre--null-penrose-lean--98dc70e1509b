module

public import NullPenrose.Uniformization.BondiAffineMetric

/-!
# Local regularity up to the initial affine level

The gauge chart is locally invertible across the initial cut, even
though the ray convention extends the lapse by a constant on the
other side. We use genuine local extensions. Taking an angular
derivative preserves the extension property at a boundary point.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {k : WithTop ℕ∞} {z : Base3}

def SectionAt (k : WithTop ℕ∞) (F : ℝ → V3 → Y) (z : Base3) :=
  ∃ f : Base3 → Y, ContDiffAt ℝ k f z ∧ ∀ᶠ p in 𝓝 z, 0 ≤ p.1 → F p.1 p.2 = f p

namespace SectionAt
variable {F : ℝ → V3 → Y} {G : ℝ → V3 → Z}

lemma of_uncurry (h : ContDiffAt ℝ k (Function.uncurry F) z) : SectionAt k F z :=
  ⟨_,h,Eventually.of_forall fun _ _ => rfl⟩

lemma of_le (h : SectionAt k F z) {m : WithTop ℕ∞} (hm : m ≤ k) : SectionAt m F z := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨_,hf.of_le hm,he⟩

lemma congr (h : SectionAt k F z) {K : ℝ → V3 → Y}
    (he : ∀ s, 0 ≤ s → ∀ y, K s y = F s y) : SectionAt k K z := by
  obtain ⟨f,hf,hf'⟩ := h
  refine ⟨f,hf,?_⟩
  filter_upwards [hf'] with p hp ht
  exact (he p.1 ht p.2).trans (hp ht)

lemma comp (h : SectionAt k F z) {g : Y → Z}
    (hg : ContDiff ℝ k g) : SectionAt k (fun s x => g (F s x)) z := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨g ∘ f,hg.contDiffAt.comp _ hf,?_⟩
  filter_upwards [he] with p hp ht
  exact congrArg g (hp ht)

lemma prod (h : SectionAt k F z) (h' : SectionAt k G z) :
    SectionAt k (fun s x => (F s x,G s x)) z := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hg'⟩ := h'
  refine ⟨fun p => (f p,g p),hf.prodMk hg,?_⟩
  filter_upwards [he,hg'] with p hp hp' ht
  exact Prod.ext (hp ht) (hp' ht)

lemma const (a : Y) : SectionAt k (fun _ _ => a) z :=
  ⟨_,contDiffAt_const,Eventually.of_forall fun _ _ => rfl⟩

lemma spatial {f : V3 → Y} (h : ContDiff ℝ k f) : SectionAt k (fun _ => f) z :=
  ⟨f ∘ Prod.snd,(h.comp contDiff_snd).contDiffAt,Eventually.of_forall fun _ _ => rfl⟩

lemma point : SectionAt k (fun _ y => y) z := spatial contDiff_id

lemma clm {L : ℝ → V3 → Y →L[ℝ] Z} (h : SectionAt k L z) (g : SectionAt k F z) :
    SectionAt k (fun s x => L s x (F s x)) z :=
  (h.prod g).comp (g := fun a => a.1 a.2) (contDiff_fst.clm_apply contDiff_snd)

lemma add {H : ℝ → V3 → Y} (h : SectionAt k F z) (g : SectionAt k H z) :
    SectionAt k (fun s x => F s x + H s x) z :=
  (h.prod g).comp (g := fun a => a.1 + a.2) (contDiff_fst.add contDiff_snd)

lemma sub {H : ℝ → V3 → Y} (h : SectionAt k F z) (g : SectionAt k H z) :
    SectionAt k (fun s x => F s x - H s x) z :=
  (h.prod g).comp (g := fun a => a.1 - a.2) (contDiff_fst.sub contDiff_snd)

lemma neg (h : SectionAt k F z) : SectionAt k (fun s x => -F s x) z :=
  h.comp (g := fun a => -a) contDiff_id.neg

lemma dot {a b : ℝ → V3 → V3} (h : SectionAt k a z) (g : SectionAt k b z) :
    SectionAt k (fun s x => a s x ⬝ᵥ b s x) z :=
  (h.prod g).comp (g := fun p => p.1 ⬝ᵥ p.2) (by unfold dotProduct; fun_prop)

variable {a b : ℝ → V3 → ℝ}

lemma smul (h : SectionAt k a z) (g : SectionAt k F z) :
    SectionAt k (fun s x => a s x • F s x) z :=
  (h.prod g).comp (g := fun p => p.1 • p.2) (contDiff_fst.smul contDiff_snd)

lemma mul (h : SectionAt k a z) (g : SectionAt k b z) :
    SectionAt k (fun s x => a s x * b s x) z := h.smul g

lemma sq (h : SectionAt k a z) : SectionAt k (fun s x => a s x ^ 2) z :=
  h.comp (g := fun t => t^2) (contDiff_id.pow 2)

lemma inv (h : SectionAt k a z) (hz : 0 ≤ z.1) (hp : a z.1 z.2 ≠ 0) :
    SectionAt k (fun s x => (a s x)⁻¹) z := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f⁻¹,hf.inv (by rw [← he.self_of_nhds hz];exact hp),?_⟩
  filter_upwards [he] with p ht h₀
  exact congrArg Inv.inv (ht h₀)

lemma div (h : SectionAt k a z) (g : SectionAt k b z) (hz : 0 ≤ z.1)
    (hp : b z.1 z.2 ≠ 0) : SectionAt k (fun s x => a s x / b s x) z :=
  (h.mul (g.inv hz hp)).congr (fun _ _ _ => div_eq_mul_inv _ _)

lemma sqrt (h : SectionAt k a z) (hz : 0 ≤ z.1) (hp : a z.1 z.2 ≠ 0) :
    SectionAt k (fun s x => Real.sqrt (a s x)) z := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨fun p => Real.sqrt (f p),hf.sqrt (by rw [← he.self_of_nhds hz];exact hp),?_⟩
  filter_upwards [he] with p ht h₀
  exact congrArg Real.sqrt (ht h₀)

lemma spatial_deriv {n : WithTop ℕ∞} (h : SectionAt n F z) (hk : k+1 ≤ n) :
    SectionAt k (fun s => fderiv ℝ (F s)) z := by
  obtain ⟨f,hf,he⟩ := h
  have hd := (hf.of_le ((le_add_self : (1:WithTop ℕ∞) ≤ k+1).trans hk)).eventually
    (by simp)
  refine ⟨fun p => (fderiv ℝ f p).comp Gauge.angle,
    (hf.fderiv_right hk).clm_comp contDiffAt_const,?_⟩
  filter_upwards [hd,eventually_eventually_nhds.mpr he] with p hp hq ht
  have hi : HasFDerivAt (fun y => (p.1,y)) Gauge.angle p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id _)
  have he' : F p.1 =ᶠ[𝓝 p.2] f ∘ (fun y => (p.1,y)) := by
    filter_upwards [hi.continuousAt.tendsto.eventually hq] with y hy
    exact hy ht
  exact he'.fderiv_eq.trans (((hp.differentiableAt one_ne_zero).hasFDerivAt.comp p.2 hi).fderiv)

lemma regular {H : ℝ → V3 → ℝ}
    (h : ∀ (s : ℝ), 0 ≤ s → ∀ x : Sph, SectionAt k H (s,pt x)) :
    Balance.Regular (fun s x => H s (pt x)) := by
  rintro ⟨s,x⟩ ⟨hs,-⟩
  obtain ⟨f,hf,he⟩ := h s hs x
  have hc : Continuous (fun p : ℝ × Sph => (p.1,pt p.2)) :=
    continuous_fst.prodMk (continuous_pt.comp continuous_snd)
  have h' := hf.continuousAt.comp (f := fun p : ℝ × Sph => (p.1,pt p.2))
    (x := (s,x)) hc.continuousAt
  refine h'.continuousWithinAt.congr_of_eventuallyEq ?_ (he.self_of_nhds hs)
  filter_upwards [self_mem_nhdsWithin, ((hc.tendsto (s,x)).eventually he).filter_mono
    nhdsWithin_le_nhds] with p hp hq
  exact hq hp.1

lemma slice {s : ℝ} (hs : 0 ≤ s) {x : V3} (h : SectionAt k F (s,x)) :
    ContDiffAt ℝ k (F s) x := by
  obtain ⟨f,hf,he⟩ := h
  have hi : ContDiff ℝ k (fun y : V3 => (s,y)) := contDiff_const.prodMk contDiff_id
  refine (hf.comp (f := fun y => (s,y)) x hi.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(hi.continuous.tendsto x).eventually he] with y hy
  exact hy hs

lemma divergence {U : ℝ → V3 → V3} (h : SectionAt 1 U z) :
    SectionAt 0 (fun s => Rest.divergence (U s)) z :=
  (point.prod (h.spatial_deriv (show (0:WithTop ℕ∞)+1 ≤ 1 by norm_num))).comp
    (g := fun p => tangentialTrace p.1 p.2) (contDiff_zero.mpr trace_continuous)

lemma gradient {n : WithTop ℕ∞} (h : SectionAt n a z) (hk : 1+1 ≤ n) :
    SectionAt 1 (fun s => tgrad (a s)) z :=
  (point.prod ((h.spatial_deriv hk).comp Jet.raise_smooth)).comp
    (g := fun p => tproj p.1 p.2) (contDiff_tproj contDiff_fst contDiff_snd)

end SectionAt

namespace Gauge
variable (D : Gauge) (O : Observer) {s : ℝ} (hs : 0 ≤ s) (x : V3)
include hs

lemma radius_section : SectionAt 2 D.R (s,x) := by
  obtain ⟨g,hg,he⟩ := D.local_inverse (D.R s x,x)
  rw [D.chart_radius hs] at hg he
  refine ⟨fun p => (g p).1,hg.fst,?_⟩
  filter_upwards [he] with p hp ht
  exact congrArg Prod.fst (D.chart_injective ((D.chart_radius ht p.2).trans hp.symm))

lemma tilted_section : SectionAt 2 (D.tilted O) (s,x) :=
  (D.radius_section hs x).div (SectionAt.spatial (f := O.f) (Boost.fac_C2 _ _))
    hs (O.fpos _).ne'

lemma logLapse_section : SectionAt 2 D.logLapse (s,x) :=
  (((D.radius_section hs x).prod SectionAt.point).comp
    (D.order.integrate (by decide : 0 < 2)).smooth).neg.congr
    (fun _ ht y => congrFun (D.logLapse_eq ht) y)

lemma scale_section : SectionAt 2 (D.scale O) (s,x) := by
  refine ((SectionAt.spatial (f := O.f) (Boost.fac_C2 _ _)).mul
    ((D.logLapse_section hs x).comp Real.contDiff_exp)).congr ?_
  intro t ht y
  simp only [scale,logLapse,Real.exp_log ((D.rays y).lapse_positive _)]

end Gauge

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
