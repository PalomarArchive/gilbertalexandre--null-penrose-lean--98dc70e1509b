module

public import NullPenrose.Characteristic.GaussianChart

/-!
# Matching the Levi-Civita connections

Derivatives along the closed sheet agree by differentiating on the open
tube and extending to the two boundary cuts. Together with the transverse
matching this proves the full four-dimensional Koszul formula for the
given metric.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

lemma tube_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Base → F} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {T : V3 → ℝ} (ht : Continuous T) (hp : ∀ x ∈ S2, 0 < T x)
    (he : EqOn f g (tube T)) {z : Base} (hz : z ∈ tube T) {a : Base}
    (ha : a.2 ⬝ᵥ z.2 = 0) : fderiv ℝ f z a = fderiv ℝ g z a := by
  let L (f : Base → F) (s : ℝ) := fderiv ℝ f (s,z.2) a
  have hc (f : Base → F) (h : ContDiff ℝ 1 f) : Continuous (L f) :=
    ((h.continuous_fderiv one_ne_zero).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hd : EqOn (L f) (L g) (Ioo 0 (T z.2)) := by
    intro s hs
    obtain ⟨γ,hγ,hγ',hγx⟩ := Collar.sphere_curve hz.1 ha
    let c (t : ℝ) : Base := (s+t*a.1,γ t)
    have h0 : c 0 = (s,z.2) := by simp [c,hγ]
    have hd : HasDerivAt c a 0 :=
      ((((hasDerivAt_id' (0:ℝ)).mul_const a.1).const_add s).prodMk hγ').congr_deriv
        (by simp)
    have hU : IsOpen {p : Base | 0 < p.1 ∧ p.1 < T p.2} :=
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst (ht.comp continuous_snd))
    have hmem : c 0 ∈ {p : Base | 0 < p.1 ∧ p.1 < T p.2} := h0.symm ▸
      (show (s,z.2) ∈ {p : Base | 0 < p.1 ∧ p.1 < T p.2} from hs)
    have he' : f ∘ c =ᶠ[𝓝 0] g ∘ c := by
      filter_upwards [hd.continuousAt.eventually (hU.eventually_mem hmem)] with t ht'
      exact he ⟨hγx t, ht'.1.le, ht'.2.le⟩
    have hline (f : Base → F) (h : ContDiff ℝ 1 f) :
        HasDerivAt (f ∘ c) (L f s) 0 :=
      (h.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h0.symm
    exact (hline f hf).unique ((hline g hg).congr_of_eventuallyEq he')
  exact hd.of_subset_closure (hc f hf).continuousOn (hc g hg).continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo (hp _ hz.1).ne]) hz.2

lemma horizon_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Event → F} (hf : ContDiff ℝ 1 f) (z a : Base) :
    fderiv ℝ (f ∘ atH) z a = fderiv ℝ f (atH z) (atH a) := by
  have hd : HasDerivAt (fun t => atH (axis z a t)) (atH a) 0 :=
    (axis_deriv z a).fst.prodMk ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (axis_deriv z a).snd)
  apply along_unique (hf.comp atH_smooth)
  exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
    (by rw [axis_zero])

namespace Raw

variable (M : Raw)

lemma component_C2 (a b : Event) : ContDiff ℝ 2 fun y => M.g y a b :=
  (M.smooth.clm_apply contDiff_const).clm_apply contDiff_const

lemma d_eq (y a b c : Event) :
    M.d y a b c = fderiv ℝ (fun t => M.g t b c) y a :=
  (M.first y a b c).unique (derivative ((M.component_C2 b c).of_le (by norm_num)) y a)

def K (y a b c : Event) :=
  (M.d y a b c + M.d y b a c - M.d y c a b) / 2

end Raw

namespace Chart

variable (C : Chart) (h : C.S.NullConvergence)
local notation "D" => C.data h

lemma metric_first {z : Base} (hz : z ∈ tube C.S.T) (a : Event) {b c : Event}
    (hb : Tan z.2 b) (hc : Tan z.2 c) (ha : Tan z.2 a) :
    C.M.d (atH z) a b c = fderiv ℝ (fun y => (D).metric y b c) (atH z) a := by
  have h₁ := (C.M.component_C2 b c).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have h₂ := ((D).metric_C2 b c).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have hd := tube_diff (h₁.comp atH_smooth) (h₂.comp atH_smooth) C.S.time.continuous C.S.hT
    (fun z hz => C.metric_eq h hz b c) hz (a := foot a) ha
  rw [horizon_diff h₁, horizon_diff h₂] at hd
  have ht := C.metric_transverse h hz hb hc
  rw [C.M.d_eq] at ht ⊢
  have he : a = atH (foot a) + a.2.1 • other := by simp [atH,foot,other]
  rw [he, map_add, map_add, map_smul, map_smul, hd, ht]

theorem koszul {z : Base} (hz : z ∈ tube C.S.T) {a b c : Event}
    (ha : Tan z.2 a) (hb : Tan z.2 b) (hc : Tan z.2 c) :
    C.M.K (atH z) a b c = flat ((D).connection z a b) ((D).lift (atH z) c) := by
  rw [Raw.K, C.metric_first h hz a hb hc ha, C.metric_first h hz b ha hc hb,
    C.metric_first h hz c ha hb hc, ← (D).koszul hz ha hb hc]
  ring

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
