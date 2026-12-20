module

public import NullPenrose.Characteristic.QuasilinearCrossInitial
public import NullPenrose.Characteristic.QuasilinearCrossAtlas
public import NullPenrose.Restart.CornerEinsteinAtlas

/-!
# Corrected first jets for the Einstein–Maxwell characteristic data
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Chart Chart.Einstein
open NullPenrose.Characteristic.Quasilinear.Wave
open NullPenrose.ShearedFit.RN.Pulse.Development
open scoped Matrix.Norms.Operator

variable {B : GaugeData} {ν a a' b U V W : ℝ} {q : Slice}
  {f g : Slice → Value} {Ω : Set Plane} {Z : Set Slice}

theorem actual_equation (h : Actual B ν f q) (hf : ContDiffAt ℝ ∞ f q) :
    (q,f q) ∈ (formula B ν).domain ∧ (formula B ν).op f q = 0 :=
  ⟨(metric_unit f q).mpr h.nonsingular,(system_iff_at B ν hf h.nonsingular).mp h.reduced⟩

theorem actual_axis (h : Actual B ν f q) (hf : ContDiffAt ℝ ∞ f q) (hx : q ∈ axes) :
    Admissible (formula B ν) f q ∧ errors B f q = 0 := by
  obtain ⟨hd,ho⟩ := actual_equation h hf
  refine ⟨⟨hd,?_,ho⟩,Prod.ext h.wave h.lorenz⟩
  change Canonical (symbol (q,f q))
  rw [← symbol_eq]
  exact (h.axes hx).1

theorem TraceMatch.full_first (h : TraceMatch f g a Ω) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hΩ : IsOpen Ω)
    (ha : a < q.1) (hq : q.1 ≤ 0) (hx : q.2.2 ∈ Ω) (hv : q.2.1 = 0) :
    f q = g q ∧ fderiv ℝ f q = fderiv ℝ g q := by
  obtain ⟨he,hd⟩ := h.first hf hg hΩ ha hq hx
  obtain ⟨he',hd'⟩ := correct_short hf hg hv
  exact ⟨he.symm.trans he',hd.symm.trans hd'⟩

theorem TraceMatch.initial_data (h : TraceMatch f g a Ω)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hΩ : IsOpen Ω) (hs : ∀ q ∈ Z, a < q.1 ∧ q.2.2 ∈ Ω)
    (hl : ∀ q ∈ Z, q ∈ axes → q.1 ≤ 0 → Actual B ν f q)
    (hr : ∀ q ∈ Z, q.2.1 = 0 → 0 < q.1 →
      Admissible (formula B ν) g q ∧ errors B g q = 0) :
    Initial B ν (correct f g) Z := by
  refine ⟨h.initial hf hg hΩ hs
    (fun q hq hx hy => (actual_axis (hl q hq hx hy) hf.contDiffAt hx).1)
    (fun q hq hx hy => (hr q hq hx hy).1),?_⟩
  intro p hp hx
  rcases le_or_gt p.1 0 with hy | hy
  · obtain ⟨he,hd⟩ := h.first hf hg hΩ (hs p hp).1 hy (hs p hp).2
    rw [errors_congr B (correct_smooth hf hg) hf he hd]
    exact (actual_axis (hl p hp hx hy) hf.contDiffAt hx).2
  have hv := (show p.1 = 0 ∨ p.2.1 = 0 from hx).resolve_left hy.ne'
  obtain ⟨he,hd⟩ := correct_short hf hg hv
  rw [errors_congr B (correct_smooth hf hg) hg he hd]
  exact (hr p hp hv hy).2

theorem TraceMatch.known (h : TraceMatch f g a Ω)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hΩ : IsOpen Ω) (ha : a < a') {Ω' : Set Plane} (hx : Ω' ⊆ Ω)
    (hl : ∀ q ∈ strip a' 0 V Ω', Actual B ν f q) :
    KnownSide (formula B ν) f (correct f g) a' V Ω' := by
  refine ⟨⟨univ,isOpen_univ,subset_univ _,hf.contDiffOn⟩,
    fun q hq => actual_equation (hl q hq) hf.contDiffAt,?_⟩
  intro p hp _
  exact (h.first hf hg hΩ (ha.trans_le hp.1.1) hp.1.2 (hx hp.2.2)).1.symm

end NullPenrose.Characteristic.Goursat.Crossing
