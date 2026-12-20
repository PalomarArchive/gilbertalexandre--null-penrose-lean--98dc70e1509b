module

public import NullPenrose.Characteristic.QuasilinearStereoWeight
public import NullPenrose.Restart.CornerGlobalOverlap
public import NullPenrose.Restart.CornerStereoStrip

/-!
# Covariant extension of local gauge values
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Real Set Filter Topology Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN NullPenrose.Curvature Matrix
open Pulse.Development
open RadialChart (Mat Index Event)

variable {p : Spacetime} {i j k : Bool}

namespace GaugeExtension

abbrev Values := Bool → Spacetime → Spacetime × ℝ

def angleAt (i : Bool) (p : Spacetime) := point i (fromChart p).2.2

def coefficient (i k : Bool) (p : Spacetime) : ℝ :=
  weight k (angleAt i p)

theorem angleAt_continuous (i : Bool) : Continuous (angleAt i) :=
  (point_cont i).comp fromChart.continuous.snd.snd

theorem coefficient_smooth (i k : Bool) : ContDiff ℝ ∞ (coefficient i k) :=
  (weight_smooth k i).comp fromChart.contDiff.snd.snd

def term (f : Values) (i k : Bool) (p : Spacetime) : Spacetime × ℝ :=
  coefficient i k p •
    (Rechart.pullOne (Φ i k) (fun q => (f k q).1) p,(f k (Φ i k p)).2)

def total (f : Values) (i : Bool) := term f i false + term f i true

theorem in_core (h : coefficient i k p ≠ 0) : angleAt i p ∈ core k :=
  interior_subset (weight_support k (subset_closure h))

theorem term_smooth {f : Values} (hf : ∀ k, ContDiff ℝ ∞ (f k)) (i k : Bool) :
    ContDiff ℝ ∞ (term f i k) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hs : angleAt i p ∈ tsupport (weight k)
  · have hx : p ∈ Global.domain i k :=
      (core_inside k (interior_subset (weight_support k hs))).1
    have hφ := Global.smooth hx
    have ht := (hf k).contDiffAt.comp p hφ
    apply (coefficient_smooth i k).contDiffAt.smul
    refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun r => ?_) ht.snd
    simp only [Rechart.pullOne_apply]
    exact ContDiffAt.sum fun l _ =>
      (contDiffAt_jacMat hφ (by simp) l r).mul (contDiffAt_pi.mp ht.fst l)
  refine (contDiffAt_const (c := (0 : Spacetime × ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [(angleAt_continuous i).continuousAt.eventually
    (notMem_tsupport_iff_eventuallyEq.mp hs)] with q hq
  have hq' : coefficient i k q = 0 := hq
  rw [term,hq',zero_smul]

theorem angle_change (h : p ∈ Global.domain i j) :
    angleAt j (Φ i j p) = angleAt i p := by
  rw [angleAt,Φ,from_to]
  exact Global.same (q := fromChart p) h

theorem chain (h : p ∈ Global.domain i j) (k : Bool) :
    Φ j k (Φ i j p) = Φ i k p := by
  rw [Φ,Φ,Φ,from_to,Global.compose (q := fromChart p) h]

theorem term_change (f : Values) (h : p ∈ Global.domain i j) (k : Bool) :
    (term f i k p).1 = Rechart.pullOne (Φ i j) (fun z => (term f j k z).1) p ∧
    (term f i k p).2 = (term f j k (Φ i j p)).2 := by
  have hc : coefficient j k (Φ i j p) = coefficient i k p := by
    rw [coefficient,angle_change h]
    rfl
  simp only [term,Prod.smul_fst,Prod.smul_snd,Rechart.pullOne,hc,
    chain h,Matrix.mulVec_smul,Matrix.mulVec_mulVec,← Matrix.transpose_mul]
  by_cases he : coefficient i k p = 0
  · simp [he]
  have hk : p ∈ Global.domain i k := (core_inside k (in_core he)).1
  simp [Global.jac_chain h hk]


def extend (f : Values) (hf : ∀ k, ContDiff ℝ ∞ (f k)) : Sources where
  h i p := (total f i p).1
  ψ i p := (total f i p).2
  smooth_h i := ((term_smooth hf i false).add (term_smooth hf i true)).fst
  smooth_ψ i := ((term_smooth hf i false).add (term_smooth hf i true)).snd
  covariant i j p h := by
    have hg : p ∈ Global.domain i j := h.2.1
    simp only [total,Pi.add_apply,Prod.fst_add,(term_change f hg false).1,
      (term_change f hg true).1,Rechart.pullOne,Matrix.mulVec_add]
  invariant i j p h := by
    have hg : p ∈ Global.domain i j := h.2.1
    simp only [total,Pi.add_apply,Prod.snd_add,(term_change f hg false).2,
      (term_change f hg true).2]

theorem preserves (f : Values) (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (he : ∀ k, angleAt i p ∈ core k →
      (f i p).1 = Rechart.pullOne (Φ i k) (fun z => (f k z).1) p ∧
      (f i p).2 = (f k (Φ i k p)).2) :
    ((extend f hf).h i p,(extend f hf).ψ i p) = f i p := by
  have ht (k : Bool) : term f i k p = coefficient i k p • f i p := by
    by_cases h : coefficient i k p = 0
    · rw [term,h,zero_smul,zero_smul]
    obtain ⟨hh,hs⟩ := he k (in_core h)
    rw [term,← hh,← hs]
  change total f i p = _
  rw [total,Pi.add_apply,ht,ht,← add_smul,coefficient,coefficient,weight_sum,one_smul]

end GaugeExtension

end NullPenrose.Characteristic.Goursat.Chart.Stereo
