module

public import NullPenrose.Restart.CornerComponents
public import NullPenrose.Characteristic.ReducedSystem

/-!
# The symmetric metric and one-form as a single finite-dimensional field
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix

namespace Einstein

open scoped Matrix.Norms.Operator

/-- Ten metric entries and four one-form components. -/
abbrev Value := (Sym2 Index → ℝ) × Coord

def metricL : Value →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => Matrix.of fun i j => y.1 s(i,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def potentialL : Value →L[ℝ] Coord := ContinuousLinearMap.snd ℝ _ _

def entry (i j : Index) : Value →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj s(i,j)).comp (ContinuousLinearMap.fst ℝ _ _)

def oneForm (i : Index) : Value →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp potentialL

def pair (g : Mat) (hg : g.IsSymm) (a : Coord) : Value :=
  (Sym2.lift ⟨fun i j => g i j,fun i j => (hg.apply i j).symm⟩,a)

@[simp]
theorem metricL_apply (y : Value) (i j : Index) : metricL y i j = y.1 s(i,j) := rfl

@[simp]
theorem potentialL_apply (y : Value) : potentialL y = y.2 := rfl

theorem metric_symm (y : Value) : (metricL y).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply,metricL_apply,metricL_apply,Sym2.eq_swap]

@[simp]
theorem metric_pair (g : Mat) (hg : g.IsSymm) (a : Coord) :
    metricL (pair g hg a) = g := by ext; rfl

@[simp]
theorem potential_pair (g : Mat) (hg : g.IsSymm) (a : Coord) :
    potentialL (pair g hg a) = a := rfl

theorem value_ext {x y : Value} (h : ∀ i j, entry i j x = entry i j y)
    (k : ∀ i, oneForm i x = oneForm i y) : x = y := by
  refine Prod.ext ?_ (funext k)
  funext z
  exact Sym2.inductionOn z (fun i j => h i j)

def metric (u : Slice → Value) (q : Coord) := metricL (u (fromChart q))
def potential (u : Slice → Value) (q : Coord) := potentialL (u (fromChart q))
def dg (z : Slot → Value) (i : Index) := metricL (z i)
def da (z : Slot → Value) : Mat := Matrix.of fun i => potentialL (z i)

variable {u : Slice → Value}

theorem metric_smooth (hu : ContDiff ℝ ∞ u) : matrixSmooth (metric u) :=
  fun i j => (entry i j).contDiff.comp (hu.comp fromChart.contDiff)

theorem potential_smooth (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (potential u) :=
  potentialL.contDiff.comp (hu.comp fromChart.contDiff)

theorem chart_smooth_at {p : Slice} (hu : ContDiffAt ℝ ∞ u p) :
    ContDiffAt ℝ ∞ (u ∘ fromChart) (toChart p) := by
  apply ContDiffAt.comp _ _ fromChart.contDiff.contDiffAt
  rwa [from_to]

theorem metric_smooth_at {p : Slice} (hu : ContDiffAt ℝ ∞ u p) :
    Gauge.SmoothAt (metric u) (toChart p) :=
  fun i j => (entry i j).contDiff.contDiffAt.comp _ (chart_smooth_at hu)

theorem potential_smooth_at {p : Slice} (hu : ContDiffAt ℝ ∞ u p) :
    ContDiffAt ℝ ∞ (potential u) (toChart p) :=
  potentialL.contDiff.contDiffAt.comp _ (chart_smooth_at hu)

theorem metric_first_at {p : Slice} (hu : ContDiffAt ℝ ∞ u p) :
    pdM (metric u) (toChart p) = dg (first u p) := by
  funext i
  ext j k
  exact component_pd_at hu (entry j k) i

theorem potential_first_at {p : Slice} (hu : ContDiffAt ℝ ∞ u p) :
    pdA (potential u) (toChart p) = da (first u p) := by
  ext i j
  exact component_pd_at hu (oneForm j) i

theorem metric_first (hu : ContDiff ℝ ∞ u) (p : Slice) :
    pdM (metric u) (toChart p) = dg (first u p) :=
  metric_first_at hu.contDiffAt

theorem potential_first (hu : ContDiff ℝ ∞ u) (p : Slice) :
    pdA (potential u) (toChart p) = da (first u p) :=
  potential_first_at hu.contDiffAt

def encodeField (g : Coord → Mat) (a : Coord → Coord)
    (hs : ∀ q, (g q).IsSymm) (p : Slice) : Value :=
  pair (g (toChart p)) (hs _) (a (toChart p))

theorem encode_smooth {g : Coord → Mat} {a : Coord → Coord} (hg : matrixSmooth g)
    (ha : ContDiff ℝ ∞ a) (hs : ∀ q, (g q).IsSymm) :
    ContDiff ℝ ∞ (encodeField g a hs) := by
  refine ContDiff.prodMk ?_ (ha.comp toChart.contDiff)
  refine contDiff_pi.mpr fun z => ?_
  induction z using Sym2.ind with
  | _ i j => exact (hg i j).comp toChart.contDiff

@[simp]
theorem metric_encode (g : Coord → Mat) (a : Coord → Coord)
    (hs : ∀ q, (g q).IsSymm) : metric (encodeField g a hs) = g := by
  funext q
  rw [metric,encodeField,metric_pair,to_from]

@[simp]
theorem potential_encode (g : Coord → Mat) (a : Coord → Coord)
    (hs : ∀ q, (g q).IsSymm) : potential (encodeField g a hs) = a := by
  funext q
  rw [potential,encodeField,potential_pair,to_from]

theorem inverse_symm (y : Value) : ((metricL y)⁻¹).IsSymm := by
  rw [Matrix.IsSymm,Matrix.transpose_nonsing_inv,(metric_symm y).eq]

def jet (p : Slice) (y : Value) (z : Slot → Value) : GaugeData.FirstJet :=
  (toChart p, metricL y, (metricL y)⁻¹, potentialL y, dg z, da z)

def daL : (Slot → Value) →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := da
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

abbrev Argument := Slice × Value × (Slot → Value)

theorem jet_smooth (s : Argument) (h : IsUnit (metricL s.2.1)) :
    ContDiffAt ℝ ∞ (fun z : Argument => jet z.1 z.2.1 z.2.2) s := by
  have hg : ContDiffAt ℝ ∞ (fun z : Argument => metricL z.2.1) s := by fun_prop
  have hi : ContDiffAt ℝ ∞ Ring.inverse (metricL s.2.1) :=
    contDiffAt_ringInverse ℝ h.unit
  have ht : ContDiffAt ℝ ∞ (fun z : Argument => (metricL z.2.1)⁻¹) s := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact hi.comp s hg
  have hd : ContDiffAt ℝ ∞ (fun z : Argument => dg z.2.2) s :=
    contDiffAt_pi.mpr fun i => by unfold dg; fun_prop
  have ha : ContDiffAt ℝ ∞ (fun z : Argument => da z.2.2) s :=
    daL.contDiff.contDiffAt.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
  exact (toChart.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk <| hg.prodMk <|
    ht.prodMk <| (potentialL.contDiff.contDiffAt.comp _ (contDiffAt_fst.comp _ contDiffAt_snd)).prodMk <|
    hd.prodMk ha

end Einstein

end Chart

end

end NullPenrose.Characteristic.Goursat
