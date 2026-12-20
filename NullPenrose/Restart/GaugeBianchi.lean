module

public import NullPenrose.Restart.GaugeStress

/-!
# Contracted Bianchi identity for the trace-reversed reduced equation
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart (Index Mat)
open Matrix Set Filter Topology Function Finset
open NullPenrose.Curvature
namespace Gauge
open scoped ContDiff


variable {g F : Coord → Mat} {p : Coord}

def source (g F : Coord → Mat) (ν : ℝ) (G : Coord → Mat) (p : Coord) :=
  (-(3*ν)) • g p + energy g F p + (1/2:ℝ) • (G p + (G p)ᵀ)

def Ric (g : Coord → Mat) (p : Coord) : Mat :=
  Matrix.of fun i j => ricci g (inv g) i j p

variable {ν : ℝ} {G : Coord → Mat}

lemma source_trace (h : Regular g p) :
    tr g (source g F ν G) p = -12*ν + tr g G p := by
  simp only [tr,source,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul,
    tr_metric h,tr_energy h,tr_transpose h]
  ring

lemma scalar_source (h : Regular g p) (he : Ric g =ᶠ[𝓝 p] source g F ν G) (j : Index)
    (hg : C1 G p) : pd j (scalarCurv g (inv g)) p = pd j (tr g G) p := by
  have htr : scalarCurv g (inv g) =ᶠ[𝓝 p] fun z => -12*ν + tr g G z := by
    filter_upwards [h.eventually,he] with z hz hE
    rw [← source_trace (F := F) hz,tr,← hE,tr_apply hz]
    rfl
  rw [pd_congr htr,pd_add (differentiableAt_const _) (diff_tr h hg),
    pd_eventually_const (Filter.Eventually.of_forall fun _ => rfl),zero_add]

lemma div_source (h : Regular g p) (hf : C1 F p) (hg : C1 G p) (j : Index) :
    div g (source g F ν G) j p = div g (energy g F) j p +
      1/2 * (div g G j p + div g (fun z => (G z)ᵀ) j p) := by
  have hh := diff_smul h.metricNear.diff (differentiableAt_const (-(3*ν)))
  have hk := diff_add hg (diff_transpose hg)
  have ht := diff_energy h hf
  unfold source
  rw [div_add (diff_add hh ht) (diff_smul hk (differentiableAt_const _)),div_add hh ht,
    div_const hk,div_add hg (diff_transpose hg),div_metric h (differentiableAt_const _),
    pd_eventually_const (Filter.Eventually.of_forall fun _ => rfl),zero_add]

lemma bianchi (h : Regular g p) (hf : C1 F p) (hg : C1 G p)
    (he : Ric g =ᶠ[𝓝 p] source g F ν G) (j : Index) :
    (∑ a, ∑ b, inv g p a b * (D g G a p b j + D g G a p j b - D g G j p a b)) =
      -2 * div g (energy g F) j p := by
  have hr : div g (Ric g) j p = 1/2 * pd j (scalarCurv g (inv g)) p := by
    simp only [div,D_apply,Ric,Matrix.of_apply]
    exact h.covDiv_ricci j
  rw [div_congr he,div_source h hf hg,scalar_source h he j hg,pd_trace h hg,tr_apply h] at hr
  simp only [div,D_transpose,transpose_apply] at hr
  simp only [div,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  linarith only [hr]

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
