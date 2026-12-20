module

public import NullPenrose.Characteristic.ReducedMetric

/-!
# Lorenz gauge and the scalar principal operator on each potential component
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData

variable {p : Coord} {g : Coord → Mat} {a : Coord → Coord}

lemma exterior_pd (ha : ContDiffAt ℝ 2 a p) (x y i : Index) :
    pd x (fun z => exterior a z y i) p =
      ddA a p x y i - ddA a p x i y := by
  have hi := contDiffAt_pi.mp ha i
  have hy := contDiffAt_pi.mp ha y
  exact ((Directional.second hi x y).sub (Directional.second hy x i)).pd_eq

def boxPotential (I : Mat) (H : Index → Mat) (i : Index) :=
  ∑ x, ∑ y, I x y * H x y i

lemma current_split (g : Coord → Mat) (ha : ContDiffAt ℝ 2 a p) (i : Index) :
    current4 g (exterior a) p i =
      boxPotential (g p)⁻¹ (ddA a p) i - lorenzSecond (g p)⁻¹ (ddA a p) i -
      maxwellFirst (g p)⁻¹ (pdM g p) (pdA a p - (pdA a p)ᵀ) i := by
  simp only [current4, exterior_pd ha, boxPotential, lorenzSecond,
    maxwellFirst, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have he : ddA a p x i y = ddA a p i x y :=
    Directional.commute (contDiffAt_pi.mp ha y) x i
  rw [he, mul_sub, mul_sub]
  rfl

theorem maxwell_iff (B : GaugeData) (hg : Gauge.Ctwo g p)
    (ha : ContDiffAt ℝ 2 a p) (hu : IsUnit (g p)) (i : Index) :
    current4 g (exterior a) p i = -pd i (B.Υ g a) p ↔
    ∑ x, ∑ y, (g p)⁻¹ x y * pd x (pd y (fun z => a z i)) p =
      B.rhsA p (g p) (g p)⁻¹ (a p) (pdM g p) (pdA a p) i := by
  rw [current_split g ha, B.differentiating_lorenz hg ha hu, rhsA]
  change _ = _ ↔ boxPotential (g p)⁻¹ (ddA a p) i = _
  constructor <;> intro he <;> linarith only [he]

end GaugeData

end NullPenrose.ShearedFit.RN.Pulse.Development
