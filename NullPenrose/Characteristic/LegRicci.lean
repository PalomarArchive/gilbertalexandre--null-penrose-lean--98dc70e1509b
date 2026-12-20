module

public import NullPenrose.Characteristic.LegTrace

/-!
# Ricci cross-focusing for two metrics with the same low jets
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

variable {u v i j : Index} {g g₀ : Coord → Mat} {p : Coord} {Ω : Set Coord}

/-- Tangential derivative of the incoming second form, using the screen
connection to differentiate both covariant indices. -/
def transportForm (u v : Index) (g : Coord → Mat) (p : Coord) (i j : Index) :=
  let P := pair u v (g p) (form (pdM g p) v) (form (pdM g p) u)
  mixed u v g p i j - (P i j + P j i)

lemma trace_transport (hg : matrixSmooth g) (L : BlockJet u v (g p) (pdM g p)) :
    angularTrace u v (g p) (transportForm u v g p) = pd v (incoming u v g) p := by
  let P := pair u v (g p) (form (pdM g p) v) (form (pdM g p) u)
  change angularTrace u v (g p) (fun i j => mixed u v g p i j - (P i j + P j i)) = _
  rw [trace_sub, trace_add, L.trace_symm P, (incoming_derivative hg L).pd_eq, two_mul]

namespace Joined

variable (J : Joined u v g g₀ Ω) (hp : p ∈ Ω)
include J hp

lemma reference_jet : BlockJet u v (g₀ p) (pdM g₀ p) := by
  rw [← J.same hp]; exact (J.matching p hp).right

lemma ricci_diff (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    ricci g p i j - ricci g₀ p i j =
      2 * (transportForm u v g p i j - transportForm u v g₀ p i j) +
      (incoming u v g p - incoming u v g₀ p) * form (pdM g p) v i j +
      expansion u v (g p) (pdM g p) v *
        (form (pdM g p) u i j - form (pdM g₀ p) u i j) := by
  have M := J.matching p hp
  have hq := M.quadratic_diff hi hj
  have hd := J.divergence_diff hp hi hj
  simp only [ricci, Matrix.add_apply, Matrix.sub_apply, transportForm, incoming_eq,
    J.trace_pd hp i (mem_screen.mp hi).1 j (mem_screen.mp hj).1, ← J.same hp]
  have h₁ : christoffel g p = gamma (g p)⁻¹ (pdM g p) := rfl
  have h₂ : christoffel g₀ p = gamma (g p)⁻¹ (pdM g₀ p) := by rw [J.same hp]; rfl
  rw [h₁, h₂]
  linarith only [hd,hq]

/-- The free transverse shear has dropped out. Only the incoming
expansion and its generator derivative survive in the trace difference. -/
theorem ricci_trace :
    angularTrace u v (g p) (fun i j => ricci g p i j - ricci g₀ p i j) =
      2 * (pd v (incoming u v g) p - pd v (incoming u v g₀) p) +
      2 * expansion u v (g p) (pdM g p) v * (incoming u v g p - incoming u v g₀ p) := by
  have M := J.matching p hp
  have ht := trace_transport J.reference (J.reference_jet hp)
  have h₀ : angularTrace u v (g p) (form (pdM g₀ p) u) = incoming u v g₀ p := by
    rw [J.same hp]; rfl
  rw [← J.same hp] at ht
  rw [trace_congr (fun i hi j hj => J.ricci_diff hp hi hj), trace_add, trace_add,
    trace_smul, trace_sub, trace_smul, trace_smul, trace_sub,
    trace_transport J.smooth M.left, ht, trace_form u v (g p) (pdM g p) v, h₀]
  change _ + _ * (incoming u v g p - incoming u v g₀ p) = _
  ring

end Joined

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
