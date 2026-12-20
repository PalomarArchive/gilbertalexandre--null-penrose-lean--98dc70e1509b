module

public import NullPenrose.Characteristic.ShearedAlgebra

/-!
# Connection and Hodge flux in the inner coframe

The round-frame components of the ambient flux are computed in the
adapted frame without differentiating its rotation angle. This identifies
the relative connection by the torsion-free Cartan equations and the
one-form divergence by the Hodge star of the metric coframe.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.ShearedComplete NullPenrose.Characteristic.RotRay

namespace Screen

open NullPenrose.NullConstraints

def iota (U : Fin 2 → V3) (v : V3) : Plane := ![-(v ⬝ᵥ U 1), v ⬝ᵥ U 0]

section Frame

variable {U : Fin 2 → V3} {x : V3} {A : Endo} {E : M2} (h : Frame (U 0) (U 1) x)
    (hA : Represents U x A E)
include h

lemma tangent (i : Fin 2) : U i ⬝ᵥ x = 0 := by
  fin_cases i
  · exact h.hux
  · exact h.hvx

include hA

lemma flux_component (q : ℝ) (v : V3) (i : Fin 2) :
    flux x A q v ⬝ᵥ U i =
      (adj E i 0 * (v ⬝ᵥ U 0) + adj E i 1 * (v ⬝ᵥ U 1)) / q := by
  rw [flux, smul_dotProduct, tproj_dot_tan (tangent h i), hA.components h,
    tproj_dot_tan h.hux, tproj_dot_tan h.hvx, smul_eq_mul]
  ring

lemma trans_component (w : V3) (i : Fin 2) :
    trans A (tproj x w) ⬝ᵥ U i = P E (project U w) i := by
  rw [trans_dot, dotProduct_comm, tproj_dot_tan (hA.tangent i), h.dot_eq w (A _),
    hA.tangent, hA.entries, hA.entries]
  fin_cases i <;> simp [adj, P, project] <;> ring

lemma star_component (q : ℝ) (w : V3) (i : Fin 2) :
    star x A q w ⬝ᵥ U i =
      (adj E i 0 * P E (project U w) 0 + adj E i 1 * P E (project U w) 1) / q := by
  rw [star, flux_component h hA, trans_component h hA, trans_component h hA]

/-- The interior product with the area form of the round sky equals
the Hodge star in the level metric. -/
theorem star_eq (w : V3) :
    iota U (star x A E.det w) = starC E (project U w) := by
  funext i
  fin_cases i <;>
    simp [iota, star_component h hA, starC, evF, tinv, adj, P, cof] <;> ring

/-- The square entering the cross-focusing equation agrees with the
one entering the rotating momentum estimate. -/
theorem kinetic_eq (w : V3) :
    let p := P E (project U w)
    star x A E.det w ⬝ᵥ w = (p 0 ^ 2 + p 1 ^ 2) / E.det := by
  rw [h.dot_eq, star_tan h.hxx, star_component h hA, star_component h hA]
  simp [P, project, adj]
  ring

theorem connection_eq (d : Jet) (v : V3) (hv : ∀ i, v ⬝ᵥ U i = L d i) :
    iota U (flux x A E.det v) = conn E (d 0) (d 1) := by
  funext i
  fin_cases i <;> simp [iota, flux_component h hA, hv, conn, cdθ, L, adj] <;> ring

/-- The relative connection satisfies the two Cartan equations in round
normal coordinates. Its exterior derivative is used for the moving
curvature integral. -/
theorem cartan (d : Jet) (v : V3) (hv : ∀ i, v ⬝ᵥ U i = L d i) (he : E.det ≠ 0) :
    let η := iota U (flux x A E.det v)
    cdθ (d 0) (d 1) 0 = wedgeC η (row E 1) ∧ cdθ (d 0) (d 1) 1 = -wedgeC η (row E 0) := by
  rw [connection_eq h hA d v hv]
  exact structure_eq he

end Frame
end Screen

end

end NullPenrose.Characteristic.Momentum
