module

public import NullPenrose.Uniformization.FGFinite
public import NullPenrose.Uniformization.FGStaticTraces

/-!
# Classical static atlas and boundary energy

The identity chart identifies each compact angular cut with a round sky of
radius q. Its physical radius is R = Lq/z. Integration of the computed
wall coefficient gives the energy M = Lγ/2.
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
namespace Static

open Matrix Data

lemma id_positive (n : WithTop ℕ∞) : Sky.PositiveDiffeo id n := by
  refine ⟨fun _ => contDiffAt_id, ?_, Homeomorph.refl _, id, contDiff_id,
    fun _ => rfl, fun _ => rfl⟩
  intro x u v h
  simp [fderiv_id, h.triple_uvx]

namespace Solution

variable {γ β : ℝ} (U : Solution γ β) {L : ℝ} (hL : 0 < L)

lemma compact_eq : ∀ᶠ z in 𝓝[>] 0, ∀ x : Sph, ∀ u : V3, pt x ⬝ᵥ u = 0 →
    (U.data hL).compact z x u = U.q z ^ 2 • u := by
  filter_upwards [U.squash_eq hL] with z h x u hu
  rw [compact, mapOf_apply, h x, smul_mulVec, P_mulVec, project_apply]
  simp [cut, hu]

lemma q_bound : ∃ C > 0, ∀ᶠ z in 𝓝[>] (0 : ℝ), |U.q z - minus z| ≤ C * z ^ 3 := by
  have h : Flat 3 (fun p => U.q p.1 - minus p.1) := by
    apply ((U.q_jet.lower (by decide : 3 ≤ 4)).add
      (((Flat.zpow 3).mul_left (Regular.const γ)).div_const 6)).congr
      (U.qReg.sub regular_minus)
    exact Eventually.of_forall (fun p => by ring)
  obtain ⟨C,hC,hq⟩ := h.bound
  exact ⟨C,hC,(eventually_collar.mp hq).mono (fun _ hi => hi (skyPt (0,0)))⟩

/-- No angular remapping is needed in the static chart. -/
def atlas : (U.data hL).Atlas where
  scale z := ⟨fun _ => U.q z,continuous_const⟩
  angle _ := Homeomorph.refl _
  aligned := by
    obtain ⟨C,hC,hq⟩ := U.q_bound
    refine ⟨C,hC,?_⟩
    filter_upwards [hq, U.valid.filter_mono nhdsWithin_le_nhds, U.compact_eq hL] with z he hv hc
    refine ⟨fun _ => ⟨hv.1,he⟩, ?_, id, id_positive _, fun _ => rfl, ?_⟩
    · intro x
      change dist x x ≤ _
      rw [dist_self]
      exact (abs_nonneg _).trans he
    · intro x u v hu _
      rw [hc x u hu,smul_dotProduct]
      simp

lemma atlas_radius (z : ℝ) (x : Sph) :
    (U.atlas hL).radius z x = U.radius L z := rfl

lemma atlas_point (z : ℝ) (x : Sph) :
    (U.atlas hL).point z x = cut z x := rfl

theorem classical : (U.atlas hL).Classical := by
  filter_upwards [regularCut (U.null hL), (U.data hL).physical_compact,
    U.compact_eq hL] with z hr hg hc
  refine ⟨hr,id,id,id_positive _,contDiff_id,fun _ => rfl,fun _ => rfl,?_⟩
  intro x u v hu hv
  rw [hg x u v hu hv, hc x u hu,smul_dotProduct,smul_eq_mul,atlas_radius,radius]
  simp only [fderiv_id, ContinuousLinearMap.id_apply]
  change L ^ 2 / z ^ 2 * _ = _
  ring

theorem mass : (U.data hL).boundaryEnergy = L * γ / 2 := by
  simp only [Data.boundaryEnergy,boundary_value, integral_const,
    probReal_univ, one_smul]
  change 3 * L / 4 * _ = _
  ring

end Solution

end Static

end NullPenrose.Uniformization.FG
end
